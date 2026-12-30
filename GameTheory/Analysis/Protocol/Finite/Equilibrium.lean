module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Beliefs.ContinuationFactors
public import GameTheory.Analysis.Protocol.Finite.Consistency
public import GameTheory.Analysis.Protocol.ContinuationHorizon

@[expose] public section

/-! # Finite ordered-field constraints for bounded sequential equilibrium -/

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
  (table : ChanceTable E K)

/-- Expected terminal score under a supplied posterior and behavioral coordinates.
Taking an indicator score computes an observed continuation law one atom at a time. -/
def continuationScore {R : Type} [Semiring R] (value : K → R)
    (x : M.ActionCoordinate → R) (y : M.BeliefCoordinate → R) {i} (s : M.InformationSite i)
    (fuel : ℕ) (payoff : E.History → R) : R :=
  ∑ h : M.InformationHistory i s.1, y ⟨i, s, h⟩ * ∑ final : E.History,
    evalMonomial value x (M.continuationFactors table fuel h.1 final) * payoff final

variable [E.FiniteMovers] [DecidableEq ι] (value : K → ℝ) (nature : table.Represents value)

include nature in
theorem continuationScore_eq (a : M.BehavioralAssessment) {i : ι} (s : M.InformationSite i)
    (alt : M.BehavioralPolicy i) (fuel : ℕ) (payoff : E.History → ℝ) :
    M.continuationScore table value
      (M.actionWeights (Profile.update (sig := M.behavioralSignature) a.strategy i alt))
      (M.beliefWeights a) s fuel payoff =
        (a.truncatedContinuationContext s payoff fuel).value alt := by
  rw [BehavioralAssessment.truncatedContinuationContext_value, expect_bind_tower _ _ _
    (payoffIntegrable_of_finite _ _)]
  simp only [expect_eq_sum, continuationScore, beliefWeights,
    M.eval_continuationFactors table value nature]

variable [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]

/-- A single player may replace all their decision rows at once. -/
def UnilateralRows (i : ι) (base alt : M.ActionCoordinate → ℝ) : Prop :=
  M.NormalizedRows alt ∧ ∀ v, v.1 ≠ i → alt v = base v

omit [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)] [E.FiniteMovers] in
theorem unilateralRows_iff (p : ∀ i, M.BehavioralPolicy i) (i : ι) (x : M.ActionCoordinate → ℝ) :
    M.UnilateralRows i (M.actionWeights p) x ↔ ∃ q : M.BehavioralPolicy i,
      M.actionWeights (Profile.update (sig := M.behavioralSignature) p i q) = x := by
  constructor
  · rintro ⟨normalized, agree⟩
    obtain ⟨q, rfl⟩ := (M.normalizedRows_iff p x).mp normalized
    refine ⟨q i, ?_⟩
    funext ⟨j, s, c⟩
    by_cases same : j = i
    · subst j; simp [actionWeights]
    · exact (show _ = M.actionWeights p ⟨j, s, c⟩ by simp [actionWeights, same]).trans
        (agree ⟨j, s, c⟩ same).symm
  · rintro ⟨q, rfl⟩
    refine ⟨(M.normalizedRows_iff p _).mpr ⟨_, rfl⟩, ?_⟩
    rintro ⟨j, s, c⟩ different
    change j ≠ i at different
    simp [actionWeights, different]

/-- Finite inequalities compare every whole-policy deviation, including mixed ones. -/
def OptimalRows (fuel : ℕ) (payoff : ι → E.History → ℝ)
    (x : M.ActionCoordinate → ℝ) (y : M.BeliefCoordinate → ℝ) : Prop :=
  ∀ i (s : M.InformationSite i) alt, M.UnilateralRows i x alt →
    M.continuationScore table value alt y s fuel (payoff i) ≤
      M.continuationScore table value x y s fuel (payoff i)

variable [Finite ι]

include nature in
/-- Both conditions of sequential equilibrium over finite decision coordinates.
The only variable domains in the displayed constraints are finite products of reals
and finite index sets. Chance atoms and payoffs are the scalar input parameters. -/
theorem sequentialEquilibrium_iff_finite_constraints (a : M.BehavioralAssessment)
    (anti : M.DecisionInformationAntichain) (wf : E.WellFoundedHistories) {fuel : ℕ}
    (bounded : E.BoundedHorizon fuel) (payoff : ι → E.History → ℝ) :
    a.IsSequentialEquilibrium anti wf payoff ↔
      M.OptimalRows table value fuel payoff (M.actionWeights a.strategy) (M.beliefWeights a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ x y,
        M.InteriorBayes (fun z h => evalFactors value z
          (M.reachFactors table.players table.chance h.trace)) x y ∧
        (∀ v, |x v - M.actionWeights a.strategy v| < ε) ∧
        (∀ v, |y v - M.beliefWeights a v| < ε) := by
  rw [a.isSequentialEquilibrium_iff_truncated_of_bounded M anti wf bounded,
    BehavioralAssessment.IsSequentialEquilibriumFor, M.consistent_iff_finite_constraints a anti
      (fun z h => evalFactors value z (M.reachFactors table.players table.chance h.trace))
      (fun p h => M.eval_reachFactors table.players table.nodup table.complete
        table.chance value nature p h.trace)]
  apply and_congr_left'
  have atSite (i) (s : M.InformationSite i) :=
    @Context.isLocallyOptimal_iff_of_integrable _ _
      (a.truncatedContinuationContext s (payoff i) fuel) Set.univ (a.strategy i)
      (payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
  have score (i) (s : M.InformationSite i) := M.continuationScore_eq table value nature a s
    (a.strategy i) fuel (payoff i)
  simp only [Profile.update_eq_self] at score
  constructor
  · intro rat i s x hx
    obtain ⟨q, rfl⟩ := (M.unilateralRows_iff a.strategy i x).mp hx
    rw [M.continuationScore_eq table value nature, score]
    exact (atSite i s).mp (rat i s) q (Set.mem_univ _)
  · intro rat i s
    apply (atSite i s).mpr
    intro q _
    rw [← M.continuationScore_eq table value nature, ← score]
    exact rat i s _ ((M.unilateralRows_iff a.strategy i _).mpr ⟨q, rfl⟩)

end GameTheory.Protocol.InformationModel
