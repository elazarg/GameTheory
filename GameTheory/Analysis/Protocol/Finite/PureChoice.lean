module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Finite.Equilibrium
public import GameTheory.Analysis.Protocol.Decisions.SequentialFromNash

@[expose] public section

/-! # Sequential optimality by pure one-shot scores -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol GameTheory.Math.Probability

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)]
  [DecidableEq ((i : ι) × M.InformationSite i)] [DecidableEq M.ActionCoordinate]

/-- Change one row to a point mass, retaining all other coordinates. -/
def pureChoiceWeights {R : Type} [Zero R] [One R] (base : M.ActionCoordinate → R)
    (choice v : M.ActionCoordinate) : R :=
  if (⟨v.1, v.2.1⟩ : (i : ι) × M.InformationSite i) = ⟨choice.1, choice.2.1⟩ then
    if v = choice then 1 else 0
  else base v

private theorem actionWeights_withLaw (p : ∀ i, M.BehavioralPolicy i)
    {i : ι} (s : M.InformationSite i) (c : M.Choice i s.1) :
    M.actionWeights (Profile.update (sig := M.behavioralSignature) p i
      ((p i).withLaw s.1 (PMF.pure c))) =
      M.pureChoiceWeights (M.actionWeights p) ⟨i, s, c⟩ := by
  funext ⟨j, t, d⟩
  by_cases player : j = i
  · subst j
    by_cases site : t = s
    · subst t
      by_cases act : d = c <;> simp [pureChoiceWeights, actionWeights, act, PMF.pure_apply]
    · have diff : t.1 ≠ s.1 := fun eq => site (Subtype.ext eq)
      simp [pureChoiceWeights, actionWeights, site, diff]
  · simp [pureChoiceWeights, actionWeights, player]

variable [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
  [E.FiniteMovers]

omit [∀ i, DecidableEq (M.InfoState i)] in
/-- With decision recall, a finite table of pure one-shot deviation scores
suffices alongside consistency. Whole-policy deviations remain allowed in
the equilibrium on the left. -/
theorem sequentialEquilibrium_iff_pureChoiceScores
    (table : ChanceTable E K) (value : K → ℝ) (nature : table.Represents value)
    (a : M.BehavioralAssessment) (memory : M.DecisionRecall) (wf : E.WellFoundedHistories)
    {fuel : ℕ} (bounded : E.BoundedHorizon fuel) (payoff : ι → E.History → ℝ) :
    a.IsSequentialEquilibrium memory.decisionInformationAntichain wf payoff ↔
      a.IsSequentiallyConsistent memory.decisionInformationAntichain ∧
      ∀ i (s : M.InformationSite i) (c : M.Choice i s.1),
        M.continuationScore table value
          (M.pureChoiceWeights (M.actionWeights a.strategy) ⟨i, s, c⟩)
          (M.beliefWeights a) s fuel (payoff i) ≤
        M.continuationScore table value (M.actionWeights a.strategy)
          (M.beliefWeights a) s fuel (payoff i) := by
  classical
  rw [a.isSequentialEquilibrium_iff_truncated_of_bounded M _ wf bounded]
  have score i (s : M.InformationSite i) (c : M.Choice i s.1) :=
    M.continuationScore_eq table value nature a s
      ((a.strategy i).withLaw s.1 (PMF.pure c)) fuel (payoff i)
  have base i (s : M.InformationSite i) :=
    M.continuationScore_eq table value nature a s (a.strategy i) fuel (payoff i)
  simp only [actionWeights_withLaw] at score
  simp only [Profile.update_eq_self] at base
  constructor
  · rintro ⟨rat, consistent⟩
    refine ⟨consistent, fun i s c => ?_⟩
    rw [score, base]
    exact (Context.isLocallyOptimal_iff_of_integrable (ctx :=
      a.truncatedContinuationContext s (payoff i) fuel)
      (payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)).mp
        (rat i s) _ (Set.mem_univ _)
  · rintro ⟨consistent, optimal⟩
    apply a.isSequentialEquilibriumFor_of_pureChoices M memory bounded _ consistent
    intro i s c
    rw [← score, ← base]
    exact optimal i s c

end GameTheory.Protocol.InformationModel
