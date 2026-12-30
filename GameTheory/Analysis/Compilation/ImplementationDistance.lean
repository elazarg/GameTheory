module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Sequential
public import GameTheory.Analysis.Protocol.EquilibriumPayoffLimit
public import GameTheory.Compilation.Approximation
public import Mathlib.Topology.Order.IsLUB

@[expose] public section

/-! # Distance from the laws of faithful sequential equilibria

The assessment limit is taken on genuine decision sites. A fixed stochastic
settlement may take values in any discrete space, including real payoff vectors.
-/

noncomputable section

namespace GameTheory

open Filter Math.Probability
open scoped Topology

namespace ImplementationProblem

variable {A O : Type*} (P : ImplementationProblem A (PMF O)) (faithful : A → Prop)

/-- Every sequence of eligible equilibrium laws has an eligible subsequential limit. -/
def CompactLaws : Prop :=
  ∀ a : ℕ → A, (∀ n, faithful (a n)) → (∀ n, P.equilibrium (a n)) →
    ∃ b, faithful b ∧ P.equilibrium b ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      PMFConvergesPointwise (fun n => P.observe (a (k n))) (P.observe b)

variable {P faithful}

/-- A nearest faithful equilibrium realizes the sharp approximation threshold. -/
theorem CompactLaws.exists_nearest (compact : P.CompactLaws faithful)
    (feasible : ∃ a, faithful a ∧ P.equilibrium a) (intended : PMF O) :
    ∃ b, faithful b ∧ P.equilibrium b ∧
      ∀ error, P.Approximates intended faithful error ↔
        statisticalDistance (P.observe b) intended ≤ error := by
  let errors := {e | P.Approximates intended faithful e}
  obtain ⟨a, f, eq⟩ := feasible
  have nonempty : errors.Nonempty :=
    ⟨_, a, f, PMF.withinTV_iff_statisticalDistance_le.mpr le_rfl, eq⟩
  have lower : BddBelow errors := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, -, close, -⟩
    exact (statisticalDistance_nonneg ..).trans (PMF.withinTV_iff_statisticalDistance_le.mp close)
  obtain ⟨ε, -, tends, realizes⟩ := exists_seq_tendsto_sInf nonempty lower
  change ∀ n, ∃ b, faithful b ∧ PMF.WithinTV (ε n) (P.observe b) intended ∧
    P.equilibrium b at realizes
  choose seq valid using realizes
  obtain ⟨b, fb, eb, k, grows, limit⟩ :=
    compact seq (fun n => (valid n).1) (fun n => (valid n).2.2)
  have best : statisticalDistance (P.observe b) intended ≤ sInf errors := by
    have bound (n : ℕ) : statisticalDistance (P.observe b) intended ≤
        statisticalDistance (P.observe (seq (k n))) (P.observe b) + ε (k n) := by
      rw [statisticalDistance_comm _ (P.observe b)]
      exact (statisticalDistance_triangle _ _ _).trans
        (add_le_add le_rfl (PMF.withinTV_iff_statisticalDistance_le.mp (valid (k n)).2.1))
    have convergence := limit.statisticalDistance_tendsto.add (tends.comp grows.tendsto_atTop)
    rw [zero_add] at convergence
    exact le_of_tendsto_of_tendsto tendsto_const_nhds convergence (Eventually.of_forall bound)
  exact ⟨b, fb, eb, fun _ => ⟨fun h => best.trans (csInf_le lower h),
    fun h => ⟨b, fb, PMF.withinTV_iff_statisticalDistance_le.mpr h, eb⟩⟩⟩

/-- Exact impossibility excludes even sufficiently accurate approximation.
If the fidelity requirements preclude all equilibria every radius is excluded. -/
theorem CompactLaws.not_implements_iff (compact : P.CompactLaws faithful) (intended : PMF O) :
    ¬ P.Implements intended faithful ↔
      ∃ error > 0, ¬ P.Approximates intended faithful error := by
  constructor
  · intro impossible
    by_cases existsCandidate : ∃ a, faithful a ∧ P.equilibrium a
    · obtain ⟨b, f, e, threshold⟩ := compact.exists_nearest existsCandidate intended
      have pos := lt_of_le_of_ne (statisticalDistance_nonneg (P.observe b) intended) (fun h =>
        impossible ⟨b, f, (statisticalDistance_eq_zero_iff ..).mp h.symm, e⟩)
      exact ⟨_, half_pos pos, fun h => (half_lt_self pos).not_ge ((threshold _).mp h)⟩
    · exact ⟨1, one_pos, fun ⟨b, f, _, e⟩ => existsCandidate ⟨b, f, e⟩⟩
  · rintro ⟨_, pos, excluded⟩ exactLaw
    obtain ⟨b, f, close, e⟩ := approximates_zero_iff.mpr exactLaw
    exact excluded ⟨b, f, close.mono pos.le, e⟩

end ImplementationProblem

namespace Protocol.InformationModel

variable {Player O : Type*} [DecidableEq Player] [Finite Player] {E : ExecutionProtocol Player}
  [Finite E.History] (M : InformationModel E)

/-- Closed fidelity on decision-site coordinates gives compact equilibrium laws.
A single subsequence carries strategies, beliefs and settlement together. -/
theorem sequentialProblem_compactLaws (ends : E.WellFoundedHistories)
    (anti : M.DecisionInformationAntichain) (payoff : Player → E.History → ℝ)
    (observe : E.History → PMF O) (faithful : M.BehavioralAssessment → Prop)
    (closed : ∀ (seq : ℕ → M.BehavioralAssessment) (a : M.BehavioralAssessment),
      BehavioralAssessmentConvergesPointwise seq a → (∀ n, faithful (seq n)) → faithful a) :
    (M.sequentialProblem ends anti payoff observe).CompactLaws faithful := by
  intro seq valid eq
  obtain ⟨a, k, grows, conv⟩ :=
    exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight seq
      (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  refine ⟨a, closed _ _ conv (fun n => valid (k n)), ?_, k, grows, ?_⟩
  · exact conv.equilibrium_payoff_limit M anti ends payoff
      (fun _ => payoff) (fun _ => 0) tendsto_const_nhds (by simp) (fun n => eq (k n))
  · have runs := M.runBehavioralTerminalFrom_convergesPointwise ends
      conv.1 E.initHistory
    exact runs.bind (kernel := fun _ => observe) (targetKernel := observe)
      (fun h => pmfConvergesPointwise_const (observe h))

end Protocol.InformationModel
end GameTheory
