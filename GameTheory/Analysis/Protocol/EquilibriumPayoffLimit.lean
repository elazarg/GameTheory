module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.SequentialExistence
public import Mathlib.Topology.Sequences

@[expose] public section

/-! # Sequential equilibria as terminal payoffs converge -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open Filter GameTheory.Math.Probability
open scoped Topology ENNReal

variable {ι : Type*} {E : ExecutionProtocol ι} (M : InformationModel E)
  [Finite ι] [Finite E.History]

/-- A limit of consistent assessments is consistent. Only decision sites need
coordinates, even when there are infinitely many unused information values. -/
theorem BehavioralAssessmentConvergesPointwise.consistent_limit
    {seq : ℕ → M.BehavioralAssessment} {target : M.BehavioralAssessment}
    (converges : BehavioralAssessmentConvergesPointwise seq target)
    (anti : M.DecisionInformationAntichain)
    (consistent : ∀ n, (seq n).IsSequentiallyConsistent anti) :
    target.IsSequentiallyConsistent anti := by
  classical
  let Index := (i : ι) × M.InformationSite i
  let Atom := (c : Index) × (M.Choice c.1 c.2.1 ⊕ M.InformationHistory c.1 c.2.1)
  let weights (a : M.BehavioralAssessment) (atom : Atom) : ℝ≥0∞ :=
    atom.2.elim (a.strategy atom.1.1 atom.1.2.1) (a.belief atom.1.1 atom.1.2)
  have coordinates (series : ℕ → M.BehavioralAssessment) (a : M.BehavioralAssessment) :
      BehavioralAssessmentConvergesPointwise series a ↔
        Tendsto (fun n => weights (series n)) atTop (𝓝 (weights a)) := by
    rw [tendsto_pi_nhds]
    constructor
    · intro h atom
      rcases atom with ⟨⟨i, site⟩, action | history⟩
      · exact h.1 i site action
      · exact h.2 i site history
    · intro h
      exact ⟨fun i site action => h ⟨⟨i, site⟩, .inl action⟩,
        fun i site history => h ⟨⟨i, site⟩, .inr history⟩⟩
  let bayes := {a : M.BehavioralAssessment | a.IsFullyMixed ∧
    BehavioralAssessment.IsBayesConsistent M a anti}
  have inside (n : ℕ) : weights (seq n) ∈ closure (weights '' bayes) := by
    obtain ⟨series, full, limit⟩ := consistent n
    exact mem_closure_iff_seq_limit.2 ⟨fun k => weights (series k),
      fun k => ⟨series k, full k, rfl⟩, (coordinates ..).1 limit⟩
  have closed := isClosed_closure.mem_of_tendsto ((coordinates ..).1 converges)
    (Eventually.of_forall inside)
  obtain ⟨series, member, limit⟩ := mem_closure_iff_seq_limit.1 closed
  choose approx hBayes hweights using member
  have eqSeries : (fun k => weights (approx k)) = series := funext hweights
  rw [← eqSeries] at limit
  exact ⟨approx, hBayes, (coordinates ..).2 limit⟩

/-- Uniformly vanishing changes in terminal utility preserve whole-continuation
sequential rationality at the limit, including at unreached sites. -/
theorem BehavioralAssessmentConvergesPointwise.equilibrium_payoff_limit [DecidableEq ι]
    {seq : ℕ → M.BehavioralAssessment} {target : M.BehavioralAssessment}
    (converges : BehavioralAssessmentConvergesPointwise seq target)
    (anti : M.DecisionInformationAntichain) (ends : E.WellFoundedHistories)
    (utility : ι → E.History → ℝ) (perturbed : ℕ → ι → E.History → ℝ)
    (error : ℕ → ℝ) (vanishes : Tendsto error atTop (𝓝 0))
    (close : ∀ n i h, |perturbed n i h - utility i h| ≤ error n)
    (equilibria : ∀ n, (seq n).IsSequentialEquilibrium anti ends (perturbed n)) :
    target.IsSequentialEquilibrium anti ends utility := by
  classical
  let _ := Fintype.ofFinite E.History
  refine ⟨?_, converges.consistent_limit M anti (fun n => (equilibria n).2)⟩
  let bound (i : ι) := ∑ h : E.History, |utility i h|
  have bounded (i : ι) (h : E.History) : |utility i h| ≤ bound i :=
    Finset.single_le_sum (fun k _ => abs_nonneg (utility i k)) (Finset.mem_univ h)
  apply BehavioralAssessment.isSequentiallyRational_of_converging_deviations_bounded M ends
    converges.1 converges.2 (fun _ _ alt => alt) (fun _ _ _ => pmfConvergesPointwise_const _)
    utility bound (fun i => (abs_nonneg _).trans (bounded i E.initHistory))
    (fun i h _ => bounded i h) (fun n => error n + error n) (by simpa using vanishes.add vanishes)
  intro n i site alt
  have changeValue (p : M.BehavioralPolicy i) :
      |((seq n).continuationContext ends site (perturbed n i)).value p -
        ((seq n).continuationContext ends site (utility i)).value p| ≤ error n := by
    simp only [BehavioralAssessment.continuationContext_value]
    rw [← expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)]
    exact expect_abs_le_of_bounded_on_support fun h _ => close n i h
  have rational := (equilibria n).1 i site
  have best := (Context.isLocallyOptimal_iff_of_integrable
    (payoffIntegrable_of_finite ..) (fun _ _ => payoffIntegrable_of_finite ..)).1 rational alt
    (by trivial)
  have left := (abs_le.mp (changeValue alt)).1
  have right := (abs_le.mp (changeValue ((seq n).strategy i))).2
  linarith

end GameTheory.Protocol.InformationModel
