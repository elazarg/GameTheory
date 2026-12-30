module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Beliefs.RealizationPlan
public import GameTheory.Protocol.FiniteInformation
public import GameTheory.Math.Probability.Simplex
public import GameTheory.Analysis.Protocol.Sequential
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Finite real constraints for sequential consistency, including zero-reach beliefs -/

noncomputable section
namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol GameTheory.Math.Probability Filter
open scoped Topology

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- One player, one decision site and one history compatible with that site. -/
abbrev BeliefCoordinate := (i : ι) × (s : M.InformationSite i) × M.InformationHistory i s.1

/-- Real posterior probability of the indicated history. -/
def beliefWeights (a : M.BehavioralAssessment) (v : M.BeliefCoordinate) : ℝ :=
  (a.belief v.1 v.2.1 v.2.2).toReal

variable [E.FiniteMovers]

/-- Positive normalized rows and cross-multiplied Bayes equations. The same vector of
strategy atoms is used for every history in every information set. -/
def InteriorBayes
    [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
    [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
    (reach : (M.ActionCoordinate → ℝ) → E.History → ℝ)
    (x : M.ActionCoordinate → ℝ) (y : M.BeliefCoordinate → ℝ) : Prop :=
  (∀ v, 0 < x v) ∧ (∀ i s, ∑ c, x ⟨i, s, c⟩ = 1) ∧
    ∀ i s h, y ⟨i, s, h⟩ * (∑ k : M.InformationHistory i s.1, reach x k.1) = reach x h.1

variable [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- One probability simplex for each genuine decision row. -/
def NormalizedRows (x : M.ActionCoordinate → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ ∀ i s, ∑ c, x ⟨i, s, c⟩ = 1

omit [E.FiniteMovers] [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)] in
theorem normalizedRows_iff (fallback : ∀ i, M.BehavioralPolicy i) (x : M.ActionCoordinate → ℝ) :
    M.NormalizedRows x ↔ ∃ p, M.actionWeights p = x := by
  classical
  constructor
  · rintro ⟨positive, total⟩
    let row i (s : M.InformationSite i) : PMF (M.Choice i s.1) :=
      PMF.ofSimplex (mem_simplexWeights.mpr ⟨fun c => positive ⟨i, s, c⟩, total i s⟩)
    let p (i : ι) : M.BehavioralPolicy i := fun info =>
      if hs : M.IsDecisionInfo i info then row i ⟨info, hs⟩ else fallback i info
    refine ⟨p, ?_⟩
    funext ⟨i, s, c⟩
    change (p i s.1 c).toReal = _
    simp only [p, dite_eq_left s.2]
    exact congrFun (PMF.ofSimplex_toReal _) c
  · rintro ⟨p, rfl⟩
    exact ⟨fun _ => ENNReal.toReal_nonneg, fun i s =>
      (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights (p i s.1))).2⟩

omit [E.FiniteMovers] in
/-- Arbitrary normalized finite action and posterior rows reconstruct a complete
semantic assessment. Off-site observations use the supplied legal fallback. -/
theorem exists_assessment_iff (fallback : ∀ i, M.BehavioralPolicy i)
    (x : M.ActionCoordinate → ℝ) (y : M.BeliefCoordinate → ℝ) :
    (∃ a : M.BehavioralAssessment, M.actionWeights a.strategy = x ∧ M.beliefWeights a = y) ↔
      M.NormalizedRows x ∧ (∀ v, 0 ≤ y v) ∧ ∀ i s, ∑ h, y ⟨i, s, h⟩ = 1 := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨(M.normalizedRows_iff fallback _).mpr ⟨_, rfl⟩, fun _ => ENNReal.toReal_nonneg,
      fun i s => (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights (a.belief i s))).2⟩
  · rintro ⟨actions, positive, total⟩
    obtain ⟨p, hp⟩ := (M.normalizedRows_iff fallback x).mp actions
    let b i (s : M.InformationSite i) : PMF (M.InformationHistory i s.1) :=
      PMF.ofSimplex (mem_simplexWeights.mpr ⟨fun h => positive ⟨i, s, h⟩, total i s⟩)
    refine ⟨⟨p, b⟩, hp, ?_⟩
    funext ⟨i, s, h⟩
    change ((b i s) h).toReal = y ⟨i, s, h⟩
    exact congrFun (PMF.ofSimplex_toReal (mem_simplexWeights.mpr
      ⟨fun k => positive ⟨i, s, k⟩, total i s⟩)) h

/-- Pulling back the real equations gives exactly the fully mixed Bayesian assessments.
The supplied fallback only fills in observations outside the set of decision sites. -/
theorem interiorBayes_iff (anti : M.DecisionInformationAntichain)
    (fallback : ∀ i, M.BehavioralPolicy i)
    (reach : (M.ActionCoordinate → ℝ) → E.History → ℝ)
    (rep : ∀ p h, reach (M.actionWeights p) h = (M.historyReachWeight p h).toReal)
    (x : M.ActionCoordinate → ℝ) (y : M.BeliefCoordinate → ℝ) :
    M.InteriorBayes reach x y ↔ ∃ a : M.BehavioralAssessment, a.IsFullyMixed ∧
      BehavioralAssessment.IsBayesConsistent M a anti ∧ M.actionWeights a.strategy = x ∧
        M.beliefWeights a = y := by
  classical
  have equation (a : M.BehavioralAssessment) (mixed : a.IsFullyMixed)
      (bayes : BehavioralAssessment.IsBayesConsistent M a anti) (i) (s : M.InformationSite i)
      (h : M.InformationHistory i s.1) :
      (M.beliefWeights a ⟨i, s, h⟩) *
        (∑ k : M.InformationHistory i s.1, reach (M.actionWeights a.strategy) k.1) =
        reach (M.actionWeights a.strategy) h.1 := by
    have pos := M.informationMass_pos_of_fullSupport a.strategy mixed i s
    have cap := (M.informationMass_le_one a.strategy i s (anti i s)).trans_lt ENNReal.one_lt_top
    have eq := congrArg ENNReal.toReal (bayes i s pos h)
    rw [ENNReal.toReal_div] at eq
    have normalized := (eq_div_iff (ENNReal.toReal_pos pos.ne' cap.ne).ne').mp eq
    have finiteMass (k : M.InformationHistory i s.1) :
        M.historyReachWeight a.strategy k.1 ≠ ⊤ :=
      (M.runBehavioral a.strategy k.1.trace.length).apply_ne_top k.1
    unfold informationMass at normalized
    rw [tsum_fintype, ENNReal.toReal_sum (fun k _ => finiteMass k)] at normalized
    simpa only [beliefWeights, rep] using normalized
  constructor
  · rintro ⟨positive, total, posterior⟩
    obtain ⟨p, weights⟩ := (M.normalizedRows_iff fallback x).mp ⟨fun v => (positive v).le, total⟩
    have full (i : ι) (s : M.InformationSite i) (c : M.Choice i s.1) :
        c ∈ (p i s.1).support := by
      apply pmf_toReal_pos_iff.mp
      change 0 < M.actionWeights p ⟨i, s, c⟩
      rw [weights]; exact positive _
    let a := M.bayesAssessment p full anti
    have bayes := M.bayesAssessment_isBayesConsistent p full anti
    refine ⟨a, full, bayes, weights, ?_⟩
    funext ⟨i, s, h⟩
    have mass : 0 < ∑ k : M.InformationHistory i s.1, reach x k.1 := by
      rw [← weights]
      simp only [rep]
      have : Nonempty (M.InformationHistory i s.1) := ⟨h⟩
      apply Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
      exact ENNReal.toReal_pos (M.historyReachWeight_pos_of_fullSupport p full k.1).ne'
        ((M.runBehavioral p k.1.trace.length).apply_ne_top _)
    have eq := equation a full bayes i s h
    change _ * (∑ k : M.InformationHistory i s.1, reach (M.actionWeights p) k.1) =
      reach (M.actionWeights p) h.1 at eq
    rw [weights] at eq
    exact mul_right_cancel₀ mass.ne' (eq.trans (posterior i s h).symm)
  · rintro ⟨a, mixed, bayes, rfl, rfl⟩
    exact ⟨fun ⟨i, s, c⟩ => pmf_toReal_pos_iff.mpr (mixed i s c),
      fun i s => (mem_simplexWeights.mp (PMF.toReal_mem_simplexWeights (a.strategy i s.1))).2,
      equation a mixed bayes⟩

theorem eventually_all_abs_sub_lt {V : Type*} [Finite V] {f : ℕ → V → ℝ} {g : V → ℝ}
    (lim : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (g v))) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, |f n v - g v| < ε := by
  apply eventually_all.mpr
  intro v
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (lim v) ε pos)

variable [Finite ι] [Finite E.History]

/-- A single real tolerance and finitely many real variables characterize the original
sequence-based notion of consistency. With history monomials, the inner constraints
use only polynomial equations and inequalities. -/
theorem consistent_iff_finite_constraints (a : M.BehavioralAssessment)
    (anti : M.DecisionInformationAntichain)
    (reach : (M.ActionCoordinate → ℝ) → E.History → ℝ)
    (rep : ∀ p h, reach (M.actionWeights p) h = (M.historyReachWeight p h).toReal) :
    a.IsSequentiallyConsistent anti ↔ ∀ ε : ℝ, 0 < ε →
      ∃ x y, M.InteriorBayes reach x y ∧
        (∀ v, |x v - M.actionWeights a.strategy v| < ε) ∧
        (∀ v, |y v - M.beliefWeights a v| < ε) := by
  classical
  constructor
  · rintro ⟨seq, good, converges⟩ ε pos
    have xs := eventually_all_abs_sub_lt (f := fun n => M.actionWeights (seq n).strategy)
      (g := M.actionWeights a.strategy) (fun ⟨i, s, c⟩ => (converges.strategy i s).toReal c) pos
    have ys := eventually_all_abs_sub_lt
      (f := fun n => M.beliefWeights (seq n)) (g := M.beliefWeights a)
      (fun ⟨i, s, h⟩ => (converges.belief i s).toReal h) pos
    obtain ⟨n, hx, hy⟩ := (xs.and ys).exists
    exact ⟨_, _, (M.interiorBayes_iff anti a.strategy reach rep ..).mpr
      ⟨seq n, (good n).1, (good n).2, rfl, rfl⟩, hx, hy⟩
  · intro close
    let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    have approx (n : ℕ) := close (ε n) (by dsimp [ε]; positivity)
    choose x y interior hx hy using approx
    have witnesses (n : ℕ) := (M.interiorBayes_iff anti a.strategy reach rep ..).mp (interior n)
    choose seq mixed bayes ax ay using witnesses
    have lim {f : ℕ → ℝ} {z : ℝ} (bound : ∀ n, |f n - z| < ε n) :
        Tendsto f atTop (𝓝 z) := by
      apply Metric.tendsto_nhds.mpr
      intro δ pos
      have vanishes : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      refine (vanishes.eventually (gt_mem_nhds pos)).mono fun n hn => ?_
      rw [Real.dist_eq]
      exact (bound n).trans hn
    refine ⟨seq, fun n => ⟨mixed n, bayes n⟩, ?_, ?_⟩
    · intro i s
      apply pmfConvergesPointwise_iff_toReal.mpr
      intro c
      apply lim
      intro n
      have bound := hx n
      rw [← ax n] at bound
      exact bound ⟨i, s, c⟩
    · intro i s
      apply pmfConvergesPointwise_iff_toReal.mpr
      intro h
      apply lim
      intro n
      have bound := hy n
      rw [← ay n] at bound
      exact bound ⟨i, s, h⟩

end GameTheory.Protocol.InformationModel
