module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.ObservableSanctionBound
public import GameTheory.Analysis.SimultaneousComparison

@[expose] public section

/-! # One observable charge for a family of incentive comparisons

The monitor chooses an event to charge at the full deposit. Its opponent
chooses a comparison. A mixed monitor is equivalent in expectation to a
single bounded charge. Against a fixed lottery of comparisons the most
effective event contains the nonexempt observations whose probability
increases. Without exemptions its advantage is total variation distance.
-/

noncomputable section

namespace GameTheory.Enforcement

open Math.Probability

universe u

private theorem expect_difference {α : Type*} [Finite α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a - g a) = expect p f - expect p g :=
  expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)

/-- The increase in probability on nonexempt observations that become more likely. -/
def chargeableAdvantage {O : Type*} (exempt : Set O) (d p : PMF O) : ℝ :=
  let event := {o | (p o).toReal < (d o).toReal} \ exempt
  (d.toOuterMeasure event).toReal - (p.toOuterMeasure event).toReal

@[simp] theorem chargeableAdvantage_empty {O : Type*} (d p : PMF O) :
    chargeableAdvantage ∅ d p = statisticalDistance d p := by
  simp only [chargeableAdvantage, Set.sdiff_empty, statisticalDistance_eq_positive_event]

/-- The best permissible event dominates every bounded charge that respects the exemptions. -/
theorem charge_difference_le {O : Type*} [Finite O] (exempt : Set O) (d p : PMF O)
    (charge : O → ℝ) {deposit : ℝ} (bounds : ∀ o, charge o ∈ Set.Icc 0 deposit)
    (silent : ∀ o ∈ exempt, charge o = 0) :
    expect d charge - expect p charge ≤ chargeableAdvantage exempt d p * deposit := by
  classical
  let _ := Fintype.ofFinite O
  unfold chargeableAdvantage
  dsimp only
  rw [← expect_indicator, ← expect_indicator, expect_eq_sum, expect_eq_sum, expect_eq_sum,
    expect_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro o _
  rw [← sub_mul, ← sub_mul]
  by_cases free : o ∈ exempt
  · simp [free, silent o free]
  by_cases inc : (p o).toReal < (d o).toReal
  · simpa [free, inc] using mul_le_mul_of_nonneg_left (bounds o).2 (sub_nonneg.mpr inc.le)
  · simpa [free, inc] using
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt inc)) (bounds o).1

/-- A common charge can exempt an arbitrary set of observations. For each
lottery only the increase on nonexempt observations can cover its gains. -/
theorem exists_common_charge_exempt_iff {I O : Type u} [Finite I] [Finite O]
    (exempt : Set O) (prescribed deviating : I → PMF O) (gain : I → ℝ) (deposit : ℝ)
    (nonneg : 0 ≤ deposit) :
    (∃ charge : O → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧ (∀ o ∈ exempt, charge o = 0) ∧
      ∀ i, gain i ≤ expect (deviating i) charge - expect (prescribed i) charge) ↔
    ∀ lottery : PMF I, expect lottery gain ≤
      chargeableAdvantage exempt (lottery.bind deviating) (lottery.bind prescribed) * deposit := by
  classical
  constructor
  · rintro ⟨charge, bounds, silent, covers⟩ lottery
    have h := expect_mono (μ := lottery) (fun i _ => covers i)
      (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
    rw [expect_difference, ← expect_bind_of_finite, ← expect_bind_of_finite] at h
    exact h.trans (charge_difference_le exempt _ _ charge bounds silent)
  intro tests
  let levy (event : Set O) (o : O) := (if o ∈ event then (1 : ℝ) else 0) * deposit
  let price (s : Set O) := levy (s \ exempt)
  let margin (s : Set O) (i : I) :=
    expect (deviating i) (price s) - expect (prescribed i) (price s) - gain i
  have responds : ∀ lottery : PMF I, ∃ event, 0 ≤ expect lottery (margin event) := by
    intro lottery
    let p := lottery.bind prescribed
    let d := lottery.bind deviating
    refine ⟨{o | (p o).toReal < (d o).toReal}, ?_⟩
    dsimp only [margin]
    rw [expect_difference, expect_difference, ← expect_bind_of_finite,
      ← expect_bind_of_finite, sub_nonneg]
    dsimp only [price, levy]
    rw [expect_mul_const, expect_mul_const, expect_indicator, expect_indicator, ← sub_mul]
    exact tests lottery
  obtain ⟨monitor, covers⟩ := (exists_common_lottery_iff margin 0).mpr responds
  let charge (o : O) := expect monitor (fun s => price s o)
  have mean (law : PMF O) :
      expect monitor (fun s => expect law (price s)) = expect law charge :=
    expect_comm_of_support_finite monitor law (Set.toFinite _) (Set.toFinite _) price
  refine ⟨charge, fun o => ⟨expect_nonneg _ _ ?_, expect_le_const _ _
    (payoffIntegrable_of_finite ..) _ ?_⟩, ?_, ?_⟩
  · intro s _
    dsimp only [price, levy]
    split <;> simp [nonneg]
  · intro s _
    dsimp only [price, levy]
    split <;> simp [nonneg]
  · intro o free
    simp [charge, price, levy, free, expect_zero]
  · intro i
    have safe := covers i
    dsimp only [margin] at safe
    rw [expect_difference, expect_difference, expect_constant, mean, mean, sub_nonneg] at safe
    exact safe

/-- A single charge in the given interval covers all gains exactly when
every lottery of comparisons passes the aggregate observation test.
Charges may be positive on prescribed observations. -/
theorem exists_common_charge_iff {I O : Type u} [Finite I] [Finite O]
    (prescribed deviating : I → PMF O) (gain : I → ℝ) (deposit : ℝ)
    (nonneg : 0 ≤ deposit) :
    (∃ charge : O → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧
      ∀ i, gain i ≤ expect (deviating i) charge - expect (prescribed i) charge) ↔
    ∀ lottery : PMF I, expect lottery gain ≤
      statisticalDistance (lottery.bind deviating) (lottery.bind prescribed) * deposit := by
  simpa using exists_common_charge_exempt_iff ∅ prescribed deviating gain deposit nonneg

end GameTheory.Enforcement
