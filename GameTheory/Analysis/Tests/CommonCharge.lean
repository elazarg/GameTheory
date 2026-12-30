module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.CommonCharge

@[expose] public section

/-! # Common charges for binary observations -/

noncomputable section

namespace GameTheory.Tests.CommonCharge

open GameTheory.Enforcement GameTheory.Math.Probability

def fair : PMF Bool :=
  mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure false) (PMF.pure true)

def prescribed (comparison : Bool) : PMF Bool := PMF.pure comparison

def opposite (comparison : Bool) : PMF Bool := PMF.pure (!comparison)

/-- Each comparison alone can levy a unit charge on its deviating observation. -/
theorem opposite_individually_deterred (comparison : Bool) :
    ∃ charge : Bool → ℝ, (∀ o, charge o ∈ Set.Icc 0 1) ∧
      1 ≤ expect (opposite comparison) charge - expect (prescribed comparison) charge := by
  refine ⟨fun o => if o = !comparison then 1 else 0, ?_, ?_⟩
  · intro o
    by_cases same : o = !comparison <;> norm_num [same]
  · cases comparison <;> norm_num [opposite, prescribed, expect_pure]

/-- Mixing the comparisons equally cancels their observation gaps while retaining their gains. -/
theorem opposite_no_common_charge {deposit : ℝ} (nonneg : 0 ≤ deposit) :
    ¬ ∃ charge : Bool → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧
      ∀ i, 1 ≤ expect (opposite i) charge - expect (prescribed i) charge := by
  rw [exists_common_charge_iff prescribed opposite (fun _ => 1) deposit nonneg]
  intro tests
  have same : fair.bind opposite = fair.bind prescribed := by
    simp only [fair, mix_bind, PMF.pure_bind, opposite, prescribed, Bool.not_false, Bool.not_true]
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      mix_swap (1 / 2) (by norm_num) (by norm_num) (PMF.pure false) (PMF.pure true)
  have failed := tests fair
  norm_num [same, expect_constant, statisticalDistance] at failed

def compatibleDeviation (comparison : Bool) : PMF Bool :=
  if comparison then fair else PMF.pure true

def compatibleGain (comparison : Bool) : ℝ := if comparison then 1 / 2 else 1

/-- A certain violation with gain one and a fair violation with gain one half
have a common charge precisely at deposits of at least one. -/
theorem compatible_common_charge_iff {deposit : ℝ} (nonneg : 0 ≤ deposit) :
    (∃ charge : Bool → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧
      ∀ i, compatibleGain i ≤ expect (compatibleDeviation i) charge -
        expect (PMF.pure false) charge) ↔ 1 ≤ deposit := by
  constructor
  · intro charge
    have tests := (exists_common_charge_iff (fun _ => PMF.pure false) compatibleDeviation
      compatibleGain deposit nonneg).mp charge
    have threshold := tests (PMF.pure false)
    simp only [PMF.pure_bind, expect_pure, compatibleDeviation, compatibleGain, Bool.false_eq_true,
      ↓reduceIte] at threshold
    exact threshold.trans (by
      simpa using mul_le_mul_of_nonneg_right
        (statisticalDistance_le_one (PMF.pure true) (PMF.pure false)) nonneg)
  · intro enough
    refine ⟨fun o => if o then 1 else 0, ?_, ?_⟩
    · intro o
      cases o <;> simp [enough, nonneg]
    · intro i
      cases i <;> norm_num [compatibleGain, compatibleDeviation, fair, expect_mix_of_finite,
        expect_pure]

/-- The second observation occurs under fair play and is certain after a switch.
A charge of two on it deters a unit gain. Exempting it eliminates every deterrent. -/
theorem exempt_observation_prevents_deterrence :
    (∃ charge : Bool → ℝ, (∀ o, charge o ∈ Set.Icc 0 2) ∧
      1 ≤ expect (PMF.pure true) charge - expect fair charge) ∧
    ∀ deposit : ℝ, 0 ≤ deposit →
      ¬ ∃ charge : Bool → ℝ, (∀ o, charge o ∈ Set.Icc 0 deposit) ∧ charge true = 0 ∧
        1 ≤ expect (PMF.pure true) charge - expect fair charge := by
  constructor
  · refine ⟨fun o => if o then 2 else 0, ?_, ?_⟩
    · intro o
      cases o <;> norm_num
    · norm_num [fair, expect_mix_of_finite, expect_pure]
  · rintro deposit nonneg ⟨charge, bounds, free, covers⟩
    have test := (exists_common_charge_exempt_iff {true} (fun _ : Unit => fair)
      (fun _ => PMF.pure true) (fun _ => 1) deposit nonneg).mp
      ⟨charge, bounds, by simpa using free, fun _ => covers⟩ (PMF.pure ())
    have empty : {o | (fair o).toReal < (PMF.pure true o).toReal} \ {true} = ∅ := by
      ext o
      cases o <;> simp [PMF.pure_apply, ENNReal.toReal_nonneg]
    simp only [expect_pure, PMF.pure_bind, chargeableAdvantage, empty] at test
    norm_num at test

end GameTheory.Tests.CommonCharge
