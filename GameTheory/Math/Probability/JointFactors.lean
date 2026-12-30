module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-! # Recovering independent factors from proportionality and exchange -/

namespace GameTheory.Math.Probability

open scoped ENNReal

variable {X R : Type*}

/-- An optional pair with no missing mass is an independent product when each
column is proportional to the same law on the first coordinate. -/
theorem eq_bind_of_proportional [Nonempty R] {joint : PMF (Option (X × R))} {law : PMF X}
    (never : joint none = 0) (proportional : ∀ x y r,
      joint (some (x, r)) * law y = joint (some (y, r)) * law x) :
    joint = law.bind fun x =>
      (joint.map fun place => (place.map Prod.snd).getD (Classical.arbitrary R)).map
        fun r => some (x, r) := by
  classical
  have column (r : R) : joint.map (fun place => (place.map Prod.snd).getD
      (Classical.arbitrary R)) r = ∑' x, joint (some (x, r)) := by
    rw [PMF.map_apply, ← (Option.some_injective (X × R)).tsum_eq (by
      rintro (_ | place) nonzero
      · exact (nonzero (by simp [never])).elim
      · exact ⟨place, rfl⟩), tsum_prod']
    refine tsum_congr fun x => ?_
    simp only [Option.map_some, Option.getD_some]
    exact (tsum_eq_single r fun other different => ite_eq_right (Ne.symm different)).trans
      (ite_eq_left rfl)
  ext place
  rw [PMF.bind_apply]
  rcases place with _ | ⟨x, r⟩
  · rw [never]
    refine (tsum_eq_zero_iff.mpr fun x => ?_).symm
    rw [PMF.map_apply]
    simp
  · rw [tsum_eq_single x fun other different => by
      rw [PMF.map_apply]
      simp [Ne.symm different]]
    rw [PMF.map_apply, tsum_eq_single r fun other different => by simp [Ne.symm different],
      ite_eq_left rfl, column, ← ENNReal.tsum_mul_left]
    calc _ = joint (some (x, r)) * ∑' y, law y := by rw [PMF.tsum_coe, mul_one]
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => (proportional x y r).trans (mul_comm _ _)

/-- Two products whose entries can be exchanged have the same second factor. -/
theorem second_eq_of_exchange {law law' : PMF X} {hidden hidden' : PMF R}
    (exchange : ∀ x x' r r', law x * hidden r * (law' x' * hidden' r') =
      law' x' * hidden' r * (law x * hidden r')) : hidden = hidden' := by
  obtain ⟨x, member⟩ := law.support_nonempty
  obtain ⟨x', member'⟩ := law'.support_nonempty
  ext r
  have entry (r' : R) : hidden r * hidden' r' = hidden' r * hidden r' := by
    have same := exchange x x' r r'
    have nonzero : law x * law' x' ≠ 0 := mul_ne_zero member member'
    have finite : law x * law' x' ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    refine (ENNReal.mul_right_inj nonzero finite).mp ?_
    calc _ = law x * hidden r * (law' x' * hidden' r') := by ring
      _ = _ := same
      _ = _ := by ring
  calc hidden r = ∑' r', hidden r * hidden' r' := by
        rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    _ = ∑' r', hidden' r * hidden r' := tsum_congr entry
    _ = hidden' r := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

end GameTheory.Math.Probability
