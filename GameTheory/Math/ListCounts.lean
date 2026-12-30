module

public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Expressing a list sum by multiplicities on its ambient type -/

namespace GameTheory.Math

theorem sum_list_by_count {V : Type*} {R : Type} [DecidableEq V] [Fintype V] [Semiring R]
    (l : List V) (x : V → R) :
    ∑ v, (l.count v : R) * x v = (l.map x).sum := by
  rw [Finset.sum_list_map_count, ← Finset.sum_subset (Finset.subset_univ l.toFinset)]
  · simp only [nsmul_eq_mul]
  · intro v _ absent
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr absent), Nat.cast_zero, zero_mul]

end GameTheory.Math
