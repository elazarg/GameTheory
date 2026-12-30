module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! # Summing masses over optional outcomes and observation fibers -/

namespace GameTheory.Math.Probability

open scoped ENNReal

variable {α β : Type*}

theorem tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  classical
  rw [tsum_eq_add_tsum_ite none]
  refine congrArg _ ?_
  rw [← (Option.some_injective α).tsum_eq (by
    rintro (_ | a) nonzero
    · exact (nonzero (ite_eq_left rfl)).elim
    · exact ⟨a, rfl⟩)]
  exact tsum_congr fun a => ite_eq_right (Option.some_ne_none a)

/-- Sum over the outcomes that have a prescribed observation, then over observations. -/
theorem tsum_fibers (read : α → β) (f : α → ℝ≥0∞) :
    ∑' b, ∑' a, {a | read a = b}.indicator f a = ∑' a, f a := by
  simpa only [tsum_subtype] using! tsum_fiberwise f read

end GameTheory.Math.Probability
