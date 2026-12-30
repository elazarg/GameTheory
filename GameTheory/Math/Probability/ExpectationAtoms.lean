module

/- Portions copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Bounds

@[expose] public section

/-! # Atomic and finite-support expectations -/
noncomputable section
namespace GameTheory.Math.Probability

/-- A payoff confined to one atom is its value times that atom's probability.
The equality test can be any decision procedure on the carrier. -/
theorem expect_ite_eq {α : Type*} [DecidableEq α] (law : PMF α) (a : α) (value : ℝ) :
    expect law (fun actual => if a = actual then value else 0) = (law a).toReal * value := by
  unfold expect
  rw [tsum_eq_single a]
  · simp
  · intro actual different
    simp [Ne.symm different]

/-- A finite-support prior's expectation is its finite weighted sum. -/
theorem expect_eq_sum_of_support_finite {α : Type*} (law : PMF α)
    (finite : law.support.Finite) (value : α → ℝ) :
    expect law value = ∑ a ∈ finite.toFinset, (law a).toReal * value a := by
  classical
  unfold expect
  rw [tsum_eq_sum]
  intro a absent
  have zero : law a = 0 := (law.apply_eq_zero_iff a).mpr (by simpa only [Set.Finite.mem_toFinset]
    using absent)
  rw [zero, ENNReal.toReal_zero, zero_mul]

/-- The event masses of a kernel are integrable against every law. -/
theorem payoffIntegrable_toReal_toOuterMeasure {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (event : Set β) : PayoffIntegrable μ fun a => ((f a).toOuterMeasure event).toReal :=
  payoffIntegrable_of_bounded μ _ (C := 1) fun a => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using outerMeasure_le_one (f a) event)

/-- An event's indicator is integrable against every law. The decision
procedure is implicit so that any instance at the use site matches. -/
theorem payoffIntegrable_ite_one_zero {α : Type*} (μ : PMF α) (p : α → Prop)
    {decide : DecidablePred p} : PayoffIntegrable μ fun a => if p a then (1 : ℝ) else 0 :=
  payoffIntegrable_of_bounded μ _ (C := 1) fun a => by split <;> norm_num

open Classical in
/-- The real mass of an atom of a pushforward is the probability of its fiber. -/
theorem toReal_map_apply {α β : Type*} (f : α → β) (μ : PMF α) (b : β) :
    ((μ.map f) b).toReal = expect μ fun a => if b = f a then 1 else 0 := by
  rw [← PMF.bind_pure_comp, toReal_bind_apply]
  apply expect_congr_on_support
  intro a _
  by_cases same : b = f a <;> simp [PMF.pure_apply, same]

end GameTheory.Math.Probability
