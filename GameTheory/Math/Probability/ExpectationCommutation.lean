module

/- Portions copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.ExpectationAlgebra

@[expose] public section

/-! # Commuting independent expectations -/
noncomputable section
namespace GameTheory.Math.Probability

/-- The two orders of expectation agree whenever the independent joint payoff is integrable. -/
theorem expect_comm {α β : Type*} (first : PMF α) (second : PMF β) (f : α → β → ℝ)
    (integrable : PayoffIntegrable (bindPairLaw first (fun _ => second)) (fun pair => f pair.1
      pair.2)) :
    expect first (fun a => expect second (f a)) =
      expect second (fun b => expect first (fun a => f a b)) := by
  have reversed : PayoffIntegrable (bindPairLaw second (fun _ => first))
      (fun pair => f pair.2 pair.1) := by
    rw [← bindPairLaw_const_map_swap]
    exact (payoffIntegrable_map_iff _ _ _).mpr integrable
  rw [← expect_bindPairLaw_tower first second (fun pair => f pair.1 pair.2) integrable,
    ← expect_bindPairLaw_tower second first (fun pair => f pair.2 pair.1) reversed,
    ← bindPairLaw_const_map_swap, expect_map]
  rfl

/-- Expectations commute when the outer law is finitely supported and the inner
integrand is integrable at every supported outer point. The inner law may have
infinite support. -/
theorem expect_comm_of_support_finite_left {α β : Type*} (μ : PMF α) (ν : PMF β)
    (μFinite : μ.support.Finite) (g : α → β → ℝ)
    (integrable : ∀ a ∈ μ.support, PayoffIntegrable ν (g a)) :
    expect μ (fun a => expect ν (fun b => g a b)) =
      expect ν (fun b => expect μ (fun a => g a b)) := by
  apply expect_comm
  apply payoffIntegrable_bind_of_finite_support _ _ _ μFinite
  intro a ha
  exact (payoffIntegrable_map_iff _ _ _).mpr (integrable a ha)

/-- Independent expectations under finitely supported laws commute. -/
theorem expect_comm_of_support_finite {α β : Type*} (μ : PMF α) (ν : PMF β)
    (μFinite : μ.support.Finite) (νFinite : ν.support.Finite) (g : α → β → ℝ) :
    expect μ (fun a => expect ν (fun b => g a b)) =
      expect ν (fun b => expect μ (fun a => g a b)) := by
  exact expect_comm_of_support_finite_left μ ν μFinite g
    (fun a _ => payoffIntegrable_of_finite_support ν (g a) νFinite)

end GameTheory.Math.Probability
