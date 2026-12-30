module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Compilation.Implementation
public import GameTheory.Math.Probability.TotalVariation

@[expose] public section

/-! # Approximation of observable laws by faithful equilibria -/

namespace GameTheory.ImplementationProblem

open GameTheory.Math.Probability

variable {A B O : Type*} {P : ImplementationProblem A (PMF O)}
  {Q : ImplementationProblem B (PMF O)} {μ : PMF O} {F : A → Prop}

/-- The error concerns observations. Incentive tolerance belongs to the game. -/
def Approximates (P : ImplementationProblem A (PMF O)) (intended : PMF O) (faithful : A → Prop)
    (error : ℝ) : Prop :=
  ∃ a, faithful a ∧ PMF.WithinTV error (P.observe a) intended ∧ P.equilibrium a

theorem approximates_zero_iff : P.Approximates μ F 0 ↔ P.Implements μ F := by
  constructor
  · rintro ⟨a, f, h, e⟩
    exact ⟨a, f, h.eq_of_zero, e⟩
  · rintro ⟨a, f, h, e⟩
    exact ⟨a, f, by rw [h]; exact PMF.WithinTV.refl μ, e⟩

/-- Errors add when the second pass implements the very candidate chosen by the first. -/
theorem Approximates.trans {R : A → B → Prop} {δ ε : ℝ}
    (first : P.Approximates μ F δ)
    (second : ∀ a, F a → P.equilibrium a → Q.Approximates (P.observe a) (R a) ε) :
    Q.Approximates μ (fun b => ∃ a, F a ∧ R a b) (δ + ε) := by
  obtain ⟨a, f, l, e⟩ := first
  obtain ⟨b, r, m, eb⟩ := second a f e
  exact ⟨b, ⟨a, f, r⟩, by rw [add_comm]; exact m.trans l, eb⟩

end GameTheory.ImplementationProblem
