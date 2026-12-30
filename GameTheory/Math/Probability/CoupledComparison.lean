module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.ExpectationAlgebra

@[expose] public section

/-! # Comparing value functions by a well-founded coupling -/

namespace GameTheory.Math.Probability

/-- Compare two value functions by induction on pairs. At a related pair,
either prove the payoff bound directly or take a coupled step with
progress and enough remaining expected slack. The two marginals may
come from different stepping or stopping rules. -/
theorem value_le_of_coupled_frontiers {A B : Type*}
    (candidate : A → ℝ) (reference : B → ℝ) (related : A × B → Prop)
    (progress : (A × B) → (A × B) → Prop) (terminates : WellFounded progress)
    (slack : A × B → ℝ)
    (step : ∀ pair, related pair →
      candidate pair.1 ≤ reference pair.2 + slack pair ∨
      ∃ joint : PMF (A × B),
        candidate pair.1 ≤ expect (joint.map Prod.fst) candidate ∧
        expect (joint.map Prod.snd) reference ≤ reference pair.2 ∧
        (∀ next ∈ joint.support, related next ∧ progress next pair) ∧
        expect joint slack ≤ slack pair ∧
        PayoffIntegrable joint (candidate ∘ Prod.fst) ∧
        PayoffIntegrable joint (reference ∘ Prod.snd) ∧ PayoffIntegrable joint slack) :
    ∀ pair, related pair → candidate pair.1 ≤ reference pair.2 + slack pair := by
  intro pair
  induction pair using terminates.induction with
  | h pair ih =>
    intro admitted
    rcases step pair admitted with direct |
      ⟨joint, first, second, advance, budget, firstIntegrable, secondIntegrable, slackIntegrable⟩
    · exact direct
    rw [expect_map] at first second
    have compared : expect joint (candidate ∘ Prod.fst) ≤
        expect joint (fun next => (reference ∘ Prod.snd) next + slack next) := by
      apply expect_mono _ firstIntegrable (payoffIntegrable_add secondIntegrable slackIntegrable)
      intro next reached
      obtain ⟨valid, smaller⟩ := advance next reached
      exact ih next smaller valid
    rw [expect_add secondIntegrable slackIntegrable] at compared
    exact first.trans (compared.trans (add_le_add second budget))

end GameTheory.Math.Probability
