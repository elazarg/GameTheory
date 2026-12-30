module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace GameTheory.Protocol

/-- Rational data for checking one row, with exponents and coefficients for the
histories in its belief fiber and one continuation score per pure choice. -/
structure AssessmentRow (A H : Type) where
  /-- Proposed probability of each action in the row. -/
  action : A → ℚ
  /-- Tremble exponent of each action. -/
  order : A → ℕ
  /-- Leading coefficient of each action. -/
  weight : A → ℚ
  /-- Proposed posterior probability of each compatible history. -/
  belief : H → ℚ
  /-- Sum of the action exponents along each history. -/
  historyOrder : H → ℕ
  /-- Leading coefficient of each history, including chance factors. -/
  coefficient : H → ℚ
  /-- Least history exponent in the row. -/
  minimum : ℕ
  /-- Continuation score of the proposed strategy. -/
  score : ℚ
  /-- Continuation scores after each pure one-shot deviation. -/
  pureScore : A → ℚ

namespace AssessmentRow
variable {A H : Type} [Fintype A] [Fintype H] (r : AssessmentRow A H)

/-- Leading mass left after dividing by the least power in this row. -/
def mass (h : H) : ℚ := if r.historyOrder h = r.minimum then r.coefficient h else 0

/-- Normalization, leading-mass Bayes equations and the pure deviation tests. -/
@[mk_iff valid_iff]
structure Valid : Prop where
  action_total : ∑ a, r.action a = 1
  weight_pos : ∀ a, 0 < r.weight a
  action_eq : ∀ a, (if r.order a = 0 then r.weight a else 0) = r.action a
  belief_nonneg : ∀ h, 0 ≤ r.belief h
  belief_total : ∑ h, r.belief h = 1
  lower : ∀ h, r.minimum ≤ r.historyOrder h
  mass_pos : 0 < ∑ h, r.mass h
  posterior : ∀ h, r.belief h * (∑ k, r.mass k) = r.mass h
  optimal : ∀ a, r.pureScore a ≤ r.score

instance : Decidable r.Valid := by rw [valid_iff]; infer_instance

/-- Relabel a row along bijections of the action and history indices. -/
def reindex {B J : Type} (a : B ≃ A) (h : J ≃ H) : AssessmentRow B J where
  action := r.action ∘ a
  order := r.order ∘ a
  weight := r.weight ∘ a
  belief := r.belief ∘ h
  historyOrder := r.historyOrder ∘ h
  coefficient := r.coefficient ∘ h
  minimum := r.minimum
  score := r.score
  pureScore := r.pureScore ∘ a

theorem Valid.reindex {B J : Type} [Fintype B] [Fintype J] {r : AssessmentRow A H}
    (valid : r.Valid) (a : B ≃ A) (h : J ≃ H) : (r.reindex a h).Valid := by
  have sumMass : ∑ j, (r.reindex a h).mass j = ∑ j, r.mass j := h.sum_comp r.mass
  refine ⟨(a.sum_comp r.action).trans valid.action_total, fun b => valid.weight_pos (a b),
    fun b => valid.action_eq (a b), fun j => valid.belief_nonneg (h j),
    (h.sum_comp r.belief).trans valid.belief_total, fun j => valid.lower (h j),
    valid.mass_pos.trans_eq sumMass.symm, ?_, fun b => valid.optimal (a b)⟩
  intro j
  rw [sumMass]
  exact valid.posterior (h j)

end AssessmentRow
end GameTheory.Protocol
