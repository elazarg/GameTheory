module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.StatisticalDistanceStability

@[expose] public section

/-! # Closeness in total variation

Two laws are within `error` in total variation when every event's
probabilities differ by at most `error`. Closeness survives pushforward, chains
additively, and is preserved by a common start law with close kernels.
-/

noncomputable section

namespace GameTheory.Math.Probability.PMF

variable {α β ι : Type*}

/-- `first` and `second` give every event probabilities that differ by at most
`error`. -/
def WithinTV (error : ℝ) (first second : PMF α) : Prop :=
  ∀ event : Set α, |(first.toOuterMeasure event).toReal -
    (second.toOuterMeasure event).toReal| ≤ error

/-- The event-wise bound is exactly the bound on the half-ℓ¹ distance. -/
theorem withinTV_iff_statisticalDistance_le {error : ℝ} {μ ν : PMF α} :
    WithinTV error μ ν ↔ statisticalDistance μ ν ≤ error :=
  (statisticalDistance_le_iff μ ν error).symm

/-- A law containing a factor of another law loses at most the remaining mass. -/
theorem WithinTV.of_domination {α : Type*} (source target : PMF α)
    (factor : ℝ) (small : factor ≤ 1)
    (lower : ∀ value, factor * (source value).toReal ≤ (target value).toReal) :
    PMF.WithinTV (1 - factor) source target := by
  exact withinTV_iff_statisticalDistance_le.mpr
    (statisticalDistance_le_of_domination source target factor small lower)

theorem WithinTV.refl (μ : PMF α) : WithinTV 0 μ μ := fun event => by
  rw [sub_self, abs_zero]

theorem WithinTV.symm {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) :
    WithinTV error ν μ := fun event => by
  rw [abs_sub_comm]
  exact close event

theorem WithinTV.trans {first second : ℝ} {μ ν ρ : PMF α} (left : WithinTV first μ ν)
    (right : WithinTV second ν ρ) : WithinTV (first + second) μ ρ := fun event =>
  (abs_sub_le _ _ _).trans (add_le_add (left event) (right event))

theorem WithinTV.mono {first second : ℝ} {μ ν : PMF α} (le : first ≤ second)
    (close : WithinTV first μ ν) : WithinTV second μ ν := fun event =>
  (close event).trans le

/-- The probability of a single outcome differs by at most the error. -/
theorem WithinTV.apply {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) (a : α) :
    |(μ a).toReal - (ν a).toReal| ≤ error := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using close {a}

theorem WithinTV.eq_of_zero {μ ν : PMF α} (close : WithinTV 0 μ ν) : μ = ν := by
  ext a
  have equal := abs_nonpos_iff.mp (close.apply a)
  exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).mp
    (sub_eq_zero.mp equal)

theorem WithinTV.map {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν) (g : α → β) :
    WithinTV error (μ.map g) (ν.map g) := fun event => by
  simpa only [PMF.toOuterMeasure_map_apply] using close (g ⁻¹' event)

/-- Total variation bounds the expectation gap by the payoff width on the two supports. -/
theorem WithinTV.abs_expect_sub_le_interval {Outcome : Type*} {first second : PMF Outcome}
    {error : ℝ} (close : WithinTV error first second)
    (value : Outcome → ℝ) (low range : ℝ)
    (bounded : ∀ outcome, outcome ∈ first.support ∨ outcome ∈ second.support →
      low ≤ value outcome ∧ value outcome ≤ low + range) :
    |GameTheory.Math.Probability.expect first value -
      GameTheory.Math.Probability.expect second value| ≤ error * range := by
  obtain ⟨x, used⟩ := first.support_nonempty
  have interval := bounded x (Or.inl used)
  exact (abs_expect_sub_le_statisticalDistance_mul_range first second value low range
    bounded).trans (mul_le_mul_of_nonneg_right (withinTV_iff_statisticalDistance_le.mp close)
      (by linarith [interval.1, interval.2]))

/-- Laws within `error` in total variation have expectations within
`error * range` of a payoff whose values on both supports lie in an interval
of length `range`. -/
theorem WithinTV.expect_sub_le {error : ℝ} {μ ν : PMF α} (close : WithinTV error μ ν)
    (f : α → ℝ) (low range : ℝ)
    (bounded : ∀ a, a ∈ μ.support ∨ a ∈ ν.support → low ≤ f a ∧ f a ≤ low + range) :
    expect μ f - expect ν f ≤ error * range :=
  (le_abs_self _).trans (close.abs_expect_sub_le_interval f low range bounded)

/-- A common start law with kernels whose closeness varies with the start: the
laws are within the expected error. -/
theorem WithinTV.bind_right_expect (μ : PMF α) {first second : α → PMF β} (error : α → ℝ)
    (integrable : PayoffIntegrable μ error)
    (close : ∀ a ∈ μ.support, WithinTV (error a) (first a) (second a)) :
    WithinTV (expect μ error) (μ.bind first) (μ.bind second) := by
  apply withinTV_iff_statisticalDistance_le.mpr
  refine (statisticalDistance_bind_right_le μ first second).trans (expect_mono
    (fun a used => withinTV_iff_statisticalDistance_le.mp (close a used)) ?_ integrable)
  apply payoffIntegrable_of_bounded _ _ (C := 1)
  intro a
  rw [abs_of_nonneg (statisticalDistance_nonneg ..)]
  exact statisticalDistance_le_one ..

end GameTheory.Math.Probability.PMF
