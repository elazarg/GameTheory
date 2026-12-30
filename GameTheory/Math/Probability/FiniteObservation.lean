module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Expectation

@[expose] public section

/-! # Finite linear equations for observed probability laws -/

namespace GameTheory.Math.Probability

variable {A B O : Type*}

/-- The mass of one observation in a finite pushforward. -/
def fiberWeight {R : Type*} [AddCommMonoid R] [Fintype A] [DecidableEq O]
    (f : A → O) (x : A → R) (observed : O) : R :=
  ∑ a : A, if observed = f a then x a else 0

theorem fiberWeight_eq [Fintype A] [DecidableEq O] (μ : PMF A) (f : A → O) (o : O) :
    fiberWeight f (fun a => (μ a).toReal) o = ((μ.map f) o).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · unfold fiberWeight
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all
  · intro a _
    split <;> simp [μ.apply_ne_top]

/-- A finite list of fiber equations checks equality with an arbitrary prescribed law.
The observed atoms account for total mass one, even if the codomain is infinite. -/
theorem map_eq_iff_fiberWeight [Fintype A] [DecidableEq O]
    (μ : PMF A) (f : A → O) (ν : PMF O) :
    μ.map f = ν ↔ ∀ a, fiberWeight f (fun b => (μ b).toReal) (f a) = (ν (f a)).toReal := by
  simp only [fiberWeight_eq]
  constructor
  · intro same a; rw [same]
  · intro atoms
    have le (o : O) : (μ.map f) o ≤ ν o := by
      by_cases h : (μ.map f) o = 0
      · simp [h]
      obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h)
      exact ((ENNReal.toReal_eq_toReal_iff' ((μ.map f).apply_ne_top _) (ν.apply_ne_top _)).mp
        (atoms a)).le
    ext o
    apply le_antisymm (le o)
    by_contra! strict
    have cap : (∑' b, (μ.map f) b) ≠ ⊤ := by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top
    have impossible := ENNReal.tsum_lt_tsum cap le strict
    rw [PMF.tsum_coe (μ.map f), PMF.tsum_coe ν] at impossible
    exact (lt_irrefl _ impossible)

/-- Compare every output label of a finite rational pushforward, including labels
outside the image. This is the executable test used by the witness reader. -/
def checkPushforward [Fintype A] [Fintype O] [DecidableEq O]
    (f : A → O) (x : A → ℚ) (y : O → ℚ) : Bool :=
  decide (∀ o, fiberWeight f x o = y o)

end GameTheory.Math.Probability
