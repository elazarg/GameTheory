module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Support
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Finite laws with rational atom probabilities -/

namespace GameTheory.Math.Probability

/-- Exact finite rational branching, independently of how the atoms are encoded. -/
structure FiniteRational {α : Type*} (law : PMF α) : Prop where
  finite : law.support.Finite
  mass : ∀ a, ∃ q : ℚ, (law a).toReal = q

namespace FiniteRational

variable {α β : Type*}

theorem pure (a : α) : FiniteRational (PMF.pure a) := by
  classical
  refine ⟨by simp, fun x => ?_⟩
  by_cases same : x = a
  · exact ⟨1, by simp [same]⟩
  · exact ⟨0, by simp [PMF.pure_apply, same]⟩

theorem uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteRational (uniformLaw α) :=
  ⟨Set.toFinite _, fun _ => ⟨(Fintype.card α : ℚ)⁻¹, by simp⟩⟩

theorem bind {law : PMF α} {next : α → PMF β} (outer : FiniteRational law)
    (inner : ∀ a ∈ law.support, FiniteRational (next a)) : FiniteRational (law.bind next) := by
  classical
  refine ⟨bind_support_finite outer.finite (fun a ha => (inner a ha).finite), fun b => ?_⟩
  let atoms := outer.finite.toFinset
  choose p hp using outer.mass
  have rational (a : α) (ha : a ∈ atoms) := (inner a (outer.finite.mem_toFinset.mp ha)).mass b
  choose q hq using rational
  refine ⟨∑ a ∈ atoms.attach, p a * q a a.property, ?_⟩
  rw [PMF.bind_apply, tsum_eq_sum (s := atoms), ENNReal.toReal_sum]
  · simp only [Rat.cast_sum, Rat.cast_mul, ← hp, ← hq, ENNReal.toReal_mul]
    exact (Finset.sum_attach atoms (fun a => (law a).toReal * ((next a) b).toReal)).symm
  · intro a _
    exact ENNReal.mul_ne_top (law.apply_ne_top a) ((next a).apply_ne_top b)
  · intro a ha
    rw [show law a = 0 from by simpa [atoms, PMF.mem_support_iff] using ha, zero_mul]

theorem map {law : PMF α} (h : FiniteRational law) (f : α → β) : FiniteRational (law.map f) :=
  h.bind fun a _ => pure (f a)

end FiniteRational
end GameTheory.Math.Probability
