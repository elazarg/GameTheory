module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Decisions.CoupledContinuations
public import GameTheory.Math.Probability.ExpectationMixture

@[expose] public section

/-! # A continuation comparison with a stuttering step

The reference performs an administrative step before both sides sample the
same bit. On a false draw the candidate exits with zero and the reference
keeps one quarter. The supported coupling pairs equal draws.
-/

noncomputable section

namespace GameTheory.Tests.CoupledContinuations

open GameTheory.Math.Probability

abbrev Pair := Option Bool × (Bool × Option Bool)

def candidate : Option Bool → ℝ
  | none => 1 / 2
  | some false => 0
  | some true => 1

def reference : Bool × Option Bool → ℝ
  | (_, none) => 5 / 8
  | (_, some false) => 1 / 4
  | (_, some true) => 1

def start : Pair := (none, false, none)
private def ready : Pair := (none, true, none)
private def drawn (bit : Bool) : Pair := (some bit, true, some bit)

private def rank (pair : Pair) : Nat :=
  if pair.1.isSome then 0 else if pair.2.1 then 1 else 2

/-- The source preparation step can be coupled with doing nothing on the
candidate side, and a strict payoff comparison at one branch is permitted. -/
theorem prepared_reference_dominates :
    candidate start.1 ≤ reference start.2 := by
  let related : Pair → Prop := fun pair =>
    pair = start ∨ pair = ready ∨ ∃ bit, pair = drawn bit
  have comparison := value_le_of_coupled_frontiers candidate reference related
    (fun next current => rank next < rank current) (measure rank).wf (fun _ => 0) (by
      intro pair admitted
      rcases admitted with rfl | rfl | ⟨bit, rfl⟩
      · refine .inr ⟨PMF.pure ready, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [PMF.pure_map, expect_pure]
          exact le_rfl
        · rw [PMF.pure_map, expect_pure]
          exact le_rfl
        · intro next used
          rw [PMF.mem_support_pure_iff] at used
          subst next
          exact ⟨Or.inr (Or.inl rfl), by decide⟩
        · simp [expect_constant]
        all_goals exact payoffIntegrable_of_finite _ _
      · let joint := mix (1 / 2 : ℝ) (by norm_num) (by norm_num)
          (PMF.pure (drawn false)) (PMF.pure (drawn true))
        refine .inr ⟨joint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [expect_map]
          norm_num [joint, expect_mix_of_finite, expect_pure, Function.comp_def, candidate,
            ready, drawn]
        · rw [expect_map]
          norm_num [joint, expect_mix_of_finite, expect_pure, Function.comp_def, reference,
            ready, drawn]
        · intro next used
          have choices : next = drawn false ∨ next = drawn true := by
            by_contra neither
            push Not at neither
            apply (PMF.mem_support_iff _ _).mp used
            simp [joint, mix_apply, PMF.pure_apply, neither.1, neither.2]
          rcases choices with rfl | rfl
          · exact ⟨Or.inr (Or.inr ⟨false, rfl⟩), by decide⟩
          · exact ⟨Or.inr (Or.inr ⟨true, rfl⟩), by decide⟩
        · simp [expect_constant]
        all_goals exact payoffIntegrable_of_finite _ _
      · exact .inl (by cases bit <;> norm_num [candidate, reference, drawn]))
    start (Or.inl rfl)
  simpa only [add_zero] using comparison

end GameTheory.Tests.CoupledContinuations
