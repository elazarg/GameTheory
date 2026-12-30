module

public import GameTheory.Compilation.Nash

@[expose] public section

/-! # Fix the game, solution concept and observed law while varying fidelity -/

noncomputable section

namespace GameTheory.Tests.ImplementationFidelity

abbrev privateChoice : GameForm Unit where
  sig := { Strategy := fun _ => Bool, Outcome := Bool }
  play a := PMF.pure (a ())

def value (a : Bool) (_ : Unit) : ℝ := if a then 1 else 0

def hidden := privateChoice.nashProblem value 0 (fun _ => PMF.pure ())

theorem always_hidden (a : Profile privateChoice.sig) :
    hidden.observe a = PMF.pure () := by
  change (PMF.pure (a ())).bind _ = _
  rw [PMF.pure_bind]

theorem choose_high : hidden.Implements (PMF.pure ()) (fun a => a () = true) := by
  refine ⟨fun _ => true, rfl, always_hidden _, ?_⟩
  apply (isNash_iff_isεNash_zero _ _).mp
  rw [isNash_iff]
  intro who replacement
  cases who
  simpa only [privateChoice, Profile.update_same] using
    (euPreference_pure_iff value () true replacement).mpr (by
      cases replacement <;> norm_num [value])

/-- The low profile has exactly the intended observation. An equilibrium with
that observation exists. Requiring both of the same profile fails. -/
theorem cannot_choose_low : ¬ hidden.Implements (PMF.pure ()) (fun a => a () = false) := by
  rintro ⟨a, low, _, eq⟩
  change IsεNash privateChoice value 0 a at eq
  have opt := (isNash_iff _).mp ((isNash_iff_isεNash_zero _ _).mpr eq) () true
  have h := (euPreference_pure_iff value () false true).mp (by
    simpa only [privateChoice, low, Profile.update_same] using opt)
  norm_num [value] at h

end GameTheory.Tests.ImplementationFidelity
