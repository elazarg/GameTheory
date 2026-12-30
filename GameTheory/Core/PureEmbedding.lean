module

/-
# The pure embedding and approximate Nash equilibrium

Every mixed deviation is already a PMF over pure deviations. Integration of
each actual randomized deviation remains the separate numerical condition.
-/

public import GameTheory.Core.Mixed
public import GameTheory.Core.MixtureTransfer

@[expose] public section

noncomputable section

namespace GameTheory.GameForm

open GameTheory.Math.Probability

universe uι us uo

variable {Player : Type uι} [Fintype Player] [DecidableEq Player]

/-- A randomized deviation at a pure profile mixes the corresponding pure deviations. -/
theorem mixed_play_update_purify (source : GameForm.{uι, us, uo} Player)
    (profile : Profile source.sig) (who : Player) (replacement : PMF (source.sig.Strategy who)) :
    source.mixed.play (Profile.update (source.purify profile) who replacement) =
      replacement.bind fun alternative => source.play (Profile.update profile who alternative) := by
  rw [mixed_play_update]
  congr 1
  funext alternative
  rw [purify_update, mixed_play_purify]

/-- The pure embedding has an exact approximate-Nash characterization, with no
finite strategy-carrier premise: every randomized deviation must have an
expected utility. -/
theorem isεNash_purify_iff (source : GameForm.{uι, us, uo} Player)
    (utility : source.sig.Outcome → Player → ℝ) (ε : ℝ)
    (profile : Profile source.sig) :
    IsεNash source.mixed utility ε (source.purify profile) ↔
      IsεNash source utility ε profile ∧
        ∀ (who : Player) (replacement : PMF (source.sig.Strategy who)),
          UtilityHasExpectation utility who
            (source.mixed.play (Profile.update
              (source.purify profile) who replacement)) := by
  have honest : ∀ p : Profile source.sig,
      (source.mixed.play (source.purify p)).map id = (source.play p).map id := by
    intro p
    rw [mixed_play_purify]
  constructor
  · intro eq
    refine ⟨isεNash_of_honest_law (source := source) (target := source.mixed)
      (sourceObserve := id) (targetObserve := id) (fun _ => PMF.pure) honest utility ε profile eq,
      fun who a => ((GameTheory.isεNash_iff _ _).mp eq who a).2.1⟩
  · rintro ⟨eq, dev⟩
    apply (GameTheory.isεNash_iff _ _).mpr
    intro who a
    refine considered_deviations_of_isεNash_of_mixtures (source := source)
      (target := source.mixed) (sourceObserve := id) (targetObserve := id)
      profile (source.purify profile) (fun _ _ => True) (honest profile) ?_ utility ε
      (fun i b _ => dev i b) eq who a trivial
    intro i b _
    refine ⟨b, ?_⟩
    simp only [PMF.map_id]
    exact source.mixed_play_update_purify profile i b

end GameTheory.GameForm
