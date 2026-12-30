module

/-
# The pure embedding as a PMF-mixture simulation

Every mixed deviation is already a PMF over pure deviations. Integration of
each actual randomized deviation remains the separate numerical condition.
-/

public import GameTheory.Core.PureEmbedding
public import GameTheory.Compilation.MixtureSimulation

@[expose] public section

noncomputable section

namespace GameTheory.GameForm

open GameTheory.Math.Probability

universe uι us uo

variable {Player : Type uι} [Fintype Player] [DecidableEq Player]

/-- Pure profiles embed into the canonical mixed extension, with the
replacement PMF itself as the source-deviation mixture. -/
def mixedSimulation (source : GameForm.{uι, us, uo} Player) :
    MixtureSimulationOn source source.mixed id id (fun _ _ => True) where
  compileStrategy _ := PMF.pure
  honest_law profile := by
    have hprofile : Profile.map (fun _ => PMF.pure) profile =
        source.purify profile := by
      funext who
      rfl
    rw [hprofile, PMF.map_id, PMF.map_id]
    exact source.mixed_play_purify profile
  compiled_considered _ _ := trivial
  deviation_mixture profile who replacement _ := by
    refine ⟨replacement, ?_⟩
    simp only [PMF.map_id]
    exact source.mixed_play_update_purify profile who replacement

end GameTheory.GameForm
