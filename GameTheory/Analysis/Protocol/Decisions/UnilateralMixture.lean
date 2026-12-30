module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.StrategicRealization

@[expose] public section

/-! # Behavioral realization of a lottery over one player's continuation plans -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory

/-- With perfect recall and finitely many histories, a private lottery over one
player's behavioral policies has a single behavioral realization against the same
opponents. The equality includes every history through the supplied horizon. -/
theorem exists_behavioral_update_eq_mixture
    {ι Index : Type*} [Finite ι] [DecidableEq ι] {E : ExecutionProtocol ι}
    (M : InformationModel E) [Finite E.History] (perfect : M.PerfectRecall)
    (players : Profile M.behavioralSignature) (who : ι) (fuel : ℕ)
    (mix : PMF Index) (choice : Index → M.BehavioralPolicy who) :
    ∃ policy : M.BehavioralPolicy who,
      M.runBehavioral (Profile.update players who policy) fuel =
        mix.bind fun k => M.runBehavioral (Profile.update players who (choice k)) fuel := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite E.History
  let sites (i : ι) := Finset.univ.image fun h : E.History => M.infoOf i h.trace
  have cover : M.CoversInformationSites sites fuel := fun h _ _ _ =>
    Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩
  let fallback (i : ι) := (players i).supportFallback M
  let predraw (i : ι) (p : M.BehavioralPolicy i) := p.toMixedWithin M (sites i) (fallback i)
  let baseline := fun i => predraw i (players i)
  let law := fun p : M.MixedPolicy who =>
    M.runMixed (Profile.update (sig := M.strategicSignature.mixed) baseline who p) fuel
  have pureExpansion (p : M.MixedPolicy who) :
      law p = p.bind fun plan => law (PMF.pure plan) :=
    GameForm.mixed_play_update (M.toGameForm fuel) baseline who p
  have runChoice (k : Index) :
      law (predraw who (choice k)) =
        M.runBehavioral (Profile.update players who (choice k)) fuel := by
    have same : Profile.update (sig := M.strategicSignature.mixed) baseline who
        (predraw who (choice k)) =
        fun i => predraw i (Profile.update players who (choice k) i) := by
      funext i
      by_cases eq : i = who
      · subst i
        simp only [Profile.update_same]
      · simp only [Profile.update_of_ne _ _ eq, baseline]
    dsimp only [law]
    rw [same]
    exact M.runMixed_toMixedWithin (M.actsOnceWhereItMatters_of_perfectRecall perfect)
      sites _ fallback fuel cover
  let plans := mix.bind fun k => predraw who (choice k)
  refine ⟨MixedPolicy.toBehavioralWith (M := M) plans (fallback who), ?_⟩
  calc
    _ = law plans := (M.kuhn_behavioral_update_toMixedWithinWith perfect sites fuel cover
      players fallback who plans (fallback who)).symm
    _ = _ := by
      rw [pureExpansion, PMF.bind_bind]
      apply congrArg mix.bind
      funext k
      exact (pureExpansion _).symm.trans (runChoice k)

end GameTheory.Protocol.InformationModel
