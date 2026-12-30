module

/- Copyright (c) 2026 GameTheory contributors. All rights reserved. -/

public import GameTheory.Core.Approximate

@[expose] public section

/-! # Local transfer by PMF mixtures of unilateral deviations -/

noncomputable section

namespace GameTheory.GameForm

open GameTheory.Math.Probability

universe uι us uo us' uo' uv

section DirectTransfer

variable {Player : Type uι} [DecidableEq Player]
variable {source : GameForm.{uι, us, uo} Player}
variable {target : GameForm.{uι, us', uo'} Player}
variable {Observation : Type uv}
variable {sourceObserve : source.sig.Outcome → Observation}
variable {targetObserve : target.sig.Outcome → Observation}

/-- Reflection needs only the comparisons against compiled deviations at this profile. -/
theorem isεNash_of_compiled_deviations
    (compile : (who : Player) → source.sig.Strategy who → target.sig.Strategy who)
    (honest_law : ∀ profile,
      (target.play (Profile.map compile profile)).map targetObserve =
        (source.play profile).map sourceObserve)
    (value : Observation → Player → ℝ) (ε : ℝ) (profile : Profile source.sig)
    (hcompiled : ∀ who (replacement : source.sig.Strategy who),
      euPreferenceWithin ε (fun outcome player => value (targetObserve outcome) player) who
        (target.play (Profile.map compile profile))
        (target.play (Profile.update (Profile.map compile profile) who
          (compile who replacement)))) :
    IsεNash source (fun outcome who => value (sourceObserve outcome) who) ε profile := by
  have hexpectation : ∀ (players : Profile source.sig) who,
      UtilityHasExpectation (fun outcome player => value (targetObserve outcome) player) who
          (target.play (Profile.map compile players)) ↔
        UtilityHasExpectation (fun outcome player => value (sourceObserve outcome) player) who
          (source.play players) := fun players who =>
    hasExpectation_observed_law_iff _ _ targetObserve sourceObserve
      (fun observation => value observation who) (honest_law players)
  have hvalue : ∀ (players : Profile source.sig) who,
      extendedExpectedUtility (fun outcome player => value (targetObserve outcome) player) who
          (target.play (Profile.map compile players)) =
        extendedExpectedUtility (fun outcome player => value (sourceObserve outcome) player) who
          (source.play players) := fun players who =>
    extendedExpect_observed_law_eq _ _ targetObserve sourceObserve
      (fun observation => value observation who) (honest_law players)
  rw [GameTheory.isεNash_iff]
  intro who replacement
  obtain ⟨htbase, htdev, hle⟩ := hcompiled who replacement
  rw [← Profile.map_update compile profile who replacement] at htdev hle
  rw [hvalue, hvalue] at hle
  exact ⟨(hexpectation _ _).1 htbase, (hexpectation _ _).1 htdev, hle⟩

/-- Honest observed-law equality reflects approximate Nash; no target
strategy representation is needed in this direction. -/
theorem isεNash_of_honest_law
    (compile : (who : Player) → source.sig.Strategy who → target.sig.Strategy who)
    (honest_law : ∀ profile,
      (target.play (Profile.map compile profile)).map targetObserve =
        (source.play profile).map sourceObserve)
    (value : Observation → Player → ℝ) (ε : ℝ) (profile : Profile source.sig)
    (htarget : IsεNash target (fun outcome who => value (targetObserve outcome) who) ε
      (Profile.map compile profile)) :
    IsεNash source (fun outcome who => value (sourceObserve outcome) who) ε profile := by
  apply isεNash_of_compiled_deviations compile honest_law value ε profile
  intro who replacement
  exact (GameTheory.isεNash_iff _ _).mp htarget who (compile who replacement)

/-- Exact Nash is the zero-slack specialization of honest-law reflection. -/
theorem isNash_of_honest_law
    (compile : (who : Player) → source.sig.Strategy who → target.sig.Strategy who)
    (honest_law : ∀ profile,
      (target.play (Profile.map compile profile)).map targetObserve =
        (source.play profile).map sourceObserve)
    (value : Observation → Player → ℝ) (profile : Profile source.sig)
    (htarget : IsNash target (euPreference fun outcome who => value (targetObserve outcome) who)
      (Profile.map compile profile)) :
    IsNash source (euPreference fun outcome who => value (sourceObserve outcome) who)
      profile := by
  rw [GameTheory.isNash_iff_isεNash_zero] at htarget ⊢
  exact isεNash_of_honest_law compile honest_law value 0 profile htarget

/-- An arbitrary PMF mixture of source deviations preserves each considered
deviation comparison when its actual target law has an expected utility. -/
theorem considered_deviations_of_isεNash_of_mixtures
    (profile : Profile source.sig) (targetProfile : Profile target.sig)
    (Considered : (who : Player) → target.sig.Strategy who → Prop)
    (honest_law : (target.play targetProfile).map targetObserve =
      (source.play profile).map sourceObserve)
    (deviation_mixture : ∀ who replacement, Considered who replacement →
      ∃ alternatives : PMF (source.sig.Strategy who),
        (target.play (Profile.update targetProfile who replacement)).map targetObserve =
          alternatives.bind fun alternative =>
            (source.play (Profile.update profile who alternative)).map sourceObserve)
    (value : Observation → Player → ℝ) (ε : ℝ)
    (hdev : ∀ who replacement, Considered who replacement →
      UtilityHasExpectation (fun outcome player => value (targetObserve outcome) player) who
        (target.play (Profile.update targetProfile who replacement)))
    (hsource : IsεNash source
      (fun outcome who => value (sourceObserve outcome) who) ε profile) :
    ∀ who replacement, Considered who replacement →
      euPreferenceWithin ε (fun outcome player => value (targetObserve outcome) player) who
        (target.play targetProfile)
        (target.play (Profile.update targetProfile who replacement)) := by
  rw [GameTheory.isεNash_iff] at hsource
  intro who replacement hconsidered
  obtain ⟨alternatives, hlaw⟩ := deviation_mixture who replacement hconsidered
  obtain ⟨hsbase, _, _⟩ := hsource who (profile who)
  have hbase : extendedExpectedUtility
      (fun outcome player => value (targetObserve outcome) player) who
      (target.play targetProfile) =
        extendedExpectedUtility (fun outcome player => value (sourceObserve outcome) player)
          who (source.play profile) :=
    extendedExpect_observed_law_eq _ _ targetObserve sourceObserve
      (fun observation => value observation who) honest_law
  have hdevValue : extendedExpectedUtility
      (fun outcome player => value (targetObserve outcome) player) who
      (target.play (Profile.update targetProfile who replacement)) =
        extendedExpect (alternatives.bind fun alternative =>
            (source.play (Profile.update profile who alternative)).map sourceObserve)
          (fun observation => value observation who) := by
    rw [← hlaw]
    exact (extendedExpect_map targetObserve _ (fun observation => value observation who)).symm
  refine ⟨(hasExpectation_observed_law_iff _ _ targetObserve sourceObserve
      (fun observation => value observation who) honest_law).2 hsbase,
    hdev who replacement hconsidered, ?_⟩
  rw [hdevValue, hbase]
  exact extendedExpect_bind_le fun alternative _ =>
    (extendedExpect_map sourceObserve _ _).trans_le (hsource who alternative).2.2

end DirectTransfer

end GameTheory.GameForm
