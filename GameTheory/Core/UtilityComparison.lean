module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Core.Approximate

@[expose] public section

/-! # Nash preservation under support-local utility comparison

A payoff change preserves the prescribed equilibrium when it leaves honest
payoffs unchanged and never increases a deviating player's payoff on that
deviation's support. Only the new deviation payoffs need a separate expectation
existence premise; the original equilibrium and honest-support equality supply
all remaining expectation facts.
-/

noncomputable section

namespace GameTheory

open Math.Probability

universe uι us uo us' uo'

variable {ι : Type uι} [DecidableEq ι] {form : GameForm.{uι, us, uo} ι}
variable {upper lower : form.sig.Outcome → ι → ℝ} {ε : ℝ} {profile : Profile form.sig}

/-- Integrable payoffs allow approximate Nash to be expressed using real
expected utilities, including on infinite history carriers. Only unilateral
replacements have to be integrable. -/
theorem isεNash_iff_expect_le_of_integrable (utility : form.sig.Outcome → ι → ℝ)
    (integrable : ∀ who replacement,
      UtilityIntegrable utility who (form.play (Profile.update profile who replacement))) :
    IsεNash form utility ε profile ↔
      ∀ who replacement,
        expect (form.play (Profile.update profile who replacement)) (utility · who) ≤
          expect (form.play profile) (utility · who) + ε := by
  rw [isεNash_iff]
  refine forall_congr' fun who => forall_congr' fun replacement => ?_
  have honest := integrable who (profile who)
  rw [Profile.update_eq_self] at honest
  have deviating := integrable who replacement
  rw [extendedExpectedUtility_eq deviating, extendedExpectedUtility_eq honest,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact ⟨fun compared => compared.2.2, fun compared =>
    ⟨honest.hasExpectation, deviating.hasExpectation, compared⟩⟩

/-- Finite outcome games can certify approximate Nash using real expected gains. -/
theorem isεNash_iff_expect_le_of_finite [Finite form.sig.Outcome]
    (utility : form.sig.Outcome → ι → ℝ) :
    IsεNash form utility ε profile ↔
      ∀ who replacement,
        expect (form.play (Profile.update profile who replacement)) (utility · who) ≤
          expect (form.play profile) (utility · who) + ε :=
  isεNash_iff_expect_le_of_integrable utility fun _ _ => payoffIntegrable_of_finite _ _

/-- Payoffs whose expectations differ by a constant under every profile have the same Nash
errors. -/
theorem isεNash_iff_of_expect_sub {net utility : form.sig.Outcome → ι → ℝ} (value : ι → ℝ)
    (netIntegrable : ∀ strategies who, UtilityIntegrable net who (form.play strategies))
    (integrable : ∀ strategies who, UtilityIntegrable utility who (form.play strategies))
    (shift : ∀ strategies who, expect (form.play strategies) (net · who) =
      expect (form.play strategies) (utility · who) - value who) :
    IsεNash form net ε profile ↔ IsεNash form utility ε profile := by
  rw [isεNash_iff_expect_le_of_integrable net fun who _ => netIntegrable _ who,
    isεNash_iff_expect_le_of_integrable utility fun who _ => integrable _ who]
  refine forall_congr' fun who => forall_congr' fun replacement => ?_
  rw [shift, shift]
  constructor <;> intro bound <;> linarith

/-- A whole source replacement can bound the gain of each target
replacement. The games may have different strategies, outcomes, utilities
and prescribed values. A uniform comparison error adds to the Nash error. -/
theorem GameForm.isεNash_of_expected_gain_coverage
    {target : GameForm.{uι, us', uo'} ι}
    {targetUtility : target.sig.Outcome → ι → ℝ} {candidate : Profile target.sig} {error : ℝ}
    (integrable : ∀ who replacement,
      UtilityIntegrable upper who (form.play (Profile.update profile who replacement)))
    (targetIntegrable : ∀ who replacement, UtilityIntegrable targetUtility who
      (target.play (Profile.update candidate who replacement)))
    (equilibrium : IsεNash form upper ε profile)
    (cover : ∀ who (replacement : target.sig.Strategy who),
      ∃ alternative : form.sig.Strategy who,
        expect (target.play (Profile.update candidate who replacement)) (targetUtility · who) -
            expect (target.play candidate) (targetUtility · who) ≤
          expect (form.play (Profile.update profile who alternative)) (upper · who) -
            expect (form.play profile) (upper · who) + error) :
    IsεNash target targetUtility (ε + error) candidate := by
  rw [isεNash_iff_expect_le_of_integrable _ integrable] at equilibrium
  rw [isεNash_iff_expect_le_of_integrable _ targetIntegrable]
  intro who replacement
  obtain ⟨alternative, gain⟩ := cover who replacement
  have reference := equilibrium who alternative
  linarith only [gain, reference]

/-- An equilibrium among compiled strategies comes from one of the original game. Replacing
one strategy before or after compilation has to give the same profile, and every compiled
profile keeps each player's value up to an error, which counts twice. -/
theorem GameForm.isεNash_of_compiled
    {target : GameForm.{uι, us', uo'} ι} {targetUtility : target.sig.Outcome → ι → ℝ}
    (compile : Profile form.sig → Profile target.sig) {error : ℝ}
    (update : ∀ who alternative,
      Profile.update (compile profile) who (compile (Profile.update profile who alternative) who) =
        compile (Profile.update profile who alternative))
    (integrable : ∀ who alternative,
      UtilityIntegrable upper who (form.play (Profile.update profile who alternative)))
    (targetIntegrable : ∀ strategies who,
      UtilityIntegrable targetUtility who (target.play (compile strategies)))
    (value : ∀ strategies who, |expect (target.play (compile strategies)) (targetUtility · who) -
      expect (form.play strategies) (upper · who)| ≤ error)
    (equilibrium : IsεNash target targetUtility ε (compile profile)) :
    IsεNash form upper (ε + 2 * error) profile := by
  rw [isεNash_iff_expect_le_of_integrable _ integrable]
  intro who alternative
  obtain ⟨_, _, compared⟩ := (isεNash_iff _ _).mp equilibrium who
    (compile (Profile.update profile who alternative) who)
  rw [update, extendedExpectedUtility_eq (targetIntegrable _ who),
    extendedExpectedUtility_eq (targetIntegrable _ who), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at compared
  change expect _ (targetUtility · who) ≤ expect _ (targetUtility · who) + ε at compared
  have honest := abs_le.mp (value profile who)
  have deviating := abs_le.mp (value (Profile.update profile who alternative) who)
  linarith only [compared, honest.2, deviating.1]

/-- Lowering deviation payoffs while fixing honest payoffs preserves the same
approximate Nash equilibrium. All comparisons are local to the relevant supports. -/
theorem IsεNash.of_utility_le_on_support
    (equilibrium : IsεNash form upper ε profile)
    (honest : ∀ who outcome, outcome ∈ (form.play profile).support →
      lower outcome who = upper outcome who)
    (deviating : ∀ who replacement outcome,
      outcome ∈ (form.play (Profile.update profile who replacement)).support →
        lower outcome who ≤ upper outcome who)
    (expectation : ∀ who replacement, UtilityHasExpectation lower who
      (form.play (Profile.update profile who replacement))) :
    IsεNash form lower ε profile := by
  rw [isεNash_iff] at equilibrium ⊢
  intro who replacement
  obtain ⟨base, _alternative, bound⟩ := equilibrium who replacement
  have same : extendedExpectedUtility lower who (form.play profile) =
      extendedExpectedUtility upper who (form.play profile) :=
    extendedExpect_congr_on_support (honest who)
  refine ⟨(hasExpectation_congr_on_support (honest who)).mpr base,
    expectation who replacement, ?_⟩
  calc
    extendedExpectedUtility lower who (form.play (Profile.update profile who replacement)) ≤
        extendedExpectedUtility upper who (form.play (Profile.update profile who replacement)) :=
      extendedExpect_mono (deviating who replacement)
    _ ≤ extendedExpectedUtility upper who (form.play profile) + ε := bound
    _ = extendedExpectedUtility lower who (form.play profile) + ε := by rw [same]

end GameTheory
