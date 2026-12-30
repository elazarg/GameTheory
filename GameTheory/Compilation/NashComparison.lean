module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Compilation.Nash
public import GameTheory.Compilation.Approximation
public import GameTheory.Core.UtilityComparison

@[expose] public section

/-! # Nash implementation via unilateral gain and observation bounds -/

noncomputable section

namespace GameTheory

open Math.Probability

/-- To rule out every exact Nash implementation, it suffices to exhibit a
profitable deviation for every profile that realizes the desired law. -/
theorem GameForm.no_nash_implementation_of_deviation {Player : Type*} [DecidableEq Player]
    (target : GameForm Player) [Finite target.sig.Outcome] {Outcome : Type*}
    (result : target.sig.Outcome → Outcome) (intended : PMF Outcome)
    (utility : Outcome → Player → ℝ) (error : ℝ)
    (profitable : ∀ profile, (target.play profile).map result = intended →
      ∃ (who : Player) (replacement : target.sig.Strategy who),
        expect intended (utility · who) + error <
          expect ((target.play (Profile.update profile who replacement)).map result)
            (utility · who)) :
    ¬ (target.nashProblem (utility ∘ result) error (PMF.pure ∘ result)).Implements
      intended (fun _ => True) := by
  rintro ⟨profile, _, exactLaw, nash⟩
  change (target.play profile).map result = intended at exactLaw
  obtain ⟨who, replacement, gain⟩ := profitable profile exactLaw
  change IsεNash target (fun final => utility (result final)) error profile at nash
  have bounded := (isεNash_iff_expect_le_of_finite _).mp nash who replacement
  rw [← exactLaw, expect_map, expect_map] at gain
  exact (not_lt_of_ge bounded) gain

namespace GameForm

variable {Player : Type*} [DecidableEq Player] {Outcome : Type*}

/-- Excess gross payoff over an intended law is bounded by Nash error, the
cost of changing the prescribed result law, and the increase in expected fees.
Only the prescribed and deviating plays need integrable payoffs and fees. -/
theorem deviation_result_gain_le (target : GameForm Player)
    (read : target.sig.Outcome → Outcome) (gross : Outcome → Player → ℝ)
    (fee : target.sig.Outcome → Player → ℝ) (intended : PMF Outcome)
    (profile : Profile target.sig) (who : Player) (response : target.sig.Strategy who)
    {error distance : ℝ} (low spread : ℝ)
    (nash : IsεNash target (fun final i => gross (read final) i - fee final i) error profile)
    (close : PMF.WithinTV distance ((target.play profile).map read) intended)
    (bounded : ∀ x, x ∈ ((target.play profile).map read).support ∨ x ∈ intended.support →
      low ≤ gross x who ∧ gross x who ≤ low + spread)
    (integrable : ∀ law ∈ [target.play profile, target.play (Profile.update profile who response)],
      PayoffIntegrable law (fun final => gross (read final) who) ∧
      PayoffIntegrable law (fee · who)) :
    let alternative := target.play (Profile.update profile who response)
    expect (alternative.map read) (gross · who) - expect intended (gross · who) ≤
      error + distance * spread +
        (expect alternative (fee · who) - expect (target.play profile) (fee · who)) := by
  intro alternative
  obtain ⟨hg, hf⟩ := integrable (target.play profile) (by simp)
  obtain ⟨dg, df⟩ := integrable alternative (by simp [alternative])
  have compared := ((isεNash_iff _ _).mp nash who response).2.2
  let net := fun final i => gross (read final) i - fee final i
  rw [extendedExpectedUtility_eq (utility := net) (agent := who) (payoffIntegrable_sub dg df),
    extendedExpectedUtility_eq (utility := net) (agent := who) (payoffIntegrable_sub hg hf),
    ← EReal.coe_add,
    EReal.coe_le_coe_iff] at compared
  change expect alternative _ ≤ expect (target.play profile) _ + error at compared
  rw [expect_sub dg df, expect_sub hg hf] at compared
  have fidelity := close.expect_sub_le (gross · who) low spread bounded
  rw [expect_map] at fidelity ⊢
  simp only [Function.comp_def] at fidelity ⊢
  linarith

/-- Equality of results and coverage of each unilateral gain transfer Nash
play, allowing the two games to use different strategy spaces. -/
theorem preserves_of_gain_coverage (source target : GameForm Player)
    [Finite source.sig.Outcome] [Finite target.sig.Outcome]
    (read : source.sig.Outcome → Outcome) (report : target.sig.Outcome → Outcome)
    (utility : Outcome → Player → ℝ) (error loss : ℝ)
    (faithful : Profile source.sig → Profile target.sig → Prop)
    (compile : ∀ a, IsεNash source (utility ∘ read) error a →
      ∃ b, faithful a b ∧ (target.play b).map report = (source.play a).map read ∧
        ∀ i (replacement : target.sig.Strategy i), ∃ alternative : source.sig.Strategy i,
          expect ((target.play (Profile.update b i replacement)).map report) (utility · i) -
            expect ((target.play b).map report) (utility · i) ≤
          expect ((source.play (Profile.update a i alternative)).map read) (utility · i) -
            expect ((source.play a).map read) (utility · i) + loss) :
    (source.nashProblem (utility ∘ read) error (PMF.pure ∘ read)).Preserves
      (target.nashProblem (utility ∘ report) (error + loss) (PMF.pure ∘ report)) faithful := by
  intro a eq
  obtain ⟨b, valid, law, gains⟩ := compile a eq
  refine ⟨b, valid, law, source.isεNash_of_expected_gain_coverage
    (target := target) (candidate := b) (targetUtility := utility ∘ report)
    (upper := utility ∘ read) (profile := a) (ε := error) (error := loss)
    (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _) eq ?_⟩
  simpa only [expect_map, Function.comp_def] using gains

end GameForm

universe uι us uo us' uo'

variable {ι : Type uι} [DecidableEq ι] {form : GameForm.{uι, us, uo} ι}
  {ε : ℝ} {profile : Profile form.sig}

/-- A common payoff result allows approximate Nash transport between
different games. Honest execution and every unilateral deviation need
their own law bounds. The deviation can have a different representation in
the reference game. -/
theorem GameForm.isεNash_of_result_withinTV
    {target : GameForm.{uι, us', uo'} ι}
    {Result : Type*}
    (referenceResult : form.sig.Outcome → Result) (targetResult : target.sig.Outcome → Result)
    (payoff : Result → ι → ℝ) (low : ι → ℝ) (width honestError deviationError : ℝ)
    (bounded : ∀ who outcome, low who ≤ payoff outcome who ∧
      payoff outcome who ≤ low who + width)
    {candidate : Profile target.sig}
    (equilibrium : IsεNash form (fun result => payoff (referenceResult result)) ε profile)
    (honest : PMF.WithinTV honestError ((target.play candidate).map targetResult)
      ((form.play profile).map referenceResult))
    (deviations : ∀ who (replacement : target.sig.Strategy who),
      ∃ alternative : form.sig.Strategy who,
        PMF.WithinTV deviationError
          ((target.play (Profile.update candidate who replacement)).map targetResult)
          ((form.play (Profile.update profile who alternative)).map referenceResult)) :
    IsεNash target (fun result => payoff (targetResult result))
      (ε + (honestError + deviationError) * width) candidate := by
  have magnitude (who : ι) (outcome : Result) :
      |payoff outcome who| ≤ |low who| + |width| := by
    obtain ⟨lower, upper⟩ := bounded who outcome
    exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg width],
      by linarith [le_abs_self (low who), le_abs_self width]⟩
  have referenceIntegrable (players : Profile form.sig) (who : ι) :
      UtilityIntegrable (fun result => payoff (referenceResult result)) who (form.play players) :=
    payoffIntegrable_of_bounded _ _ (fun result => magnitude who (referenceResult result))
  have targetIntegrable (players : Profile target.sig) (who : ι) :
      UtilityIntegrable (fun result => payoff (targetResult result)) who (target.play players) :=
    payoffIntegrable_of_bounded _ _ (fun result => magnitude who (targetResult result))
  rw [isεNash_iff_expect_le_of_integrable _ fun who _ => referenceIntegrable _ who] at equilibrium
  rw [isεNash_iff_expect_le_of_integrable _ fun who _ => targetIntegrable _ who]
  intro who replacement
  obtain ⟨alternative, compared⟩ := deviations who replacement
  have base := honest.symm.expect_sub_le (payoff · who) (low who) width
    (fun outcome _ => bounded who outcome)
  have deviation := compared.expect_sub_le (payoff · who) (low who) width
    (fun outcome _ => bounded who outcome)
  simp only [expect_map, Function.comp_def] at base deviation
  linarith only [base, deviation, equilibrium who alternative]

end GameTheory
