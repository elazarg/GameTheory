module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT; see NOTICE. -/

public import GameTheory.Analysis.Enforcement
public import GameTheory.Math.Probability.MonitoredPenalty

@[expose] public section

/-! # Sound observable deterrence

For fixed compared laws, an automatically collected penalty with no alarms on
admitted observations deters exactly when the mass outside the admitted set
times the penalty covers the gain. A profitable comparison admits some finite
nonnegative sound deterrent exactly when that mass is positive. The admitted
set can contain every permitted strategy's observation support. The deterministic
alarm outside that set achieves the bound simultaneously for an arbitrary
family of comparisons.
-/

noncomputable section
namespace GameTheory.Enforcement
open Math.Probability
variable {Outcome Observation : Type*}

/-- At a specified alarm, both laws pay their own expected penalty. -/
theorem holds_monitoredPayoff_iff (comparison : IncentiveComparison Outcome)
    (base : Outcome → ℝ) (observe : Outcome → Observation)
    (alarm : Observation → PMF Bool) (penalty : ℝ)
    (prescribedIntegrable : PayoffIntegrable comparison.prescribed base)
    (alternativeIntegrable : PayoffIntegrable comparison.alternative base) :
    comparison.Holds (monitoredPayoff base observe alarm penalty) ↔
      expect comparison.alternative base -
          (((comparison.alternative.map observe).bind alarm) true).toReal * penalty ≤
        expect comparison.prescribed base -
          (((comparison.prescribed.map observe).bind alarm) true).toReal * penalty := by
  rw [IncentiveComparison.holds_iff_of_integrable _ _
    (payoffIntegrable_monitoredPayoff prescribedIntegrable _ _ _)
    (payoffIntegrable_monitoredPayoff alternativeIntegrable _ _ _),
    expect_monitoredPayoff _ _ _ _ _ alternativeIntegrable,
    expect_monitoredPayoff _ _ _ _ _ prescribedIntegrable]

/-- A single sound alarm with a fixed penalty deters an arbitrary family of
comparisons exactly when each gain is covered by its detectable mass times
the penalty. No finiteness assumption on the family is needed. -/
theorem uniform_sound_alarm_iff {Index : Type*}
    (comparison : Index → IncentiveComparison Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (permitted : ∀ i, ((comparison i).prescribed.map observe).support ⊆ admitted)
    (prescribedIntegrable : ∀ i, PayoffIntegrable (comparison i).prescribed base)
    (alternativeIntegrable : ∀ i, PayoffIntegrable (comparison i).alternative base)
    (penalty : ℝ) (nonnegative : 0 ≤ penalty) :
    (∃ alarm : Observation → PMF Bool,
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      ∀ i, (comparison i).Holds (monitoredPayoff base observe alarm penalty)) ↔
      ∀ i, expect (comparison i).alternative base - expect (comparison i).prescribed base ≤
        (((comparison i).alternative.map observe).toOuterMeasure admittedᶜ).toReal * penalty := by
  have test (i : Index) (alarm : Observation → PMF Bool)
      (sound : ∀ x ∈ admitted, ((alarm x) true).toReal = 0) :
      (comparison i).Holds (monitoredPayoff base observe alarm penalty) ↔
        expect (comparison i).alternative base - expect (comparison i).prescribed base ≤
          ((((comparison i).alternative.map observe).bind alarm) true).toReal * penalty := by
    have silent : ((((comparison i).prescribed.map observe).bind alarm) true).toReal = 0 :=
      (alarm_zero_iff _ alarm).mpr (fun x used => sound x (permitted i used))
    rw [holds_monitoredPayoff_iff _ _ _ _ _ (prescribedIntegrable i) (alternativeIntegrable i),
      silent, zero_mul, sub_zero, sub_le_comm]
  constructor
  · rintro ⟨alarm, sound, deters⟩ i
    exact ((test i alarm sound).mp (deters i)).trans (mul_le_mul_of_nonneg_right
      (detection_le_outside_admitted admitted _ alarm sound) nonnegative)
  · intro covered
    refine ⟨outsideAlarm admitted, outsideAlarm_sound admitted, fun i => ?_⟩
    rw [test i _ (outsideAlarm_sound admitted), outsideAlarm_probability]
    exact covered i

/-- The optimal sound alarm deters a comparison at a specified nonnegative
penalty exactly when the detectable mass times that penalty covers the gain. -/
theorem exists_sound_alarm_for_penalty_iff (comparison : IncentiveComparison Outcome)
    (base : Outcome → ℝ) (observe : Outcome → Observation) (admitted : Set Observation)
    (permitted : (comparison.prescribed.map observe).support ⊆ admitted)
    (prescribedIntegrable : PayoffIntegrable comparison.prescribed base)
    (alternativeIntegrable : PayoffIntegrable comparison.alternative base)
    (penalty : ℝ) (nonnegative : 0 ≤ penalty) :
    (∃ alarm : Observation → PMF Bool,
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      comparison.Holds (monitoredPayoff base observe alarm penalty)) ↔
        expect comparison.alternative base - expect comparison.prescribed base ≤
          ((comparison.alternative.map observe).toOuterMeasure admittedᶜ).toReal * penalty := by
  simpa only [forall_const] using
    uniform_sound_alarm_iff (fun _ : Unit => comparison) base observe admitted
      (fun _ => permitted) (fun _ => prescribedIntegrable) (fun _ => alternativeIntegrable)
      penalty nonnegative

/-- For one profitable comparison, a finite nonnegative penalty and a sound
alarm can deter the deviation iff it has positive observable mass outside
the admitted set. This does not give a uniform penalty for a family of deviations. -/
theorem exists_sound_deterrent_iff (comparison : IncentiveComparison Outcome)
    (base : Outcome → ℝ) (observe : Outcome → Observation) (admitted : Set Observation)
    (permitted : (comparison.prescribed.map observe).support ⊆ admitted)
    (prescribedIntegrable : PayoffIntegrable comparison.prescribed base)
    (alternativeIntegrable : PayoffIntegrable comparison.alternative base)
    (profitable : expect comparison.prescribed base < expect comparison.alternative base) :
    (∃ alarm : Observation → PMF Bool, ∃ penalty : ℝ,
      0 ≤ penalty ∧
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      comparison.Holds (monitoredPayoff base observe alarm penalty)) ↔
        0 < ((comparison.alternative.map observe).toOuterMeasure admittedᶜ).toReal := by
  have criterion (penalty : ℝ) (nonnegative : 0 ≤ penalty) :=
    exists_sound_alarm_for_penalty_iff comparison base observe admitted permitted
      prescribedIntegrable alternativeIntegrable penalty nonnegative
  constructor
  · rintro ⟨alarm, penalty, nonnegative, sound, deters⟩
    have covered := (criterion penalty nonnegative).mp ⟨alarm, sound, deters⟩
    by_contra! zero
    rw [le_antisymm zero ENNReal.toReal_nonneg, zero_mul] at covered
    exact (not_le_of_gt (sub_pos.mpr profitable)) covered
  · intro positive
    have nonnegative := div_nonneg (sub_nonneg.mpr profitable.le) positive.le
    obtain ⟨alarm, sound, deters⟩ := (criterion _ nonnegative).mpr (by
      rw [mul_div_cancel₀ _ positive.ne'])
    exact ⟨alarm, _, nonnegative, sound, deters⟩

end GameTheory.Enforcement
