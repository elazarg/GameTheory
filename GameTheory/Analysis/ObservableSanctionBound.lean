module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.ObservableEnforcement
public import GameTheory.Math.Probability.StatisticalDistance

@[expose] public section

/-! # Incentive limits of a common observable sanction -/

noncomputable section

namespace GameTheory.Enforcement

open Math.Probability

variable {Outcome Observation Index : Type*}

/-- For one pair of laws, the most effective alarm charges on observations more
likely under the deviation. Prescribed play can also be charged. -/
theorem exists_alarm_iff_gain_le_statisticalDistance (prescribed deviating : PMF Outcome)
    (base : Outcome → ℝ) (observe : Outcome → Observation) (deposit : ℝ)
    (nonnegative : 0 ≤ deposit) (pi : PayoffIntegrable prescribed base)
    (di : PayoffIntegrable deviating base) :
    (∃ alarm : Observation → PMF Bool, (IncentiveComparison.mk prescribed deviating).Holds
      (monitoredPayoff base observe alarm deposit)) ↔
      expect deviating base - expect prescribed base ≤
        statisticalDistance (deviating.map observe) (prescribed.map observe) * deposit := by
  have test := holds_monitoredPayoff_iff ⟨prescribed, deviating⟩ base observe
  let d := deviating.map observe
  let p := prescribed.map observe
  constructor
  · rintro ⟨alarm, holds⟩
    have bound := (test _ deposit pi di).mp holds
    have gap := (le_abs_self _).trans ((abs_mass_sub_le_statisticalDistance
      (d.bind alarm) (p.bind alarm) true).trans (statisticalDistance_bind_left_le d p alarm))
    have scaled := mul_le_mul_of_nonneg_right gap nonnegative
    dsimp only [d, p] at scaled
    linarith
  · intro bound
    let evidence := {x | (p x).toReal < (d x).toReal}
    refine ⟨outsideAlarm evidenceᶜ, (test _ deposit pi di).mpr ?_⟩
    change expect deviating base - ((d.bind _) true).toReal * deposit ≤
      expect prescribed base - ((p.bind _) true).toReal * deposit
    rw [outsideAlarm_probability, outsideAlarm_probability, compl_compl]
    change expect deviating base - expect prescribed base ≤ statisticalDistance d p * deposit
      at bound
    rw [statisticalDistance_eq_positive_event] at bound
    dsimp only [evidence]
    linarith

/-- If a common observable charge deters every supported comparison, the gross gain
of their lottery is covered by its aggregate increase in expected charges. The
lottery is a proof witness and need not itself be an available strategy. -/
theorem mixture_gain_le_observed_charge (lottery : PMF Index)
    (prescribed deviating : Index → PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (charge : Observation → ℝ)
    (integrable : ∀ law ∈ [lottery.bind prescribed, lottery.bind deviating],
      PayoffIntegrable law base ∧ PayoffIntegrable law (charge ∘ observe))
    (deters : ∀ i ∈ lottery.support, (IncentiveComparison.mk (prescribed i) (deviating i)).Holds
      (fun x => base x - charge (observe x))) :
    expect (lottery.bind deviating) base - expect (lottery.bind prescribed) base ≤
      expect ((lottery.bind deviating).map observe) charge -
        expect ((lottery.bind prescribed).map observe) charge := by
  obtain ⟨pb, pc⟩ := integrable (lottery.bind prescribed) (by simp)
  obtain ⟨db, dc⟩ := integrable (lottery.bind deviating) (by simp)
  let net := fun x => base x - charge (observe x)
  have netP : PayoffIntegrable (lottery.bind prescribed) net := payoffIntegrable_sub pb pc
  have netD : PayoffIntegrable (lottery.bind deviating) net := payoffIntegrable_sub db dc
  have branch (i : Index) (used : i ∈ lottery.support) :
      expect (deviating i) net ≤ expect (prescribed i) net :=
    (IncentiveComparison.holds_iff_of_integrable ⟨prescribed i, deviating i⟩ net
      (payoffIntegrable_bind_conditional_on_support lottery prescribed net netP i used)
      (payoffIntegrable_bind_conditional_on_support lottery deviating net netD i used)).mp
      (deters i used)
  have averaged := expect_bind_mono_on_support lottery deviating prescribed net netD netP branch
  change expect _ (fun x => base x - (charge ∘ observe) x) ≤
    expect _ (fun x => base x - (charge ∘ observe) x) at averaged
  rw [expect_sub db dc, expect_sub pb pc] at averaged
  rw [expect_map, expect_map]
  linarith only [averaged]

end GameTheory.Enforcement
