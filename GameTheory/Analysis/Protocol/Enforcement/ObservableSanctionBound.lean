module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.ObservableSanctionBound
public import GameTheory.Protocol.BehavioralAssessment

@[expose] public section

/-! # Observable sanctions at the information sites of a fixed assessment -/

noncomputable section

namespace GameTheory.Protocol.InformationModel.BehavioralAssessment

open GameTheory.Math.Probability

variable {Player Index Observation : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  {M : InformationModel E} [Finite E.History]

/-- Across any lottery of a player's information sites and whole continuation deviations,
sequential rationality bounds the gross gain by the width of the observable charge
times the statistical distance between the two aggregate observation laws. The
comparison uses the assessment's actual beliefs, including at unreached sites. -/
theorem mixture_gain_le_observation_distance
    (assessment : M.BehavioralAssessment) (run : M.ContinuationRunner)
    (gross : Player → E.History → ℝ) (observe : E.History → Observation)
    (charge : Player → Observation → ℝ)
    (rational : assessment.IsSequentiallyRationalWith run
      (fun i h => gross i h - charge i (observe h)))
    (who : Player) (lottery : PMF Index) (site : Index → M.InformationSite who)
    (alternative : Index → M.BehavioralPolicy who) (low width : ℝ) :
    let law := fun i => (assessment.continuationContextWith run (site i) (gross who)).outcome
    let prescribed := lottery.bind fun i => law i (assessment.strategy who)
    let deviating := lottery.bind fun i => law i (alternative i)
    (∀ o, o ∈ (deviating.map observe).support ∨ o ∈ (prescribed.map observe).support →
      low ≤ charge who o ∧ charge who o ≤ low + width) →
    expect deviating (gross who) - expect prescribed (gross who) ≤
      statisticalDistance (deviating.map observe) (prescribed.map observe) * width := by
  intro law prescribed deviating bounded
  have averaged := Enforcement.mixture_gain_le_observed_charge lottery
    (fun i => law i (assessment.strategy who)) (fun i => law i (alternative i)) (gross who)
    observe (charge who) (fun _ _ => ⟨payoffIntegrable_of_finite _ _, payoffIntegrable_of_finite
      _ _⟩) (fun i _ => ?_)
  · exact averaged.trans ((le_abs_self _).trans (abs_expect_sub_le_statisticalDistance_mul_range
      (deviating.map observe) (prescribed.map observe) (charge who) low width bounded))
  · apply (IncentiveComparison.holds_iff_of_integrable _ _ (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)).mpr
    exact (Context.isLocallyOptimal_iff_of_integrable (payoffIntegrable_of_finite _ _)
      (fun _ _ => payoffIntegrable_of_finite _ _)).mp (rational who (site i)) (alternative i)
        (Set.mem_univ _)

end GameTheory.Protocol.InformationModel.BehavioralAssessment
