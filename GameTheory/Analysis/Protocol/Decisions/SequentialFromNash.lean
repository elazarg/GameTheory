module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.SequentialOneShot
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheory.Analysis.Protocol.RestrictionIncentives
public import GameTheory.Analysis.Protocol.LocalDeviationBounds
public import GameTheory.Analysis.Protocol.ContinuationHorizon
public import GameTheory.Core.UtilityComparison
public import GameTheory.Protocol.Strategic

@[expose] public section

/-! # Sequential equilibrium from Nash and unreached decisions

With decision recall, consistency gives Bayes beliefs at positive-mass sites.
A deviation there can be spliced into a root deviation. Only zero-mass sites
require extra local incentive checks once the same profile is known to be Nash.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory Math.Probability
open scoped ENNReal

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)
  [∀ who, DecidableEq (M.InfoState who)]

/-- Pure optimality at one site gives optimality against every local law. -/
theorem BehavioralAssessment.continuation_value_le_of_pureChoices [Finite E.History]
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    (certificate : E.WellFoundedHistories) {who : Player}
    (site : M.InformationSite who) (payoff : E.History → ℝ)
    (pureOptimal : ∀ choice : M.Choice who site.1,
      (assessment.continuationContext certificate site payoff).value
          ((assessment.strategy who).withLaw site.1 (PMF.pure choice)) ≤
        (assessment.continuationContext certificate site payoff).value (assessment.strategy who))
    (law : PMF (M.Choice who site.1)) :
    (assessment.continuationContext certificate site payoff).value
        ((assessment.strategy who).withLaw site.1 law) ≤
      (assessment.continuationContext certificate site payoff).value (assessment.strategy who) := by
  exact sub_nonpos.mp (assessment.withLaw_gain_le_of_choice_gain_le
    decisionRecall.actsOnceWhereItMatters certificate site payoff 0
    (fun choice => sub_nonpos.mpr (pureOptimal choice)) law)

/-- Consistency and optimality of pure one-shot choices give sequential
equilibrium in the same bounded protocol. -/
theorem BehavioralAssessment.isSequentialEquilibriumFor_of_pureChoices [Finite E.History]
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    {fuel : Nat} (bounded : E.BoundedHorizon fuel) (payoff : Player → E.History → ℝ)
    (consistent : assessment.IsSequentiallyConsistent
      decisionRecall.decisionInformationAntichain)
    (pureOptimal : ∀ who (site : M.InformationSite who) (choice : M.Choice who site.1),
      (assessment.truncatedContinuationContext site (payoff who) fuel).value
          ((assessment.strategy who).withLaw site.1 (PMF.pure choice)) ≤
        (assessment.truncatedContinuationContext site (payoff who) fuel).value
          (assessment.strategy who)) :
    assessment.IsSequentialEquilibriumFor decisionRecall.decisionInformationAntichain
      (fun who site => assessment.truncatedContinuationContext site (payoff who) fuel) := by
  let certificate := bounded.wellFoundedHistories
  apply (assessment.isSequentialEquilibrium_iff_truncated_of_bounded M _ certificate bounded
    payoff).mp
  apply (assessment.isSequentialEquilibrium_iff_locallyOptimal M decisionRecall certificate
    payoff).mpr
  refine ⟨consistent, fun who site law => ?_⟩
  apply assessment.continuation_value_le_of_pureChoices M decisionRecall certificate site
    (payoff who) _ law
  rw [assessment.continuationContext_eq_truncated_of_bounded certificate bounded]
  exact pureOptimal who site

/-- In a bounded protocol with decision recall, SE is root Nash for the same
strategy, consistency, and one-shot optimality at every site of zero mass. -/
theorem BehavioralAssessment.isSequentialEquilibriumFor_iff_nash_and_unreached [Finite E.History]
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    {fuel : Nat} (bounded : E.BoundedHorizon fuel) (payoff : E.History → Player → ℝ) :
    assessment.IsSequentialEquilibriumFor decisionRecall.decisionInformationAntichain
      (fun who site => assessment.truncatedContinuationContext site (payoff · who) fuel) ↔
      assessment.IsSequentiallyConsistent decisionRecall.decisionInformationAntichain ∧
        IsNash (M.toBehavioralGameForm fuel) (euPreference payoff) assessment.strategy ∧
        ∀ who (site : M.InformationSite who), M.informationMass assessment.strategy who site = 0 →
          ∀ choice : M.Choice who site.1,
            (assessment.truncatedContinuationContext site (payoff · who) fuel).value
                ((assessment.strategy who).withLaw site.1 (PMF.pure choice)) ≤
              (assessment.truncatedContinuationContext site (payoff · who) fuel).value
                (assessment.strategy who) := by
  let certificate := bounded.wellFoundedHistories
  let _ : Fintype E.History := Fintype.ofFinite _
  have rootIff :
      IsNash (M.toBehavioralGameForm fuel) (euPreference payoff) assessment.strategy ↔
        ∀ who policy,
          (M.behavioralRootComparison certificate id assessment.strategy who policy).Holds
            (payoff · who) := by
    rw [isNash_iff]
    apply forall_congr'
    intro who
    apply forall_congr'
    intro policy
    rw [IncentiveComparison.euPreference_iff_holds]
    simp only [behavioralRootComparison, PMF.map_id,
      M.runBehavioralTerminalFrom_initHistory certificate _ bounded]
  have localContext (who : Player) (site : M.InformationSite who) :
      assessment.continuationContext certificate site (payoff · who) =
        assessment.truncatedContinuationContext site (payoff · who) fuel :=
    assessment.continuationContext_eq_truncated_of_bounded certificate bounded site _
  rw [← assessment.isSequentialEquilibrium_iff_truncated_of_bounded M
    decisionRecall.decisionInformationAntichain certificate bounded
    (fun who history => payoff history who), rootIff]
  constructor
  · intro equilibrium
    have consistent :
        assessment.IsSequentiallyConsistent decisionRecall.decisionInformationAntichain :=
      equilibrium.2
    refine ⟨consistent, ?_, ?_⟩
    · apply M.holds_root_of_assessment certificate id assessment decisionRecall
        (BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent _ consistent) payoff
      exact (M.isSequentiallyRational_iff_holds certificate id assessment payoff).mp equilibrium.1
    · have localOptimal := (assessment.isSequentialEquilibrium_iff_locallyOptimal M decisionRecall
        certificate (fun who history => payoff history who)).mp equilibrium
      intro who site _ choice
      rw [← localContext]
      exact localOptimal.2 who site (PMF.pure choice)
  · intro conditions
    have consistent :
        assessment.IsSequentiallyConsistent decisionRecall.decisionInformationAntichain :=
      conditions.1
    obtain ⟨root, unreached⟩ := conditions.2
    apply (assessment.isSequentialEquilibrium_iff_locallyOptimal M decisionRecall certificate
      (fun who history => payoff history who)).mpr
    refine ⟨consistent, ?_⟩
    intro who site law
    by_cases zero : M.informationMass assessment.strategy who site = 0
    · apply assessment.continuation_value_le_of_pureChoices M decisionRecall certificate site
        (payoff · who) _ law
      rw [localContext]
      exact unreached who site zero
    have positive := pos_iff_ne_zero.2 zero
    have bayes := BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent
      decisionRecall.decisionInformationAntichain consistent
    have localized := M.assessmentComparison_isLocalizedIn certificate id assessment site
      (decisionRecall.decisionInformationAntichain who site)
      (M.isClosedBelow_of_decisionRecall decisionRecall site) positive (bayes who site positive)
      ((assessment.strategy who).withLaw site.1 law)
    have finite : M.informationMass assessment.strategy who site ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (M.informationMass_le_one assessment.strategy who site
        (decisionRecall.decisionInformationAntichain who site)) ENNReal.one_lt_top)
    have comparison := (localized.holds_iff (ENNReal.toReal_pos zero finite) _).mp (root who _)
    rw [IncentiveComparison.holds_iff, assessmentComparison_alternative,
      assessmentComparison_prescribed, PMF.map_id, PMF.map_id] at comparison
    simpa only [BehavioralAssessment.continuationContext,
      BehavioralAssessment.continuationContextWith_value, assessmentLaw, assessmentLawWith]
      using comparison

end GameTheory.Protocol.InformationModel
