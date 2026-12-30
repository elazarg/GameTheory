module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Sequential
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheory.Analysis.Protocol.InformationLocalization

@[expose] public section

/-! # Cross-protocol sequential incentive transfer

Root deviations and conditional deviations at unreached sites generate the
same incentive constraints as all conditional deviations. A compilation may
therefore use different proofs for root and unreached decisions, and compare
either kind of target deviation with any valid source incentive. Only the
result type and player identities are shared across the protocols.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  (M : InformationModel E) [E.FiniteMovers] {Outcome : Type*}

/-- A root policy replacement or a conditional replacement at a zero-mass
site of the assessment. -/
abbrev RootOrUnreachedDeviation (assessment : M.BehavioralAssessment) (who : Player) :=
  M.BehavioralPolicy who ⊕
    { deviation : M.AssessmentDeviation who //
      M.informationMass assessment.strategy who deviation.1 = 0 }

/-- The result laws for both kinds of deviation. -/
def rootOrUnreachedComparison (certificate : E.WellFoundedHistories)
    (observe : E.History → Outcome) (assessment : M.BehavioralAssessment) (who : Player) :
    M.RootOrUnreachedDeviation assessment who → IncentiveComparison Outcome
  | .inl policy => M.behavioralRootComparison certificate observe assessment.strategy who policy
  | .inr deviation => M.assessmentComparison certificate observe assessment who deviation.1

/-- The root and unreached comparisons are equivalent to all conditional
comparisons under Bayes beliefs at reached sites. Play is well founded and
may have no uniform horizon. -/
theorem assessment_holds_iff_rootOrUnreached [Finite Outcome]
    (certificate : E.WellFoundedHistories) (observe : E.History → Outcome)
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    (bayes : BehavioralAssessment.IsBayesConsistent M assessment
      decisionRecall.decisionInformationAntichain) (utility : Outcome → Player → ℝ) :
    (∀ who deviation, (M.assessmentComparison certificate observe assessment who deviation).Holds
      (utility · who)) ↔
      ∀ who deviation,
        (M.rootOrUnreachedComparison certificate observe assessment who deviation).Holds
          (utility · who) := by
  let _ := Fintype.ofFinite Outcome
  constructor
  · intro holds who deviation
    cases deviation with
    | inl policy =>
        exact M.holds_root_of_assessment certificate observe assessment decisionRecall bayes utility
          holds who policy
    | inr localDeviation => exact holds who localDeviation.1
  · intro holds
    exact M.holds_assessment_of_root certificate observe assessment
      decisionRecall.decisionInformationAntichain
      (fun _ => M.isClosedBelow_of_decisionRecall decisionRecall)
      bayes utility (fun who policy => holds who (.inl policy))
      (fun who deviation zero => holds who (.inr ⟨deviation, zero⟩))

/-- Replacing reached conditional comparisons by root comparisons preserves
the exact playerwise incentive cones. -/
theorem cone_rootOrUnreached_eq_assessment [Fintype Outcome]
    (certificate : E.WellFoundedHistories) (observe : E.History → Outcome)
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    (bayes : BehavioralAssessment.IsBayesConsistent M assessment
      decisionRecall.decisionInformationAntichain) (who : Player) :
    IncentiveComparison.cone (M.rootOrUnreachedComparison certificate observe assessment who) =
      IncentiveComparison.cone (M.assessmentComparison certificate observe assessment who) := by
  let all := M.assessmentComparison certificate observe assessment
  let hybrid := M.rootOrUnreachedComparison certificate observe assessment
  have equivalent := M.assessment_holds_iff_rootOrUnreached certificate observe assessment
    decisionRecall bayes
  apply le_antisymm
  · exact (IncentiveComparison.cone_le_iff _ _).mpr fun deviation =>
      (IncentiveComparison.implies_iff_cone all hybrid).mp
        (fun utility => (equivalent utility).mp) who deviation
  · exact (IncentiveComparison.cone_le_iff _ _).mpr fun deviation =>
      (IncentiveComparison.implies_iff_cone hybrid all).mp
        (fun utility => (equivalent utility).mpr) who deviation

/-- For a fixed consistent assessment, establishing this comparison family
is sufficient to certify SE. The inequalities can come from an external
proof, such as a Nash argument in a different strategy representation. -/
theorem sequentialEquilibrium_iff_holds_rootOrUnreached [Finite Outcome]
    [∀ who (site : M.InformationSite who), Finite (M.InformationHistory who site.1)]
    (certificate : E.WellFoundedHistories) (observe : E.History → Outcome)
    (assessment : M.BehavioralAssessment) (decisionRecall : M.DecisionRecall)
    (consistent : assessment.IsSequentiallyConsistent
      decisionRecall.decisionInformationAntichain) (utility : Outcome → Player → ℝ) :
    assessment.IsSequentialEquilibrium decisionRecall.decisionInformationAntichain certificate
      (fun who history => utility (observe history) who) ↔
      ∀ who deviation,
        (M.rootOrUnreachedComparison certificate observe assessment who deviation).Holds
          (utility · who) := by
  have rational := (M.isSequentiallyRational_iff_holds certificate observe assessment utility).trans
    (M.assessment_holds_iff_rootOrUnreached certificate observe assessment decisionRecall
      (BehavioralAssessment.IsSequentiallyConsistent.isBayesConsistent
        decisionRecall.decisionInformationAntichain consistent) utility)
  exact ⟨fun equilibrium => rational.mp equilibrium.1,
    fun holds => ⟨rational.mpr holds, consistent⟩⟩

variable {T : ExecutionProtocol Player} (N : InformationModel T) [T.FiniteMovers]

/-- Exact preservation of a fixed, consistent source assessment for every
utility on the common result. The target needs a consistent assessment and
each of its hybrid comparisons must lie in the source hybrid cone. -/
theorem sequentialEquilibrium_preservation_iff_rootOrUnreached [Finite Outcome]
    [∀ who (site : M.InformationSite who), Finite (M.InformationHistory who site.1)]
    [∀ who (site : N.InformationSite who), Finite (N.InformationHistory who site.1)]
    (sourceEnds : E.WellFoundedHistories) (targetEnds : T.WellFoundedHistories)
    (sourceObserve : E.History → Outcome) (targetObserve : T.History → Outcome)
    (source : M.BehavioralAssessment) (target : N.BehavioralAssessment)
    (sourceRecall : M.DecisionRecall) (targetRecall : N.DecisionRecall)
    (sourceConsistent : source.IsSequentiallyConsistent sourceRecall.decisionInformationAntichain) :
    (∀ utility : Outcome → Player → ℝ,
      source.IsSequentialEquilibrium sourceRecall.decisionInformationAntichain sourceEnds
        (fun who history => utility (sourceObserve history) who) →
      target.IsSequentialEquilibrium targetRecall.decisionInformationAntichain targetEnds
        (fun who history => utility (targetObserve history) who)) ↔
      target.IsSequentiallyConsistent targetRecall.decisionInformationAntichain ∧
        IncentiveComparison.Implies
          (M.rootOrUnreachedComparison sourceEnds sourceObserve source)
          (N.rootOrUnreachedComparison targetEnds targetObserve target) := by
  let _ := Fintype.ofFinite Outcome
  have sourceIff := M.sequentialEquilibrium_iff_holds_rootOrUnreached sourceEnds
    sourceObserve source sourceRecall sourceConsistent
  have targetIff := N.sequentialEquilibrium_iff_holds_rootOrUnreached targetEnds
    targetObserve target targetRecall
  constructor
  · intro preserves
    have consistent := (preserves (fun _ _ => 0) ((sourceIff _).mpr
      (fun who deviation => (M.rootOrUnreachedComparison sourceEnds sourceObserve source
        who deviation).holds_zero))).2
    exact ⟨consistent, fun utility holds =>
      (targetIff consistent utility).mp
        (preserves utility ((sourceIff utility).mpr holds))⟩
  · rintro ⟨consistent, implication⟩ utility sourceSE
    exact (targetIff consistent utility).mpr (implication utility ((sourceIff utility).mp sourceSE))

variable {O : Type*}

/-- The protocols need only share players and observations. The compiler
supplies a related assessment, its law, consistency and incentive transfer. -/
theorem preserves_of_rootOrUnreached (source : InformationModel E) (target : InformationModel T)
    [Finite O]
    [∀ i (s : source.InformationSite i), Finite (source.InformationHistory i s.1)]
    [∀ i (s : target.InformationSite i), Finite (target.InformationHistory i s.1)]
    (ends : E.WellFoundedHistories) (stops : T.WellFoundedHistories)
    (read : E.History → O) (report : T.History → O)
    (memory : source.DecisionRecall) (targetRecall : target.DecisionRecall)
    (utility : O → Player → ℝ)
    (faithful : source.BehavioralAssessment → target.BehavioralAssessment → Prop)
    (compile : ∀ a : source.BehavioralAssessment, a.IsSequentialEquilibrium
        memory.decisionInformationAntichain ends (fun i h => utility (read h) i) →
      ∃ b, faithful a b ∧
        (target.runBehavioralTerminalFrom stops b.strategy T.initHistory).map report =
          (source.runBehavioralTerminalFrom ends a.strategy E.initHistory).map read ∧
        b.IsSequentiallyConsistent targetRecall.decisionInformationAntichain ∧
        IncentiveComparison.Implies (source.rootOrUnreachedComparison ends read a)
          (target.rootOrUnreachedComparison stops report b)) :
    (source.sequentialProblem ends memory.decisionInformationAntichain
      (fun i h => utility (read h) i) (PMF.pure ∘ read)).Preserves
      (target.sequentialProblem stops targetRecall.decisionInformationAntichain
        (fun i h => utility (report h) i) (PMF.pure ∘ report)) faithful := by
  intro a eq
  obtain ⟨b, valid, law, consistent, incentives⟩ := compile a eq
  exact ⟨b, valid, law,
    ((source.sequentialEquilibrium_preservation_iff_rootOrUnreached target ends stops
      read report a b memory targetRecall eq.2).mpr ⟨consistent, incentives⟩) utility eq⟩

end GameTheory.Protocol.InformationModel
