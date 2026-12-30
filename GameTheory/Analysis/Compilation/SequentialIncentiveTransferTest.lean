module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.SequentialOneShotTest
public import GameTheory.Analysis.Compilation.SequentialIncentiveTransfer
public import GameTheory.Analysis.Protocol.Enforcement.CommonCharge

@[expose] public section

/-! # Root comparisons can agree while sequential preservation fails

The two assessments both exit at the root. The only player can replace its
whole strategy under either assessment, yielding exactly the same laws of
unilateral deviations. At the unreached decision one assessment rewards
and the other punishes. The latter continuation can fail sequential
optimality even with identical root data.
-/

noncomputable section

namespace GameTheory.Tests.SequentialIncentiveTransfer

open GameTheory GameTheory.Protocol GameTheory.Math.Probability
open GameTheory.Tests.SubgamePerfect GameTheory.Tests.SubgameLocalization
open GameTheory.Tests.InformationLocalization (assessment decisionSite decision_fails
  decisionRecall decisionSite_mass terminal_eq)
open GameTheory.Tests.SequentialOneShot (rewardingAssessment rewardingProfile
  rewardingAssessment_consistent rewardingAssessment_isSequentialEquilibrium)
open InformationModel

private theorem prescribed_eq :
    model.runBehavioralTerminalFrom arena_wellFoundedHistories rewardingAssessment.strategy
      arena.initHistory =
    model.runBehavioralTerminalFrom arena_wellFoundedHistories assessment.strategy
      arena.initHistory := by
  change model.runBehavioralTerminalFrom arena_wellFoundedHistories
    (fun who => (rewardingProfile who).toBehavioral) arena.initHistory =
    model.runBehavioralTerminalFrom arena_wellFoundedHistories
      (fun who => (incumbentProfile who).toBehavioral) arena.initHistory
  rw [terminal_eq, terminal_eq]
  have choiceEq : model.historyChooser rewardingProfile arena.initHistory root_not_terminal =
      model.historyChooser incumbentProfile arena.initHistory root_not_terminal := rfl
  rw [arena.historyBackwardLaw_of_not_terminal_of_chooser_eq root_not_terminal _ choiceEq,
      arena.historyBackwardLaw_of_not_terminal root_not_terminal]
  apply bindOnSupport_congr
  intro state reached
  rw [incumbent_step_root, PMF.mem_support_pure_iff] at reached
  subst state
  rw [arena.historyBackwardLaw_of_terminal terminal_exited,
    arena.historyBackwardLaw_of_terminal terminal_exited]

/-- Both laws of every root comparison agree exactly, including the
prescribed outcome law. -/
theorem root_comparison_eq (who : Unit) (deviation : model.BehavioralPolicy who) :
    model.behavioralRootComparison arena_wellFoundedHistories observe
      rewardingAssessment.strategy who deviation =
    model.behavioralRootComparison arena_wellFoundedHistories observe
      assessment.strategy who deviation := by
  cases who
  have updated : Profile.update (sig := model.behavioralSignature)
        rewardingAssessment.strategy () deviation =
      Profile.update (sig := model.behavioralSignature) assessment.strategy () deviation := by
    funext player
    cases player
    simp only [Profile.update_same]
  simp only [behavioralRootComparison, prescribed_eq, updated]

private theorem rewarding_equilibrium :
    rewardingAssessment.IsSequentialEquilibrium decisionRecall.decisionInformationAntichain
      arena_wellFoundedHistories (fun who history => utility (observe history) who) := by
  have payoffEq : (fun who history => utility (observe history) who) =
      GameTheory.Tests.SequentialOneShot.sePayoff := by
    funext who
    cases who
    exact utility_observe
  rw [payoffEq]
  exact rewardingAssessment_isSequentialEquilibrium

/-- The unreached continuation gives a concrete failure of the exact
cross-assessment certificate despite agreement of the entire root family. -/
theorem transfer_fails :
    ¬ IncentiveComparison.Implies
      (model.rootOrUnreachedComparison arena_wellFoundedHistories observe rewardingAssessment)
      (model.rootOrUnreachedComparison arena_wellFoundedHistories observe assessment) := by
  intro implies
  have sourceHolds := (model.sequentialEquilibrium_iff_holds_rootOrUnreached
    arena_wellFoundedHistories observe rewardingAssessment decisionRecall
    rewardingAssessment_consistent utility).mp rewarding_equilibrium
  exact decision_fails (implies utility sourceHolds ()
    (.inr ⟨(decisionSite, rewardingPolicy.toBehavioral), decisionSite_mass⟩))

/-- Changing just the fidelity requirement at an unreached continuation
separates implementations of a fixed observed law in one sequential game. -/
theorem fidelity_separates :
    let problem := model.sequentialProblem arena_wellFoundedHistories
      decisionRecall.decisionInformationAntichain (fun who h => utility (observe h) who)
      (PMF.pure ∘ observe)
    let intended := problem.observe assessment
    problem.Implements intended (fun a => a = rewardingAssessment) ∧
      ¬ problem.Implements intended (fun a => a = assessment) := by
  intro problem intended
  constructor
  · refine ⟨rewardingAssessment, rfl, ?_, rewarding_equilibrium⟩
    exact congrArg (fun law => PMF.bind law (PMF.pure ∘ observe)) prescribed_eq
  · rintro ⟨_, rfl, _, eq⟩
    exact decision_fails ((model.isSequentiallyRational_iff_holds arena_wellFoundedHistories
      observe assessment utility).mp eq.1 () (decisionSite, rewardingPolicy.toBehavioral))

/-- The audit sees only one observation. At every deposit the clean implementation
test accepts rewarding and rejects punishing, despite identical initialized play. -/
theorem clean_charge_test_separates {deposit : ℝ} (nonneg : 0 ≤ deposit) :
    let passes := fun a : model.BehavioralAssessment =>
      a.IsSequentiallyConsistent decisionRecall.decisionInformationAntichain ∧
      a.SwitchGainsCovered arena_wellFoundedHistories (fun who h => utility (observe h) who)
        (fun _ => ()) (fun _ => Set.univ) (fun _ => deposit)
    passes rewardingAssessment ∧ ¬ passes assessment := by
  intro passes
  have criterion (a : model.BehavioralAssessment) := a.exists_charges_iff decisionRecall
    arena_wellFoundedHistories (fun who h => utility (observe h) who) (fun _ => ())
    (fun _ => Set.univ) (fun _ => deposit) (fun _ => nonneg)
  constructor
  · refine (criterion rewardingAssessment).mp ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, nonneg⟩,
      fun _ _ _ => rfl, ?_⟩
    simpa only [sub_zero] using rewarding_equilibrium
  · intro accepted
    obtain ⟨charge, _, silent, eq⟩ := (criterion assessment).mpr accepted
    have zero (who : Unit) := silent who () (Set.mem_univ _)
    simp only [zero, sub_zero] at eq
    exact decision_fails ((model.isSequentiallyRational_iff_holds arena_wellFoundedHistories
      observe assessment utility).mp eq.1 () (decisionSite, rewardingPolicy.toBehavioral))

/-! A normal-form source has one binary decision and no continuation game.
The target has a distinct, unreached decision after entering. Its result
counts both exiting and rewarding as success. -/

def binaryGame : GameForm Unit :=
  GameForm.deterministic ⟨fun _ => Bool, Bool⟩ (fun profile => profile ())

def binaryResult (history : arena.History) : Bool :=
  decide (history.state = .exited ∨ history.state = .rewarded)

private theorem binary_law (history : arena.History)
    (atDecision : history = arena.initHistory ∨ history = decisionHistory) :
    (model.runBehavioralTerminalFrom arena_wellFoundedHistories rewardingAssessment.strategy
      history).map binaryResult = PMF.pure true := by
  change (model.runBehavioralTerminalFrom arena_wellFoundedHistories
    (fun who => (rewardingProfile who).toBehavioral) history).map _ = _
  rw [terminal_eq]
  rcases atDecision with rfl | rfl
  · have choiceEq : model.historyChooser rewardingProfile arena.initHistory root_not_terminal =
        model.historyChooser incumbentProfile arena.initHistory root_not_terminal := rfl
    rw [arena.historyBackwardLaw_of_not_terminal_of_chooser_eq root_not_terminal _ choiceEq]
    rw [map_bindOnSupport]
    rw [← PMF.bind_const (arena.step _ _) (PMF.pure true)]
    apply bindOnSupport_eq_bind_of_eq_on_support
    intro state reached
    rw [incumbent_step_root, PMF.mem_support_pure_iff] at reached
    subst state
    rw [arena.historyBackwardLaw_of_terminal terminal_exited, PMF.pure_map]
    rfl
  · rw [arena.historyBackwardLaw_of_not_terminal decision_not_terminal, map_bindOnSupport]
    rw [← PMF.bind_const (arena.step _ _) (PMF.pure true)]
    apply bindOnSupport_eq_bind_of_eq_on_support
    intro state reached
    have stepEq : arena.step decisionHistory.state
        (model.historyChooser rewardingProfile decisionHistory decision_not_terminal) =
        PMF.pure State.rewarded := rewarding_step_decision
    rw [stepEq, PMF.mem_support_pure_iff] at reached
    subst state
    rw [arena.historyBackwardLaw_of_terminal terminal_rewarded, PMF.pure_map]
    rfl

/-- A root incentive in a different source representation certifies both
root and unreached decisions in the target, with equal prescribed result. -/
theorem binary_nash_to_se (utility : Bool → Unit → ℝ)
    (source : IsNash binaryGame (euPreference utility) (fun _ => true)) :
    rewardingAssessment.IsSequentialEquilibrium decisionRecall.decisionInformationAntichain
      arena_wellFoundedHistories (fun who history => utility (binaryResult history) who) ∧
    (model.runBehavioralTerminalFrom arena_wellFoundedHistories rewardingAssessment.strategy
      arena.initHistory).map binaryResult = binaryGame.play (fun _ => true) := by
  have binaryOrder : utility false () ≤ utility true () := by
    have compared := (isNash_iff _).mp source () false
    change (IncentiveComparison.mk (PMF.pure true) (PMF.pure false)).Holds
      (utility · ()) at compared
    simpa only [IncentiveComparison.holds_iff, expect_pure] using compared
  refine ⟨(model.sequentialEquilibrium_iff_holds_rootOrUnreached arena_wellFoundedHistories
    binaryResult rewardingAssessment decisionRecall rewardingAssessment_consistent
    utility).mpr ?_, binary_law _ (.inl rfl)⟩
  intro who deviation
  cases who
  have prescribed : (model.rootOrUnreachedComparison arena_wellFoundedHistories binaryResult
      rewardingAssessment () deviation).prescribed = PMF.pure true := by
    cases deviation with
    | inl => exact binary_law _ (.inl rfl)
    | inr localDeviation =>
      obtain ⟨⟨site, _⟩, _⟩ := localDeviation
      have occurrence : ∀ history : model.InformationHistory () site.1,
          history.1 = arena.initHistory ∨ history.1 = decisionHistory := by
        intro history
        have current : history.1.state = site.1 :=
          (signals_infoOf_state history.1.trace).symm.trans history.2
        rcases GameTheory.Tests.SequentialOneShot.site_cases site with root | decision
        · exact .inl (eq_initHistory_of_root history.1.trace (current.trans root))
        · exact .inr (eq_decisionHistory _ (current.trans decision))
      simp only [rootOrUnreachedComparison, assessmentComparison_prescribed,
        assessmentLaw, assessmentLawWith, Profile.update_eq_self, PMF.map_bind]
      rw [← PMF.bind_const (rewardingAssessment.belief () site) (PMF.pure true)]
      exact bind_congr_on_support _ fun history _ => binary_law _ (occurrence history)
  rw [IncentiveComparison.holds_iff, prescribed, expect_pure]
  apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
  intro result _
  cases result
  · exact binaryOrder
  · exact le_rfl

end GameTheory.Tests.SequentialIncentiveTransfer
