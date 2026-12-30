module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Sequential
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheory.Analysis.Protocol.Incentives

@[expose] public section

/-! # Disclosure that changes sequential incentives -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] (M : InformationModel E)

/-- At an informed decision, the terminal reward depends in expectation
only on the player's local action law. The player can obtain a stated
reward with a legal choice. This premise concerns every history in the
site, including ones with zero posterior probability. -/
structure ObservedPayoffChoice (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) (reward : ℝ) (who : Player)
    (site : M.InformationSite who) where
  /-- Expected payoff assigned to each local choice. -/
  score : M.Choice who site.1 → ℝ
  /-- A legal choice attaining the stated reward. -/
  choice : M.Choice who site.1
  chosen : score choice = reward
  value : ∀ (profile : Profile M.behavioralSignature) (history : M.InformationHistory who site.1),
    expect (M.runBehavioralTerminalFrom ends profile history.1) payoff =
      expect (profile who site.1) score

/-- Sequential rationality forces the recipient to obtain at least the
available reward, regardless of its assessment's beliefs at that site. -/
theorem ObservedPayoffChoice.reward_le (ends : E.WellFoundedHistories)
    (utility : Player → E.History → ℝ) (assessment : M.BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational ends utility)
    {who : Player} (bound : ℝ) (bounded : ∀ history, |utility who history| ≤ bound)
    {site : M.InformationSite who} {reward : ℝ}
    (observed : ObservedPayoffChoice M ends (utility who) reward who site) :
    reward ≤ expect (assessment.strategy who site.1) observed.score := by
  classical
  let payoff := utility who
  let replacement := (assessment.strategy who).withLaw site.1 (PMF.pure observed.choice)
  have holds := (M.isSequentiallyRational_iff_holds ends id assessment
    (fun history player => utility player history)).mp rational who (site, replacement)
  have integrable (law : PMF E.History) := payoffIntegrable_of_bounded law payoff bounded
  have optimum := (IncentiveComparison.holds_iff_of_integrable _ _
    (integrable _) (integrable _)).mp holds
  simp only [assessmentComparison_alternative, assessmentComparison_prescribed, PMF.map_id]
    at optimum
  have value (policy : M.BehavioralPolicy who) :
      expect (M.assessmentLaw ends assessment site policy) payoff =
        expect (policy site.1) observed.score := by
    let profile := Profile.update (sig := M.behavioralSignature) assessment.strategy who policy
    change expect ((assessment.belief who site).bind fun history =>
      M.runBehavioralTerminalFrom ends profile history.1) payoff = _
    have court : ∀ history : M.InformationHistory who site.1,
        expect (M.runBehavioralTerminalFrom ends profile history.1) payoff =
          expect (policy site.1) observed.score := by
      intro history
      rw [observed.value, show profile who = policy from Profile.update_same _ _ _]
    rw [expect_bind_tower_on_support _ _ _ (integrable _) (fun _ => _) (fun history _ =>
      (court history).symm), expect_constant]
  rw [value, value, show replacement site.1 = PMF.pure observed.choice from
    BehavioralPolicy.withLaw_self _ _ _, expect_pure, observed.chosen] at optimum
  exact optimum

/-- A reachable certified reply can force a sender gain even when the two players have
different payoffs. Only the reached disclosure continuations must transfer the recipient's
guarantee to a lower bound for the sender, including any expected disclosure charge. -/
theorem no_sequential_implementation_of_informed_response
    {Outcome : Type*} [Finite Outcome] (outcome : E.History → Outcome)
    (utility : Outcome → Player → ℝ) (bound : ℝ)
    (bounded : ∀ result who, |utility result who| ≤ bound)
    (memory : M.DecisionRecall) {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (sender recipient : Player) (distinct : recipient ≠ sender)
    (intended : PMF Outcome) (senderFloor recipientReward : ℝ)
    (advantage : expect intended (utility · sender) < senderFloor)
    (beforeReply : Nat)
    (disclose : ∀ profile : Profile M.behavioralSignature,
      ∃ replacement : M.BehavioralPolicy sender,
        ∀ history ∈ PMF.support (M.runBehavioral (Profile.update profile sender replacement)
            beforeReply),
          ∃ site : M.InformationSite recipient,
            M.infoOf recipient history.trace = site.1 ∧
            Nonempty (ObservedPayoffChoice M horizon.wellFoundedHistories
              (fun h => utility (outcome h) recipient) recipientReward recipient site) ∧
            (let continuation := M.runBehavioralTerminalFrom horizon.wellFoundedHistories
                (Profile.update profile sender replacement) history
             recipientReward ≤ expect continuation (fun h => utility (outcome h) recipient) →
               senderFloor ≤ expect continuation (fun h => utility (outcome h) sender))) :
    ¬ (M.sequentialProblem horizon.wellFoundedHistories memory.decisionInformationAntichain
      (fun i h => utility (outcome h) i) (PMF.pure ∘ outcome)).Implements
        intended (fun _ => True) := by
  classical
  let : Fintype Outcome := Fintype.ofFinite Outcome
  rintro ⟨assessment, _, law, eq⟩
  let ends := horizon.wellFoundedHistories
  let payoff := fun who h => utility (outcome h) who
  have rational : assessment.IsSequentiallyRational ends payoff :=
    eq.1
  have consistent := eq.2
  obtain ⟨replacement, informed⟩ := disclose assessment.strategy
  let deviated := Profile.update (sig := M.behavioralSignature)
    assessment.strategy sender replacement
  have reachedReward :
      senderFloor ≤ expect (M.runBehavioralTerminalFrom ends deviated E.initHistory)
        (payoff sender) := by
    have longer : E.BoundedHorizon (beforeReply + fuel) :=
      fun state trace length => horizon state trace (by omega)
    rw [M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends longer,
      M.runBehavioralFrom_add]
    apply expect_bind_ge_constant_on_support _ _ _ senderFloor
      (payoffIntegrable_of_bounded _ _ (fun history => bounded (outcome history) sender))
    intro history supported
    obtain ⟨site, exactView, ⟨observed⟩, senderGain⟩ := informed history supported
    rw [← M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends horizon]
    apply senderGain
    have conditionalValue : expect (M.runBehavioralTerminalFrom ends deviated history)
        (payoff recipient) =
        expect (deviated recipient site.1) observed.score :=
      observed.value deviated ⟨history, exactView⟩
    change recipientReward ≤
      expect (M.runBehavioralTerminalFrom ends deviated history) (payoff recipient)
    rw [conditionalValue, show deviated recipient = assessment.strategy recipient from
      Profile.update_of_ne _ _ distinct]
    exact observed.reward_le M ends payoff assessment rational bound
      (fun history => bounded (outcome history) recipient)
  have bayes := consistent.isBayesConsistent _
  have every := (M.isSequentiallyRational_iff_holds ends outcome assessment
    utility).mp rational
  have root := M.holds_root_of_assessment ends outcome assessment memory bayes
    utility every sender replacement
  have h := (IncentiveComparison.holds_iff_of_integrable _ _
    (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)).mp root
  change expect ((M.runBehavioralTerminalFrom ends deviated E.initHistory).map outcome)
      (utility · sender) ≤
    expect ((M.runBehavioralTerminalFrom ends assessment.strategy E.initHistory).map outcome)
      (utility · sender) at h
  rw [show (M.runBehavioralTerminalFrom ends assessment.strategy E.initHistory).map outcome =
    intended from law, expect_map] at h
  exact advantage.not_ge (reachedReward.trans h)

/-- With a shared payoff, if a sender can always reach an informed recipient
decision that guarantees a higher reward than the intended law, no
sequential equilibrium implements that law. This allows arbitrary legal
actions and all consistent beliefs, including on the disclosure histories. -/
theorem no_sequential_implementation_of_disclosure
    {Outcome : Type*} [Finite Outcome] (outcome : E.History → Outcome)
    (utility : Outcome → ℝ) (bound : ℝ) (bounded : ∀ result, |utility result| ≤ bound)
    (memory : M.DecisionRecall) {fuel : Nat} (horizon : E.BoundedHorizon fuel)
    (sender recipient : Player) (distinct : recipient ≠ sender)
    (intended : PMF Outcome) (reward : ℝ) (advantage : expect intended utility < reward)
    (beforeReply : Nat)
    (disclose : ∀ profile : Profile M.behavioralSignature,
      ∃ replacement : M.BehavioralPolicy sender,
        ∀ history ∈ PMF.support (M.runBehavioral (Profile.update profile sender replacement)
            beforeReply),
          ∃ site : M.InformationSite recipient,
            M.infoOf recipient history.trace = site.1 ∧
            Nonempty (ObservedPayoffChoice M horizon.wellFoundedHistories (utility ∘ outcome)
              reward recipient site)) :
    ¬ (M.sequentialProblem horizon.wellFoundedHistories memory.decisionInformationAntichain
      (fun _ h => utility (outcome h)) (PMF.pure ∘ outcome)).Implements
        intended (fun _ => True) := by
  apply M.no_sequential_implementation_of_informed_response outcome (fun result _ => utility result)
    bound (fun result _ => bounded result) memory horizon sender recipient distinct intended
    reward reward advantage beforeReply
  intro profile
  obtain ⟨replacement, informed⟩ := disclose profile
  refine ⟨replacement, fun h reached => ?_⟩
  obtain ⟨site, seen, observed⟩ := informed h reached
  exact ⟨site, seen, observed, id⟩

end GameTheory.Protocol.InformationModel
