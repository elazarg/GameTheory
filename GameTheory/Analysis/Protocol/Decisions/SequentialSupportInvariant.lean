module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.SupportedChoices
public import GameTheory.Analysis.Protocol.ContinuationHorizon

@[expose] public section

/-! # Support invariants from full-information-site continuation comparisons -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
  [E.FiniteMovers] {M : InformationModel E}

/-- Replacing a current choice can improve the payoff on an entire information
set. The bounds are on supported terminal payoffs after the committed choice
and after a legal whole continuation, respectively. -/
structure UniformContinuationGap (assessment : M.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : E.History → ℝ) {who : Player}
    [DecidableEq (M.InfoState who)] (site : M.InformationSite who)
    (choice : M.Choice who site.1) where
  /-- A legal policy available to the player at the site. -/
  alternative : M.BehavioralPolicy who
  /-- Uniform payoff ceiling after committing to the specified choice. -/
  upper : ℝ
  /-- Uniform payoff guarantee from the alternative policy. -/
  lower : ℝ
  strict : upper < lower
  choice_le : ∀ history : M.InformationHistory who site.1, ∀ final ∈
    (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who ((assessment.strategy who).commit site.1 choice)) history.1).support,
      payoff final ≤ upper
  alternative_ge : ∀ history : M.InformationHistory who site.1, ∀ final ∈
    (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who alternative) history.1).support, lower ≤ payoff final

/-- A choice with a uniform continuation gap has no assessed probability.
Every hidden history in the site counts, including histories with zero belief. -/
theorem UniformContinuationGap.excludes [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} [DecidableEq (M.InfoState who)]
    (site : M.InformationSite who)
    (choice : M.Choice who site.1) (gap : UniformContinuationGap assessment ends payoff site choice)
    (once : M.ActsOnceWhereItMatters) (running : InformationSite.AllNonterminal M site)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff)) :
    choice ∉ (assessment.strategy who site.1).support := by
  apply assessment.not_supported_choice_of_uniform_gap _ site
    (M.runnerFactorsAt_terminal ends once running) payoff rational
    (fun _ => payoffIntegrable_of_finite ..) choice gap.alternative gap.upper gap.lower gap.strict
  · intro history
    rw [← expect_constant _ gap.upper]
    exact expect_mono (gap.choice_le history) (payoffIntegrable_of_finite ..)
      (payoffIntegrable_constant ..)
  · intro history
    rw [← expect_constant _ gap.lower]
    exact expect_mono (gap.alternative_ge history) (payoffIntegrable_constant ..)
      (payoffIntegrable_of_finite ..)

/-- **A player expects at least what it can surely get.** If at every history that the player thinks
possible some policy surely pays `least`, then the player's own strategy pays that in
expectation. -/
theorem BehavioralAssessment.le_value_of_attains [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} (site : M.InformationSite who)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff))
    (least : ℝ) (alternative : M.BehavioralPolicy who)
    (attained : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
        assessment.strategy who alternative) history.1).support, least ≤ payoff final) :
    least ≤ expect ((assessment.belief who site).bind fun history =>
      M.runBehavioralTerminalFrom ends assessment.strategy history.1) payoff := by
  let context := assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff
  have optimal := (Context.isLocallyOptimal_iff_of_integrable (ctx := context)
    (payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)).mp rational
    alternative (Set.mem_univ _)
  simp only [context, continuationContextWith_value, Profile.update_eq_self] at optimal
  refine le_trans ?_ optimal
  rw [← expect_constant ((assessment.belief who site).bind fun history =>
    M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
      assessment.strategy who alternative) history.1) least]
  refine expect_mono (fun final reached => ?_) (payoffIntegrable_constant ..)
    (payoffIntegrable_of_finite ..)
  obtain ⟨history, possible, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  exact attained history possible final reached

/-- **A player that can surely get the best payoff takes no other action.** Suppose that at every
history the player thinks possible, no continuation pays more than `best`, and some policy surely
pays it. Then every action the player may choose can lead to `best`, at each of these histories. -/
theorem BehavioralAssessment.choice_attains [Finite E.History]
    (assessment : M.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {who : Player} (site : M.InformationSite who)
    (running : InformationSite.AllNonterminal M site)
    (rational : assessment.IsSequentiallyRationalAt site
      (assessment.continuationContextWith (M.runBehavioralTerminalFrom ends) site payoff))
    (best : ℝ)
    (upper : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends assessment.strategy history.1).support,
        payoff final ≤ best)
    (alternative : M.BehavioralPolicy who)
    (attained : ∀ history ∈ (assessment.belief who site).support, ∀ final ∈
      (M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature)
        assessment.strategy who alternative) history.1).support, best ≤ payoff final)
    {choice : M.Choice who site.1} (chosen : choice ∈ (assessment.strategy who site.1).support)
    {history : M.InformationHistory who site.1}
    (possible : history ∈ (assessment.belief who site).support) (closed : E.State → Prop)
    (step : ∀ state joint (legal : E.Legal state joint) target, closed state →
      target ∈ (E.step state ⟨joint, legal⟩).support → closed target)
    (enters : ∀ joint (legal : E.Legal history.1.state joint), joint who = choice.1 →
      ∀ target ∈ (E.step history.1.state ⟨joint, legal⟩).support, closed target) :
    ∃ final : E.History, E.terminal final.state ∧ closed final.state ∧ payoff final = best := by
  let law := (assessment.belief who site).bind fun history =>
    M.runBehavioralTerminalFrom ends assessment.strategy history.1
  have most : ∀ final ∈ law.support, payoff final ≤ best := by
    intro final reached
    obtain ⟨history, possible, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
    exact upper history possible final reached
  have least : best ≤ expect law payoff :=
    assessment.le_value_of_attains ends payoff site rational best alternative attained
  have sure := expect_eq_const_of_le_on_support law payoff best (payoffIntegrable_of_finite ..) most
    ((expect_le_const law payoff (payoffIntegrable_of_finite ..) best most).antisymm least)
  obtain ⟨final, reached, inside⟩ := M.runBehavioralTerminalFrom_exists_closed ends
    assessment.strategy who choice history.1 history.2 (running history) chosen closed step enters
  exact ⟨final, M.runBehavioralTerminalFrom_support_terminal ends _ _ final reached, inside,
    sure final ((PMF.mem_support_bind_iff _ _ _).mpr ⟨history, possible, reached⟩)⟩

end GameTheory.Protocol.InformationModel
