module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.RestrictionIncentives
public import GameTheory.Analysis.Protocol.SequentialLimits
public import GameTheory.Protocol.SingleStep

@[expose] public section

/-! # Values and gains of a single local deviation

When a player cannot revisit a consequential decision, committing to a
lottery there gives the expected value of its components. In a game with
one mover at a time we can also expand the resulting continuation step.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability Filter

/-- The value at a site of using a law there once. -/
def BehavioralAssessment.onceValue {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι}
    [E.FiniteMovers] {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)]
    (assessment : N.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : E.History → ℝ) {i : ι} (site : N.InformationSite i)
    (law : PMF (N.Choice i site.1)) : ℝ :=
  (assessment.continuationContext ends site payoff).value ((assessment.strategy i).withLaw site.1
    law)

variable {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)]

/-- What the player gains at a site by using another law there once. -/
def BehavioralAssessment.gain (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) (law : PMF (N.Choice i site.1)) : ℝ :=
  (assessment.continuationContext ends site (payoff i)).value
      ((assessment.strategy i).withLaw site.1 law) -
    (assessment.continuationContext ends site (payoff i)).value (assessment.strategy i)

theorem BehavioralAssessment.gain_eq_onceValue_sub (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) (law : PMF (N.Choice i site.1)) :
    assessment.gain ends payoff site law = assessment.onceValue ends (payoff i) site law -
      assessment.onceValue ends (payoff i) site (assessment.strategy i site.1) := by
  rw [gain, onceValue, onceValue, BehavioralPolicy.withLaw_eq_self]

section

variable [Finite E.History]

theorem BehavioralAssessment.onceValue_strategy (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : E.History → ℝ) {i : ι}
    (site : N.InformationSite i) :
    assessment.onceValue ends payoff site (assessment.strategy i site.1) =
      expect (assessment.belief i site) fun h =>
        expect (N.runBehavioralTerminalFrom ends assessment.strategy h.1) payoff := by
  rw [onceValue, BehavioralPolicy.withLaw_eq_self, assessment.continuationContext_value,
    Profile.update_eq_self, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]

/-- The player draws once from the law, and play goes on as before. -/
theorem BehavioralAssessment.onceValue_eq (assessment : N.BehavioralAssessment)
    (remembers : N.DecisionRecall) (ends : E.WellFoundedHistories) (payoff : E.History → ℝ)
    (alone : ∀ {state i j}, E.active state i → E.active state j → i = j) {i : ι}
    (site : N.InformationSite i)
    (running : ∀ h ∈ (assessment.belief i site).support, ¬ E.terminal h.1.state)
    (law : PMF (N.Choice i site.1)) :
    assessment.onceValue ends payoff site law = expect (assessment.belief i site) fun h =>
      expect ((law.bind fun choice => h.1.follow (E.singletonJoint i choice.1)).bind
        (N.runBehavioralTerminalFrom ends assessment.strategy)) payoff := by
  rw [onceValue, assessment.continuationContext_value,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  refine expect_congr_on_support fun h member => ?_
  rw [N.runBehavioralTerminalFrom_update_withLaw remembers ends _ (running h member)
    (InformationSite.active N site h)
    (fun _ other => alone other (InformationSite.active N site h)) h.2]

/-- Mixtures of local laws preserve the corresponding average value. No
restriction on simultaneous moves or on the size of the lottery is needed. -/
theorem BehavioralAssessment.onceValue_bind (assessment : N.BehavioralAssessment)
    (once : N.ActsOnceWhereItMatters) (ends : E.WellFoundedHistories) (payoff : E.History → ℝ)
    {i : ι} (site : N.InformationSite i)
    {α : Type*} (lottery : PMF α) (law : α → PMF (N.Choice i site.1)) :
    assessment.onceValue ends payoff site (lottery.bind law) =
      expect lottery fun option => assessment.onceValue ends payoff site (law option) := by
  simp only [onceValue, assessment.continuationContext_withLaw_eq_expect once]
  exact expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)

end

/-- Gains are continuous in the assessment and in the law. -/
theorem BehavioralAssessmentConvergesPointwise.gain [Finite E.History]
    {sequence : ℕ → N.BehavioralAssessment} {limit : N.BehavioralAssessment}
    (converges : BehavioralAssessmentConvergesPointwise sequence limit)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) {laws : ℕ → PMF (N.Choice i site.1)}
    {law : PMF (N.Choice i site.1)} (lawsConverge : PMFConvergesPointwise laws law) :
    Tendsto (fun n => (sequence n).gain ends payoff site (laws n)) atTop
      (nhds (limit.gain ends payoff site law)) := by
  let _ : Fintype E.History := Fintype.ofFinite _
  let total : ℝ := ∑ history : E.History, |payoff i history|
  have bounded (history : E.History) : |payoff i history| ≤ total :=
    Finset.single_le_sum (fun other _ => abs_nonneg (payoff i other)) (Finset.mem_univ history)
  have value (replacement : ℕ → N.BehavioralPolicy i) (target : N.BehavioralPolicy i)
      (replaced : ∀ decision : N.InformationSite i,
        PMFConvergesPointwise (fun n => replacement n decision.1) (target decision.1)) :=
    N.continuationContext_value_tendsto_of_bounded_terminal ends
      (fun j decision => converges.strategy j decision) i site (converges.belief i site)
      replaced (payoff i) total ((abs_nonneg _).trans (bounded E.initHistory))
      (fun final _ => bounded final)
  refine (value _ _ fun decision => ?_).sub (value _ _ (converges.strategy i))
  by_cases same : decision = site
  · subst decision
    simpa only [BehavioralPolicy.withLaw_self] using lawsConverge
  · have different : decision.1 ≠ site.1 := fun equal => same (Subtype.ext equal)
    simpa only [BehavioralPolicy.withLaw_of_ne _ _ _ different] using
      converges.strategy i decision

/-- A lottery of local deviations has the corresponding average gain.
The lottery may have an infinite support. -/
theorem BehavioralAssessment.gain_bind [Finite E.History] (once : N.ActsOnceWhereItMatters)
    (assessment : N.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : ι → E.History → ℝ) {i : ι} (site : N.InformationSite i) {α : Type*}
    (lottery : PMF α) (law : α → PMF (N.Choice i site.1)) :
    assessment.gain ends payoff site (lottery.bind law) =
      expect lottery fun option => assessment.gain ends payoff site (law option) := by
  have integrable : PayoffIntegrable lottery
      (fun option => assessment.onceValue ends (payoff i) site (law option)) := by
    simp only [onceValue, assessment.continuationContext_withLaw_eq_expect once]
    exact payoffIntegrable_bind_conditionalExpectation _ _ _ (payoffIntegrable_of_finite _ _)
  simp only [assessment.gain_eq_onceValue_sub]
  rw [assessment.onceValue_bind once, expect_sub integrable (payoffIntegrable_constant _ _),
    expect_constant]

/-- A player gains nothing by what it does anyway. -/
theorem BehavioralAssessment.gain_strategy (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) :
    assessment.gain ends payoff site (assessment.strategy i site.1) = 0 := by
  rw [gain, BehavioralPolicy.withLaw_eq_self, sub_self]

end GameTheory.Protocol.InformationModel
