module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Sequential
public import GameTheory.Analysis.Protocol.CounterfactualDecomposition
public import GameTheory.Protocol.BehavioralTerminal
public import GameTheory.Protocol.RestrictionExecution
public import GameTheory.Protocol.JointDistribution

@[expose] public section

/-! # Equivalent continuation horizons after a bounded prefix

A remaining-horizon context and a full-horizon context have identical outcome
laws once both reach termination, and under a global horizon both are terminal
play. This connects results stated with a step count to the terminal-play
sequential equilibrium of the library.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} [DecidableEq Player]
  {E : ExecutionProtocol Player} [E.FiniteMovers] (M : InformationModel E)

omit [DecidableEq Player] in
/-- Terminal play stays in every set of states closed under legal steps. -/
theorem runBehavioralTerminalFrom_support_closed (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (closed : E.State → Prop)
    (step : ∀ state joint (legal : E.Legal state joint) target, closed state →
      target ∈ (E.step state ⟨joint, legal⟩).support → closed target)
    (history : E.History) (holds : closed history.state) :
    ∀ final ∈ (M.runBehavioralTerminalFrom certificate profile history).support,
      closed final.state := by
  induction history using certificate.induction with
  | _ current ih =>
      intro final supported
      by_cases stopped : E.terminal current.state
      · rw [InformationModel.runBehavioralTerminalFrom,
          E.randomizedBackwardLaw_of_terminal stopped, PMF.mem_support_pure_iff] at supported
        subst supported
        exact holds
      · rw [InformationModel.runBehavioralTerminalFrom,
          E.randomizedBackwardLaw_of_not_terminal stopped, PMF.support_bind] at supported
        obtain ⟨drawn, _, continued⟩ := Set.mem_iUnion₂.mp supported
        rw [PMF.mem_support_bindOnSupport_iff] at continued
        obtain ⟨target, realized, child⟩ := continued
        exact ih (current.extend drawn.2 realized) ⟨drawn.1, drawn.2, realized⟩
          (step _ _ drawn.2 _ holds realized) final child

/-- **What follows a committed action.** Take a set of states closed under legal steps that contains
every state the action can lead to. Terminal play after committing to the action ends in it. -/
theorem runBehavioralTerminalFrom_commit_closed
    [∀ i, DecidableEq (M.InfoState i)] (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (who : Player) {info : M.InfoState who}
    (action : M.Choice who info) (history : E.History) (seen : M.infoOf who history.trace = info)
    (running : ¬ E.terminal history.state) (closed : E.State → Prop)
    (step : ∀ state joint (legal : E.Legal state joint) target, closed state →
      target ∈ (E.step state ⟨joint, legal⟩).support → closed target)
    (enters : ∀ joint (legal : E.Legal history.state joint), joint who = action.1 →
      ∀ target ∈ (E.step history.state ⟨joint, legal⟩).support, closed target) :
    ∀ final ∈ (M.runBehavioralTerminalFrom certificate
      (Profile.update (sig := M.behavioralSignature) profile who
        ((profile who).commit info action)) history).support,
      closed final.state ∧ E.terminal final.state := by
  intro final supported
  let deviating := Profile.update (sig := M.behavioralSignature) profile who
    ((profile who).commit info action)
  refine ⟨?_, M.runBehavioralTerminalFrom_support_terminal certificate deviating _ final
    supported⟩
  change final ∈ (M.runBehavioralTerminalFrom certificate deviating history).support at supported
  rw [M.runBehavioralTerminalFrom_of_not_terminal _ _ running, PMF.support_bind] at supported
  obtain ⟨draw, drawn, continued⟩ := Set.mem_iUnion₂.mp supported
  rw [PMF.mem_support_bindOnSupport_iff] at continued
  obtain ⟨target, realized, child⟩ := continued
  have chosen : draw.1 who = action.1 := by
    have own : draw.1 who ∈ ((M.behavioralJoint deviating history.trace running).map
        (fun joint => joint.1 who)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨draw, drawn, rfl⟩
    rw [M.behavioralJoint_map_eval, seen] at own
    simpa [deviating, Profile.update_same, InformationModel.BehavioralPolicy.commit_self,
      PMF.pure_map] using own
  exact M.runBehavioralTerminalFrom_support_closed certificate deviating closed step _
    (enters draw.1 draw.2 chosen target realized) final child

omit [DecidableEq Player] in
/-- **What follows a possible action.** If a player may choose the action, then terminal play can
end in every set of states that is closed under legal steps and contains every state the action can
lead to. -/
theorem runBehavioralTerminalFrom_exists_closed
    (certificate : E.WellFoundedHistories) (profile : ∀ who, M.BehavioralPolicy who)
    (who : Player) {info : M.InfoState who} (action : M.Choice who info) (history : E.History)
    (seen : M.infoOf who history.trace = info) (running : ¬ E.terminal history.state)
    (chosen : action ∈ (profile who info).support) (closed : E.State → Prop)
    (step : ∀ state joint (legal : E.Legal state joint) target, closed state →
      target ∈ (E.step state ⟨joint, legal⟩).support → closed target)
    (enters : ∀ joint (legal : E.Legal history.state joint), joint who = action.1 →
      ∀ target ∈ (E.step history.state ⟨joint, legal⟩).support, closed target) :
    ∃ final ∈ (M.runBehavioralTerminalFrom certificate profile history).support,
      closed final.state := by
  have marginal : action.1 ∈ ((M.behavioralJoint profile history.trace running).map
      (fun draw => draw.1 who)).support := by
    rw [M.behavioralJoint_map_eval, seen]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨action, chosen, rfl⟩
  obtain ⟨draw, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp marginal
  obtain ⟨target, realized⟩ := (E.step history.state draw).support_nonempty
  obtain ⟨final, child⟩ := (M.runBehavioralTerminalFrom certificate profile
    (history.extend draw.2 realized)).support_nonempty
  refine ⟨final, ?_, M.runBehavioralTerminalFrom_support_closed certificate profile closed step _
    (enters draw.1 draw.2 same target realized) final child⟩
  rw [M.runBehavioralTerminalFrom_of_not_terminal _ _ running, PMF.mem_support_bind_iff]
  exact ⟨draw, drawn, (PMF.mem_support_bindOnSupport_iff _ _).mpr ⟨target, realized, child⟩⟩

omit [DecidableEq Player] in
theorem runBehavioralFrom_remaining
    (profile : ∀ who, M.BehavioralPolicy who) (horizon : Nat)
    (bounded : E.BoundedHorizon horizon) (history : E.History) :
    M.runBehavioralFrom profile (horizon - history.trace.length) history =
      M.runBehavioralFrom profile horizon history := by
  have terminal (last : E.History)
      (supported : last ∈ (M.runBehavioralFrom profile
        (horizon - history.trace.length) history).support) : E.terminal last.state := by
    rcases E.runRandomizedFor_terminal_or_length (M.randomizedChooser profile)
      (horizon - history.trace.length) history last supported with stopped | length
    · exact stopped
    · exact bounded last.state last.trace (by omega)
  have split : horizon = (horizon - history.trace.length) +
      (horizon - (horizon - history.trace.length)) := by omega
  conv_rhs => rw [split, M.runBehavioralFrom_add]
  symm
  refine Eq.trans (bind_congr_on_support _ fun last supported => ?_) (PMF.bind_pure _)
  exact M.runBehavioralFrom_of_terminal profile _ (terminal last supported)

omit [DecidableEq Player] in
/-- Under a global horizon, terminal play from a history is play for the
remaining steps. -/
theorem runBehavioralTerminalFrom_eq_remaining (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) {horizon : Nat}
    (bounded : E.BoundedHorizon horizon) (history : E.History) :
    M.runBehavioralTerminalFrom certificate profile history =
      M.runBehavioralFrom profile (horizon - history.trace.length) history := by
  rw [M.runBehavioralFrom_remaining profile horizon bounded history,
    M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded certificate bounded]

omit [DecidableEq Player] in
/-- Under a global horizon, terminal play from the initial history is play for
that horizon. -/
theorem runBehavioralTerminalFrom_initHistory (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) {horizon : Nat}
    (bounded : E.BoundedHorizon horizon) :
    M.runBehavioralTerminalFrom certificate profile E.initHistory =
      M.runBehavioral profile horizon :=
  M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded certificate bounded profile
    E.initHistory

/-- Under a global horizon, sequential equilibrium is the same predicate as
equilibrium against play cut off at that horizon. -/
theorem BehavioralAssessment.isSequentialEquilibrium_iff_truncated_of_bounded
    (assessment : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (certificate : E.WellFoundedHistories) {horizon : Nat}
    (bounded : E.BoundedHorizon horizon) (payoff : Player → E.History → ℝ) :
    assessment.IsSequentialEquilibrium antichain certificate payoff ↔
      assessment.IsSequentialEquilibriumFor antichain (fun who site =>
        assessment.truncatedContinuationContext site (payoff who) horizon) := by
  have contexts : (fun who site => assessment.continuationContext certificate site
      (payoff who)) =
      (fun who (site : M.InformationSite who) =>
        assessment.truncatedContinuationContext site (payoff who) horizon) := by
    funext who site
    exact assessment.continuationContext_eq_truncated_of_bounded certificate bounded site
      (payoff who)
  rw [BehavioralAssessment.IsSequentialEquilibrium, contexts]

end GameTheory.Protocol.InformationModel
