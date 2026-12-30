module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.BehavioralTerminal
public import GameTheory.Protocol.DecisionRecall
public import GameTheory.Protocol.HistoryPathMass

@[expose] public section

/-! # One step of play with at most one mover

The history after a joint action (`GameTheory.Protocol.ExecutionProtocol.History.follow`)
turns one step of behavioral play into the mover's draw followed by the
transition its choice causes
(`GameTheory.Protocol.InformationModel.runBehavioralFrom_one_of_active`), or into
the transition alone when nobody moves
(`GameTheory.Protocol.InformationModel.runBehavioralFrom_one_of_idle`). A player who
uses another law at one decision and then goes on as before changes this one step
(`GameTheory.Protocol.InformationModel.runBehavioralTerminalFrom_update_withLaw`).
-/

noncomputable section

namespace GameTheory.Protocol

open Math.Probability

variable {ι : Type*}

namespace ExecutionProtocol

variable {E : ExecutionProtocol ι}

open Classical in
/-- The law of the next history after a joint action, and the history itself if the
joint action is not legal. -/
def History.follow (h : E.History) (joint : ∀ i, Option (E.Action i)) : PMF E.History :=
  if legal : E.Legal h.state joint then
    (E.step h.state ⟨joint, legal⟩).bindOnSupport fun _ reached =>
      PMF.pure (h.extend legal reached)
  else PMF.pure h

theorem History.follow_of_legal (h : E.History) {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) :
    h.follow joint = (E.step h.state ⟨joint, legal⟩).bindOnSupport fun _ reached =>
      PMF.pure (h.extend legal reached) :=
  dite_eq_left legal

theorem History.mem_follow_support {h later : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) :
    later ∈ (h.follow joint).support ↔ ∃ (target : E.State)
      (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support),
        later = h.extend legal reached := by
  rw [h.follow_of_legal legal, PMF.mem_support_bindOnSupport_iff]
  simp only [PMF.mem_support_pure_iff]

theorem History.extend_congr {h : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {first second : E.State} (same : first = second)
    {left : first ∈ (E.step h.state ⟨joint, legal⟩).support}
    {right : second ∈ (E.step h.state ⟨joint, legal⟩).support} :
    h.extend legal left = h.extend legal right := by
  subst same
  rfl

theorem History.extend_ne_initHistory (h : E.History) {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {target : E.State}
    (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support) :
    h.extend legal reached ≠ E.initHistory := fun same =>
  Nat.succ_ne_zero _ (congrArg (fun history : E.History => history.trace.length) same)

theorem History.trace_length_of_prior {h later : E.History} (nonempty : later ≠ E.initHistory)
    (prior : later.prior = h) : later.trace.length = h.trace.length + 1 := by
  subst prior
  obtain ⟨state, trace⟩ := later
  cases trace with
  | start => exact (nonempty rfl).elim
  | extend => rfl

/-- Following a legal joint action extends the history. -/
theorem History.prior_of_mem_follow {h later : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) (member : later ∈ (h.follow joint).support) :
    later ≠ E.initHistory ∧ later.prior = h := by
  obtain ⟨target, reached, rfl⟩ := (History.mem_follow_support legal).mp member
  exact ⟨h.extend_ne_initHistory legal reached, rfl⟩

/-- The law of the next state after a legal joint action. -/
theorem History.follow_map_state (h : E.History) {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) :
    (h.follow joint).map History.state = E.step h.state ⟨joint, legal⟩ := by
  rw [h.follow_of_legal legal, map_bindOnSupport]
  calc _ = (E.step h.state ⟨joint, legal⟩).bindOnSupport fun target _ => PMF.pure target :=
        bindOnSupport_congr _ fun target reached => by rw [PMF.pure_map]; rfl
    _ = _ := by rw [PMF.bindOnSupport_eq_bind, PMF.bind_pure]

/-- What a legal joint action does to a property of the history, if the property after
the step depends on the next state only. -/
theorem History.follow_map_eq {α : Type*} (h : E.History) {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) (read : E.History → α) (after : E.State → α)
    (same : ∀ target (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support),
      read (h.extend legal reached) = after target) :
    (h.follow joint).map read = (E.step h.state ⟨joint, legal⟩).map after := by
  rw [← h.follow_map_state legal, PMF.map_comp]
  refine map_congr_on_support _ fun later member => ?_
  obtain ⟨target, reached, rfl⟩ := (History.mem_follow_support legal).mp member
  exact same target reached

/-- If one thing can happen in a step, then there is one history after it. -/
theorem History.follow_eq_pure (h : E.History) {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {target : E.State}
    (sure : E.step h.state ⟨joint, legal⟩ = PMF.pure target) :
    ∃ later, h.follow joint = PMF.pure later := by
  have reached : target ∈ (E.step h.state ⟨joint, legal⟩).support := by
    rw [sure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  refine ⟨h.extend legal reached, ?_⟩
  rw [← PMF.map_id (h.follow joint), h.follow_map_eq legal id (fun _ => h.extend legal reached)
    fun other member => History.extend_congr legal ?_]
  · exact PMF.map_const _ _
  · rw [sure] at member
    exact (PMF.mem_support_pure_iff _ _).mp member

end ExecutionProtocol

namespace InformationModel

open ExecutionProtocol

variable {E : ExecutionProtocol ι} [E.FiniteMovers] (M : InformationModel E)

omit [E.FiniteMovers] in
/-- A choice of the only player who can move is a legal joint action. -/
theorem legal_singletonJoint [DecidableEq ι] {h : E.History} (running : ¬ E.terminal h.state)
    {who : ι} (alone : ∀ i, E.active h.state i → i = who)
    (choice : M.Choice who (M.infoOf who h.trace)) :
    E.Legal h.state (E.singletonJoint who choice.1) :=
  ExecutionProtocol.legal_of_legalOption running fun other => by
    by_cases same : other = who
    · subst other
      simpa using (M.menu_adequate who h.trace choice.1).mp choice.2
    · have idle : ¬ E.active h.state other := fun active => same (alone other active)
      simpa only [ExecutionProtocol.singletonJoint, same, dite_false, LegalOption] using idle

/-- One step of play at a history where at most `who` moves: `who` draws a choice, and
the protocol makes its transition. -/
theorem runBehavioralFrom_one_of_active [DecidableEq ι]
    (profile : (i : ι) → M.BehavioralPolicy i) {h : E.History}
    (running : ¬ E.terminal h.state) {who : ι}
    (alone : ∀ i, E.active h.state i → i = who) :
    M.runBehavioralFrom profile 1 h =
      (profile who (M.infoOf who h.trace)).bind fun choice =>
        h.follow (E.singletonJoint who choice.1) := by
  rw [M.runBehavioralFrom_succ_of_not_terminal profile 0 running,
    M.behavioralJoint_eq_map_of_at_most_one_active profile h.trace running who alone,
    PMF.bind_map]
  congr 1
  funext choice
  rw [h.follow_of_legal (M.legal_singletonJoint running alone choice)]
  rfl

/-- One step of play at a history where nobody moves. -/
theorem runBehavioralFrom_one_of_idle
    (profile : (i : ι) → M.BehavioralPolicy i) {h : E.History}
    (running : ¬ E.terminal h.state) (idle : ∀ i, ¬ E.active h.state i) :
    M.runBehavioralFrom profile 1 h = h.follow E.noop := by
  rw [M.runBehavioralFrom_succ_of_not_terminal profile 0 running,
    M.behavioralJoint_eq_pure_of_no_active profile h.trace running idle, PMF.pure_bind,
    h.follow_of_legal (E.noop_isLegal running idle)]
  rfl

/-- One step from a running history leads to its extensions. -/
theorem prior_of_mem_runBehavioralFrom_one (profile : (i : ι) → M.BehavioralPolicy i)
    {h later : E.History} (running : ¬ E.terminal h.state)
    (member : later ∈ (M.runBehavioralFrom profile 1 h).support) :
    later ≠ E.initHistory ∧ later.prior = h := by
  rw [M.runBehavioralFrom_succ_of_not_terminal profile 0 running, PMF.mem_support_bind_iff]
    at member
  obtain ⟨joint, _, member⟩ := member
  obtain ⟨target, reached, member⟩ := (PMF.mem_support_bindOnSupport_iff _ _).mp member
  rw [show later = h.extend joint.2 reached from (PMF.mem_support_pure_iff _ _).mp member]
  exact ⟨h.extend_ne_initHistory joint.2 reached, rfl⟩

/-- Play after a player replaces its law at the current information only: its draw from
the new law, and then the play of the old profile. -/
theorem runBehavioralTerminalFrom_update_withLaw [DecidableEq ι] (remembers : M.DecisionRecall)
    (ends : E.WellFoundedHistories) (profile : (i : ι) → M.BehavioralPolicy i) {who : ι}
    [DecidableEq (M.InfoState who)] {h : E.History} (running : ¬ E.terminal h.state)
    (active : E.active h.state who) (alone : ∀ i, E.active h.state i → i = who)
    {info : M.InfoState who} (here : M.infoOf who h.trace = info) (law : PMF (M.Choice who info)) :
    M.runBehavioralTerminalFrom ends (Profile.update (sig := M.behavioralSignature) profile who
        ((profile who).withLaw info law)) h =
      (law.bind fun choice => h.follow (E.singletonJoint who choice.1)).bind
        (M.runBehavioralTerminalFrom ends profile) := by
  subst here
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends _ 1 h,
    M.runBehavioralFrom_one_of_active _ running alone, Profile.update_same,
    BehavioralPolicy.withLaw_self]
  refine bind_congr_on_support _ fun later member => ?_
  obtain ⟨choice, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
  have legal := M.legal_singletonJoint running alone choice
  obtain ⟨target, reached, rfl⟩ := (History.mem_follow_support legal).mp member
  refine M.runBehavioralTerminalFrom_congr ends _ fun final reaches _ player => ?_
  by_cases same : player = who
  · subst player
    rw [Profile.update_same]
    exact BehavioralPolicy.withLaw_of_ne _ _ _
      (remembers.infoOf_ne_after_step who legal reached active reaches.choose_spec)
  · rw [Profile.update_of_ne _ _ same]

end InformationModel

end GameTheory.Protocol
