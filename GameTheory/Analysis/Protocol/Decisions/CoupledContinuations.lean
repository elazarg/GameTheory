module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.BehavioralTerminal
public import GameTheory.Math.Probability.CoupledComparison

@[expose] public section

/-! # One-sided comparison of continuations

Compare the deviator's continuation values across two executions. A proof
may close a pair immediately with a payoff bound, or couple later histories
with a well-founded progress argument and an expected slack budget.
Local couplings may advance the two executions by different amounts.

`GameTheory.Protocol.InformationModel.runBehavioralUntil` plays until a history of a stopping
set or a terminal one. Terminal play is that play followed by terminal play from there.
-/

noncomputable section

namespace GameTheory.Protocol

open GameTheory.Math.Probability

universe uι

variable {ι : Type uι} {E : ExecutionProtocol ι} [E.FiniteMovers]

namespace InformationModel

variable (M : InformationModel E)

/-- One step of play from a nonterminal history reaches only its one-step
extensions, and whatever they reach. -/
theorem mem_support_runBehavioralFrom_one (policies : (i : ι) → M.BehavioralPolicy i)
    {history next : E.History} (running : ¬ E.terminal history.state)
    (member : next ∈ (M.runBehavioralFrom policies 1 history).support) :
    E.HistorySuccessor next history ∧
      ∀ later, E.HistoryReaches next later → E.HistoryReaches history later := by
  rw [M.runBehavioralFrom_succ_of_not_terminal policies 0 running,
    PMF.mem_support_bind_iff] at member
  obtain ⟨draw, _, stepped⟩ := member
  rw [PMF.mem_support_bindOnSupport_iff] at stepped
  obtain ⟨target, realized, reached⟩ := stepped
  change next ∈ (PMF.pure _).support at reached
  rw [PMF.mem_support_pure_iff] at reached
  subst reached
  exact ⟨⟨draw.1, draw.2, realized⟩, fun later reached =>
    ExecutionProtocol.HistoryReaches.step E draw.2 realized reached⟩

open Classical in
/-- **Play until a stopping set.** Behavioral play from a history, one step at a
time, until it reaches a history of the stopping set or a terminal history. -/
def runBehavioralUntil (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) (stopped : E.History → Prop) :
    E.History → PMF E.History :=
  E.historyBackwardRec certificate fun history recurse =>
    if stopped history then PMF.pure history
    else if running : E.terminal history.state then PMF.pure history
    else (M.runBehavioralFrom policies 1 history).bindOnSupport fun next member =>
      recurse next (M.mem_support_runBehavioralFrom_one policies running member).1

theorem runBehavioralUntil_of_stopped (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (stop : stopped history) :
    M.runBehavioralUntil certificate policies stopped history = PMF.pure history := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq, ite_eq_left stop ..]

theorem runBehavioralUntil_of_terminal (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (ended : E.terminal history.state) :
    M.runBehavioralUntil certificate policies stopped history = PMF.pure history := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq]
  split <;> rfl

/-- From an unstopped nonterminal history, play until the stopping set takes
one step and continues. -/
theorem runBehavioralUntil_of_running (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (going : ¬ stopped history) (running : ¬ E.terminal history.state) :
    M.runBehavioralUntil certificate policies stopped history =
      (M.runBehavioralFrom policies 1 history).bind
        (M.runBehavioralUntil certificate policies stopped) := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq, ite_eq_right going ..,
    dite_eq_right running]
  exact PMF.bindOnSupport_eq_bind _ _

/-- **Terminal play splits at a stopping set.** Terminal play from a history is
play until the stopping set followed by terminal play from there. -/
theorem runBehavioralTerminalFrom_eq_bind_runBehavioralUntil
    (certificate : E.WellFoundedHistories) (policies : (i : ι) → M.BehavioralPolicy i)
    (stopped : E.History → Prop) (start : E.History) :
    M.runBehavioralTerminalFrom certificate policies start =
      (M.runBehavioralUntil certificate policies stopped start).bind
        (M.runBehavioralTerminalFrom certificate policies) := by
  induction start using certificate.induction with
  | _ history ih =>
  by_cases stop : stopped history
  · rw [M.runBehavioralUntil_of_stopped certificate policies stop, PMF.pure_bind]
  by_cases ended : E.terminal history.state
  · rw [M.runBehavioralUntil_of_terminal certificate policies ended, PMF.pure_bind]
  rw [M.runBehavioralUntil_of_running certificate policies stop ended, PMF.bind_bind,
    M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate policies 1 history]
  apply bind_congr_on_support
  intro next member
  exact ih next (M.mem_support_runBehavioralFrom_one policies ended member).1

end InformationModel

end GameTheory.Protocol

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability

variable {Player Other : Type*} {E : ExecutionProtocol Player} {T : ExecutionProtocol Other}
  [E.FiniteMovers] [T.FiniteMovers] (M : InformationModel E) (N : InformationModel T)

/-- Terminal expected payoff is the average of the continuation value at an
arbitrary stopping frontier. -/
theorem expect_terminal_eq_expect_until (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (stopped : E.History → Prop)
    (start : E.History) (payoff : E.History → ℝ)
    (integrable : PayoffIntegrable (M.runBehavioralTerminalFrom certificate profile start) payoff) :
    expect (M.runBehavioralTerminalFrom certificate profile start) payoff =
      expect (M.runBehavioralUntil certificate profile stopped start) (fun history =>
        expect (M.runBehavioralTerminalFrom certificate profile history) payoff) := by
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate profile stopped start]
    at integrable ⊢
  exact expect_bind_tower _ _ _ integrable

/-- At coupled stopping frontiers, a candidate upper bound and reference
lower bound suffice for one-sided terminal payoff transfer. Each frontier
can cut execution at different histories, including a nonterminal exit.
The bound on each side only needs to hold on its stopped support. -/
theorem expect_terminal_le_of_coupled_stops
    (candidateEnds : E.WellFoundedHistories) (referenceEnds : T.WellFoundedHistories)
    (candidate : ∀ who, M.BehavioralPolicy who) (reference : ∀ who, N.BehavioralPolicy who)
    (candidateStop : E.History → Prop) (referenceStop : T.History → Prop)
    (candidateStart : E.History) (referenceStart : T.History)
    (candidatePayoff : E.History → ℝ) (referencePayoff : T.History → ℝ)
    (joint : PMF (E.History × T.History))
    (candidateLaw : joint.map Prod.fst =
      M.runBehavioralUntil candidateEnds candidate candidateStop candidateStart)
    (referenceLaw : joint.map Prod.snd =
      N.runBehavioralUntil referenceEnds reference referenceStop referenceStart)
    (candidateIntegrable :
      PayoffIntegrable (M.runBehavioralTerminalFrom candidateEnds candidate candidateStart)
        candidatePayoff)
    (referenceIntegrable :
      PayoffIntegrable (N.runBehavioralTerminalFrom referenceEnds reference referenceStart)
        referencePayoff)
    (upper : E.History → ℝ) (lower : T.History → ℝ) (slack : ℝ)
    (candidateBound : ∀ history ∈ (joint.map Prod.fst).support,
      expect (M.runBehavioralTerminalFrom candidateEnds candidate history) candidatePayoff ≤
        upper history)
    (referenceBound : ∀ history ∈ (joint.map Prod.snd).support,
      lower history ≤
        expect (N.runBehavioralTerminalFrom referenceEnds reference history) referencePayoff)
    (ordered : ∀ pair ∈ joint.support, upper pair.1 ≤ lower pair.2 + slack) :
    expect (M.runBehavioralTerminalFrom candidateEnds candidate candidateStart) candidatePayoff ≤
      expect (N.runBehavioralTerminalFrom referenceEnds reference referenceStart) referencePayoff +
        slack := by
  rw [M.expect_terminal_eq_expect_until candidateEnds candidate candidateStop candidateStart
      candidatePayoff candidateIntegrable, ← candidateLaw,
    N.expect_terminal_eq_expect_until referenceEnds reference referenceStop referenceStart
      referencePayoff referenceIntegrable, ← referenceLaw]
  rw [expect_map, expect_map]
  let candidateValue history :=
    expect (M.runBehavioralTerminalFrom candidateEnds candidate history) candidatePayoff
  let referenceValue history :=
    expect (N.runBehavioralTerminalFrom referenceEnds reference history) referencePayoff
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil candidateEnds candidate
    candidateStop candidateStart, ← candidateLaw] at candidateIntegrable
  rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil referenceEnds reference
    referenceStop referenceStart, ← referenceLaw] at referenceIntegrable
  have first : PayoffIntegrable joint (candidateValue ∘ Prod.fst) :=
    (payoffIntegrable_map_iff _ _ _).mp
      (payoffIntegrable_bind_conditionalExpectation _ _ _ candidateIntegrable)
  have second : PayoffIntegrable joint (referenceValue ∘ Prod.snd) :=
    (payoffIntegrable_map_iff _ _ _).mp
      (payoffIntegrable_bind_conditionalExpectation _ _ _ referenceIntegrable)
  have compared : expect joint (candidateValue ∘ Prod.fst) ≤
      expect joint (fun pair => (referenceValue ∘ Prod.snd) pair + (fun _ => slack) pair) := by
    apply expect_mono _ first
      (payoffIntegrable_add second (payoffIntegrable_constant joint slack))
    intro pair member
    have left := candidateBound pair.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨pair, member, rfl⟩)
    have right := referenceBound pair.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨pair, member, rfl⟩)
    exact left.trans ((ordered pair member).trans (add_le_add right le_rfl))
  rw [expect_add second (payoffIntegrable_constant joint slack), expect_constant] at compared
  exact compared

end GameTheory.Protocol.InformationModel
