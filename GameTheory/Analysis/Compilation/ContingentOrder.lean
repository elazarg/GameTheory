module

/-
# A contingent order with two deadlines

A buyer observes a fair binary demand signal before placing a binary order.
Matching demand earns two units. A mismatch earns one and rejection pays zero.
Direct orders always succeed. The desk fills prompt orders immediately, reviews
late submissions by a fair coin, and rejects a missed order.

The delivery record tracks the phase alone. Both signals share the same
timing keys, so the arrival argument must preserve their relative weights.
The order itself may depend on demand. Even a rejected order has a full
history, which distinguishes a failed review from a missed deadline.

* `laws` and `stakes` verify the delivery hypotheses on these two protocols.
* `lift_equilibrium` transports each source assessment in sequential
  equilibrium, preserving the joint law of demand and the filled order.
* `desk_equilibrium` derives existence with an explicit receipt law.
* `late_loss` computes the rejection probability after deferral and submission.
-/

public import GameTheory.Analysis.Protocol.SequentialExistence
public import GameTheory.Analysis.Compilation.Delivery
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

noncomputable section

namespace GameTheory.Analysis.Compilation.ContingentOrder

open GameTheory GameTheory.Math.Probability GameTheory.Protocol
open GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
open scoped ENNReal

/-- A buyer observes demand before choosing one of two orders. -/
inductive Ticket where
  /-- Demand has yet to be drawn. -/
  | draw
  /-- The buyer knows `demand` and must choose an order. -/
  | choose (demand : Bool)
  /-- The filled `order` is paired with the observed `demand`. -/
  | bought (demand order : Bool)
  deriving DecidableEq, Fintype

/-- The buyer moves exactly when demand is known and the order is still open. -/
def Ticket.active : Ticket → Bool
  | .choose _ => true
  | _ => false

/-- A filled order ends the direct game. -/
def Ticket.done : Ticket → Bool
  | .bought _ _ => true
  | _ => false

/-- Demand is uniform. A legal order then determines the terminal ticket. -/
def Ticket.step : Ticket → Option Bool → PMF Ticket
  | .draw, _ => (uniformLaw Bool).map .choose
  | .choose t, some b => PMF.pure (.bought t b)
  | s, _ => PMF.pure s

/-- An order placed directly always succeeds. -/
@[reducible]
def direct : ExecutionProtocol Unit where
  State := Ticket
  Action _ := Bool
  init := .draw
  active s _ := s.active
  available _ _ := Set.univ
  terminal s := s.done
  step s j := s.step (j.1 ())
  progress s _ := by
    refine ⟨fun _ => if s.active then some true else none, ?_⟩
    intro i
    cases s <;> simp [Ticket.active]

/-- The desk accepts an early submission immediately. A last-minute submission
goes to review. A missed deadline leads to rejection without review. -/
inductive Stage where
  /-- Demand has yet to be drawn. -/
  | draw
  /-- The buyer observes `demand` and can secure a guaranteed fill. -/
  | early (demand : Bool)
  /-- After deferring, the buyer can still submit for review. -/
  | last (demand : Bool)
  /-- The buyer missed both deadlines and awaits rejection. -/
  | expired (demand : Bool)
  /-- The desk reviews a late `order` under the observed `demand`. -/
  | review (demand order : Bool)
  /-- An early submission fills immediately. -/
  | instant (demand order : Bool)
  /-- The late `order` passed review. -/
  | accepted (demand order : Bool)
  /-- The optional `order` distinguishes a failed review from a missed deadline. -/
  | rejected (demand : Bool) (order : Option Bool)
  deriving DecidableEq, Fintype

/-- The buyer acts only at the early deadline and the last call. -/
def Stage.active : Stage → Bool
  | .early _ | .last _ => true
  | _ => false

/-- Both successful fills and final rejections end play. -/
def Stage.done : Stage → Bool
  | .instant _ _ | .accepted _ _ | .rejected _ _ => true
  | _ => false

/-- The outcome of reviewing order `b` under demand `t`, given the acceptance bit. -/
def reviewResult (t b : Bool) (accept : Bool) : Stage :=
  if accept then .accepted t b else .rejected t (some b)

/-- The desk draws demand and reviews late orders by fair coin tosses.
At a deadline, `some none` denotes silence and `some (some b)` submits `b`. -/
def Stage.step : Stage → Option (Option Bool) → PMF Stage
  | .draw, _ => (uniformLaw Bool).map .early
  | .early t, some (some b) => PMF.pure (.instant t b)
  | .early t, some none => PMF.pure (.last t)
  | .last t, some (some b) => PMF.pure (.review t b)
  | .last t, some none => PMF.pure (.expired t)
  | .expired t, _ => PMF.pure (.rejected t none)
  | .review t b, _ => (uniformLaw Bool).map (reviewResult t b)
  | s, _ => PMF.pure s

/-- At either deadline the buyer may submit an order or keep silent. -/
@[reducible]
def desk : ExecutionProtocol Unit where
  State := Stage
  Action _ := Option Bool
  init := .draw
  active s _ := s.active
  available _ _ := Set.univ
  terminal s := s.done
  step s j := s.step (j.1 ())
  progress s _ := by
    refine ⟨fun _ => if s.active then some none else none, ?_⟩
    intro i
    cases s <;> simp [Stage.active]

private def Ticket.parent : Ticket → Option (Ticket × Option Bool)
  | .draw => none
  | .choose _ => some (.draw, none)
  | .bought t b => some (.choose t, some b)

private def Stage.parent : Stage → Option (Stage × Option (Option Bool))
  | .draw => none
  | .early _ => some (.draw, none)
  | .last t => some (.early t, some none)
  | .expired t => some (.last t, some none)
  | .review t b => some (.last t, some (some b))
  | .instant t b => some (.early t, some (some b))
  | .accepted t b | .rejected t (some b) => some (.review t b, none)
  | .rejected t none => some (.expired t, none)

private theorem Ticket.parent_step {s y : Ticket} {j : Unit → Option Bool}
    (legal : direct.Legal s j) (next : y ∈ (direct.step s ⟨j, legal⟩).support) :
    y.parent = some (s, j ()) := by
  have ok := legal.2 ()
  have live := legal.1
  change y ∈ (s.step (j ())).support at next
  cases s <;> cases hj : j () <;>
    simp [direct, Ticket.step, Ticket.done, Ticket.active, hj] at ok live next
  · rcases next with rfl | rfl <;> rfl
  · subst y
    rfl

private theorem Stage.parent_step {s y : Stage} {j : Unit → Option (Option Bool)}
    (legal : desk.Legal s j) (next : y ∈ (desk.step s ⟨j, legal⟩).support) :
    y.parent = some (s, j ()) := by
  have ok := legal.2 ()
  have live := legal.1
  change y ∈ (s.step (j ())).support at next
  cases s <;> rcases hj : j () with _ | (_ | _) <;>
    simp [desk, Stage.step, Stage.done, Stage.active, hj] at ok live next
  · rcases next with rfl | rfl <;> rfl
  all_goals first | (subst y; rfl) | (rcases next with rfl | rfl <;> rfl)

private theorem tree_of_parent {E : ExecutionProtocol Unit}
    (parent : E.State → Option (E.State × Option (E.Action ())))
    (root : parent E.init = none)
    (step : ∀ {s y : E.State} {j : ∀ i, Option (E.Action i)} (legal : E.Legal s j),
      y ∈ (E.step s ⟨j, legal⟩).support → parent y = some (s, j ())) :
    E.IsTreeShaped := by
  apply isTreeShaped_of_predecessor_unique
  · intro s j legal next
    have impossible := root.symm.trans (step legal next)
    cases impossible
  · intro y s s' j j' l l' m m'
    obtain ⟨hs, hj⟩ := Prod.mk.inj (Option.some.inj ((step l m).symm.trans (step l' m')))
    exact ⟨hs, funext fun i => by cases i; exact hj⟩

theorem direct_tree : direct.IsTreeShaped :=
  tree_of_parent Ticket.parent rfl Ticket.parent_step

theorem desk_tree : desk.IsTreeShaped :=
  tree_of_parent Stage.parent rfl Stage.parent_step

instance : Fintype direct.History := historyFintype direct_tree
instance : Fintype desk.History := historyFintype desk_tree

/-- The public signal reveals the state. The private signal is constant. -/
def signals (E : ExecutionProtocol Unit) : InfoSignals E where
  PublicSignal := E.State
  PrivateSignal _ := Unit
  initialPublic := E.init
  initialPrivate _ := ()
  publicSignal e := e.target
  privateSignal _ _ := ()
  InfoState _ := E.State
  initInfo _ _ s := s
  pushInfo _ _ _ _ s := s

private theorem info_eq (E : ExecutionProtocol Unit) (i : Unit) {s : E.State} (t : E.Trace s) :
    (signals E).infoOf i t = s := by cases t <;> rfl

/-- Both the demand and the status of the order are observable. -/
@[reducible]
def observed (E : ExecutionProtocol Unit) : InformationModel E where
  toInfoSignals := signals E
  menu i s := {a | LegalOption E s i a}
  menu_adequate := by
    intro i s t a
    rw [info_eq]
    exact Iff.rfl

theorem remember {E : ExecutionProtocol Unit} (tree : E.IsTreeShaped) :
    (observed E).DecisionRecall := by
  apply decisionRecall_of_perfectRecall
  intro i s t a b h
  rw [info_eq, info_eq] at h
  subst t
  have eq := (tree s).elim a b
  subst b
  rfl


private def demandHistory (t : Bool) : direct.History :=
  direct.initHistory.extend (joint := direct.noop) (target := Ticket.choose t)
    ⟨by decide, fun _ => by exact Bool.false_ne_true⟩
    (by
      change Ticket.choose t ∈ ((uniformLaw Bool).map Ticket.choose).support
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t, mem_support_uniformLaw t, rfl⟩)

/-- The unique path to a given ticket. -/
def ticketHistory : Ticket → direct.History
  | .draw => direct.initHistory
  | .choose t => demandHistory t
  | .bought t b =>
    (demandHistory t).extend (joint := fun _ => some b) (target := Ticket.bought t b)
      ⟨Bool.false_ne_true, fun _ => ⟨rfl, Set.mem_univ _⟩⟩
      (by
        change Ticket.bought t b ∈ (PMF.pure (Ticket.bought t b)).support
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)

@[simp] theorem ticketHistory_state (s : Ticket) : (ticketHistory s).state = s :=
  by cases s <;> rfl

@[simp] theorem ticketHistory_eta (x : direct.History) : ticketHistory x.state = x := by
  apply (historyEquivReachableState direct_tree).injective
  exact Subtype.ext (ticketHistory_state x.state)

/-! ## The phase record and the possible passages -/

/-- The record does not reveal the demand or the chosen order. -/
inductive Phase where
  | draw | early | last | expired | review | settled
  deriving DecidableEq, Fintype

/-- A phase constrains how far the direct game has progressed, independently of demand. -/
def Phase.fits : Phase → Ticket → Prop
  | .draw, .draw => True
  | .early, .choose _ | .last, .choose _ | .expired, .choose _ => True
  | .review, .bought _ _ | .settled, .bought _ _ => True
  | _, _ => False

/-- A regular stage gives a direct history and phase. Rejection ends the correspondence. -/
def Stage.place : Stage → Option (direct.History × Phase)
  | .draw => some (ticketHistory .draw, .draw)
  | .early t => some (ticketHistory (.choose t), .early)
  | .last t => some (ticketHistory (.choose t), .last)
  | .expired t => some (ticketHistory (.choose t), .expired)
  | .review t b => some (ticketHistory (.bought t b), .review)
  | .instant t b | .accepted t b => some (ticketHistory (.bought t b), .settled)
  | .rejected _ _ => none

/-- The buyer has the turn at each opportunity to submit. -/
def Phase.turn : Phase → Option Unit
  | .early | .last => some ()
  | _ => none

/-- After the first deadline passes in silence, the buyer bears the risk of failure. -/
def Phase.late : Phase → Option Unit
  | .last | .expired | .review => some ()
  | _ => none

/-- The keys of missed opportunities for the pending choice, most recent first. -/
def Phase.waited : Phase → List Bool
  | .last => [false]
  | .expired => [true, false]
  | _ => []

/-- A successful review settles the existing ticket. A failed review ends delivery. -/
def reviewPassage (accept : Bool) : Passage direct Phase :=
  if accept then .stays (fun _ => .settled) else .fails

/-- Automatic transitions draw demand, resolve review, or reject a missed order. -/
def Phase.passage : Phase → PMF (Passage direct Phase)
  | .draw => PMF.pure (.moves fun _ => .early)
  | .review => (uniformLaw Bool).map reviewPassage
  | _ => PMF.pure .fails

/-- Silence at a deadline leads to the last call or to expiration. -/
def Phase.kept : Phase → Phase
  | .early => .last
  | _ => .expired

/-- An early order settles immediately. A last-minute order goes to review. -/
def Phase.sent : Phase → Phase
  | .early => .settled
  | _ => .review

/-- At either deadline the direct decision depends on the same demand signal. -/
def Stage.view : Stage → Ticket
  | .early t | .last t => .choose t
  | _ => .draw

/-- The timing key distinguishes the last call from the early deadline for either demand. -/
def Stage.key : Stage → Bool
  | .last _ => true
  | _ => false

/-- The desk choice for an optional order. At a deadline `none` means silence. -/
def submit (i : Unit) (s : Stage) (b : Option Bool) : (observed desk).Choice i s :=
  ⟨if s.active then some b else none, by
    change LegalOption desk s i _
    cases s <;> simp [desk, LegalOption, Stage.active]⟩

/-- A delivery with no omission in the underlying game. `false` is the key of
the guaranteed deadline and `true` the key of the last chance. -/
@[reducible]
def orderDesk : Delivery (observed direct) (observed desk) where
  toOutline := Outline.complete (observed direct)
  Record := Phase
  Key := Bool
  Way := Unit
  place h := Stage.place h.state
  Fits x d := d.fits x.state
  turn := Phase.turn
  late := Phase.late
  waited := Phase.waited
  passage := Phase.passage
  kept d _ := d.kept
  sent d _ _ := d.sent
  keyOf d := d == .last
  before k := if k then [false] else []
  prompt k := if k then none else some ()
  key _ := Stage.key
  view _ := Stage.view
  omission _ _ := none
  play i s _ choice := submit i s choice.1
  silence i s := submit i s none

private theorem info_state (E : ExecutionProtocol Unit) (i : Unit) (h : E.History) :
    (observed E).infoOf i h.trace = h.state := info_eq E i h.trace

private theorem fit {h : desk.History} {x : direct.History} {d : Phase}
    (placed : orderDesk.place h = some (x, d)) : orderDesk.Fits x d := by
  change Stage.place h.state = _ at placed
  cases hs : h.state <;> simp [hs, Stage.place] at placed <;>
    obtain ⟨rfl, rfl⟩ := placed <;> exact True.intro

private theorem done_iff {h : desk.History} {x : direct.History} {d : Phase}
    (placed : orderDesk.place h = some (x, d)) : desk.terminal h.state ↔ d = .settled := by
  change Stage.place h.state = _ at placed
  change Stage.done h.state ↔ _
  cases hs : h.state <;> simp [hs, Stage.place] at placed <;>
    obtain ⟨rfl, rfl⟩ := placed <;> simp [Stage.done]

private theorem rejected_done {h : desk.History} (failed : orderDesk.place h = none) :
    desk.terminal h.state := by
  change Stage.place h.state = _ at failed
  change Stage.done h.state
  cases hs : h.state <;> simp [hs, Stage.place] at failed
  rfl

private theorem acting_cases {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (acting : orderDesk.Acting i h x d) :
    ∃ t, x = ticketHistory (.choose t) ∧
      ((h.state = Stage.early t ∧ d = .early) ∨ (h.state = Stage.last t ∧ d = .last)) := by
  change Stage.place h.state = some (x, d) ∧ Phase.turn d = some i at acting
  cases hs : h.state <;> simp [hs, Stage.place] at acting <;>
    obtain ⟨⟨rfl, rfl⟩, turn⟩ := acting <;> cases turn
  · exact ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩

private theorem active_turn {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (placed : orderDesk.place h = some (x, d)) (active : desk.active h.state i) :
    orderDesk.Acting i h x d := by
  refine ⟨placed, ?_⟩
  change Stage.place h.state = _ at placed
  change Stage.active h.state at active
  cases hs : h.state <;> simp [hs, Stage.active] at active <;>
    simp [hs, Stage.place] at placed <;> obtain ⟨rfl, rfl⟩ := placed <;> rfl


/-- The possible changes of phase. -/
private inductive Event : Phase → Passage direct Phase → Prop
  | draw : Event .draw (.moves fun _ => .early)
  | defer : Event .early (.stays fun _ => .last)
  | instant : Event .early (.moves fun _ => .settled)
  | expire : Event .last (.stays fun _ => .expired)
  | late : Event .last (.moves fun _ => .review)
  | timeout : Event .expired .fails
  | accept : Event .review (.stays fun _ => .settled)
  | reject : Event .review .fails

private theorem event {x : direct.History} {d : Phase} {p : Passage direct Phase}
    (possible : orderDesk.Possible x d p) : Event d p := by
  obtain ⟨⟨h, placed, live⟩, idle | act⟩ := possible
  · obtain ⟨turn, step⟩ := idle
    change d.turn = none at turn
    change p ∈ d.passage.support at step
    have running := mt (done_iff placed).mpr live
    cases d <;> try contradiction
    · simp [Phase.passage] at step
      subst p
      exact .draw
    · simp [Phase.passage] at step
      subst p
      exact .timeout
    · simp [Phase.passage] at step
      rcases step with rfl | rfl
      · exact .reject
      · exact .accept
  · obtain ⟨⟨i, turn⟩, kept | ⟨way, sent⟩⟩ := act
    · subst p
      obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases ⟨placed, turn⟩
      · exact .defer
      · exact .expire
    · subst p
      obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases ⟨placed, turn⟩
      · exact .instant
      · exact .late


private theorem move_previous {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next)) {y : direct.History} (fits : orderDesk.Fits y (next y)) :
    orderDesk.Fits y.prior d ∧ orderDesk.Onward y.prior y := by
  rw [← ticketHistory_eta y] at fits ⊢
  cases step <;> cases hs : y.state <;> rw [hs] at fits <;> try contradiction
  all_goals
    refine ⟨True.intro, ⟨_, ?_, rfl, Outline.complete_settle (observed direct) _⟩⟩
    intro h
    cases h

private theorem recalls {x y y' : direct.History} {d d' : Phase} {p : Passage direct Phase}
    (possible : orderDesk.Possible x d p) (leads : orderDesk.Leads p x y d')
    (fits : orderDesk.Fits y' d') :
    ∃ x' z, orderDesk.Fits x' d ∧ orderDesk.Leads p x' z d' ∧
       orderDesk.spot z = orderDesk.spot y' := by
  have step := event possible
  cases p with
  | fails => exact False.elim leads
  | drops => cases step
  | moves next =>
    obtain ⟨_, rfl⟩ := leads
    have eq : next y = next y' := by cases step <;> rfl
    rw [eq] at fits ⊢
    obtain ⟨prev, onward⟩ := move_previous step fits
    exact ⟨_, y', prev, ⟨onward, rfl⟩, rfl⟩
  | stays next =>
    obtain ⟨_, rfl⟩ := leads
    refine ⟨y', y', ?_, ⟨rfl, ?_⟩, rfl⟩
    · cases step <;> change Phase.fits _ y'.state at fits ⊢ <;>
        cases hs : y'.state <;> rw [hs] at fits <;> exact fits
    · cases step <;> rfl

private theorem advance_eq (x : direct.History) (j : Unit → Option Bool) :
    orderDesk.advance x j = x.follow j := by
  change (x.follow j).map (Outline.complete (observed direct)).settle = _
  rw [show (Outline.complete (observed direct)).settle = id from funext
    (Outline.complete_settle _), PMF.map_id]

/-! ## How a passage transports reach weights -/

section Flow

variable (program : (i : Unit) → (observed direct).BehavioralPolicy i)

private theorem reach_eq (y : direct.History) :
    orderDesk.reach program (orderDesk.spot y) =
      (observed direct).historyReachWeight program y := by
  unfold Delivery.reach
  rw [tsum_eq_single y, Set.indicator_of_mem]
  · exact rfl
  · intro z other
    exact Set.indicator_of_notMem other _

private theorem moving {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next))
    {x : direct.History} (fits : orderDesk.Fits x d) :
    ¬ direct.terminal x.state ∧ (orderDesk.turn d = none → ∀ i, ¬ direct.active x.state i) := by
  change Phase.fits d x.state at fits
  cases step <;> cases hs : x.state <;> rw [hs] at fits <;> try contradiction
  · exact ⟨Bool.false_ne_true, fun _ _ => Bool.false_ne_true⟩
  all_goals exact ⟨Bool.false_ne_true, fun h => by cases h⟩

private theorem flow_map {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next))
    (rest : ℝ≥0∞) {x : direct.History} (fits : orderDesk.Fits x d)
    (y : direct.History) (r : Phase) :
    orderDesk.flow program rest d x (orderDesk.spot y, r) (.moves next) =
      ((observed direct).runBehavioralFrom program 1 x).map
        (fun z => (orderDesk.spot z, next z)) (orderDesk.spot y, r) := by
  obtain ⟨live, idle⟩ := moving step fits
  rw [Delivery.flow]
  cases ht : orderDesk.turn d with
  | none =>
    rw [runBehavioralFrom_one_of_idle _ _ live (idle ht), advance_eq]
    rfl
  | some i =>
    rw [runBehavioralFrom_one_of_active _ _ live (who := i) (fun _ _ => Subsingleton.elim _ _),
      PMF.map_bind, PMF.bind_apply]
    change orderDesk.sending program i x next _ = _
    unfold Delivery.sending
    refine tsum_congr fun c => ?_
    rw [ite_eq_right (by intro h; cases h), advance_eq]

private theorem flow_moves {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next))
    (rest : ℝ≥0∞) {x : direct.History} (fits : orderDesk.Fits x d)
    (y : direct.History) (r : Phase) :
    orderDesk.flow program rest d x (orderDesk.spot y, r) (.moves next) =
      if r = next y then (observed direct).runBehavioralFrom program 1 x y else 0 := by
  rw [flow_map program step rest fits, PMF.map_apply, tsum_eq_single y]
  · simp
  · intro z other
    exact ite_eq_right fun h => other (congrArg Prod.fst h).symm

open Classical in
private theorem weighted_flow {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next))
    (rest : ℝ≥0∞) {x : direct.History} (fits : orderDesk.Fits x d)
    (y : direct.History) :
    (observed direct).historyReachWeight program x *
      orderDesk.flow program rest d x (orderDesk.spot y, next y) (.moves next) =
      if orderDesk.Onward x y then (observed direct).historyReachWeight program y else 0 := by
  rw [flow_moves program step rest fits, ite_eq_left rfl]
  have weight := Outline.historyReachWeight_mul_advance (O := orderDesk.toOutline)
    program (moving step fits).1 id y
  rw [show orderDesk.settle = id from funext (Outline.complete_settle (observed direct)),
    PMF.map_id] at weight
  exact weight

/-- For a moving passage, the signal and order retain their relative reach
weights because each ticket has a unique predecessor. -/
private theorem mixes_move {d : Phase} {next : direct.History → Phase}
    (step : Event d (.moves next))
    (rest : ℝ≥0∞) (r : Phase) :
    ∃ share, ∀ y, orderDesk.Fits y r →
      ∑' x, {x | orderDesk.Fits x d}.indicator (fun x =>
        (observed direct).historyReachWeight program x *
          orderDesk.flow program rest d x (orderDesk.spot y, r) (.moves next)) x =
          orderDesk.reach program (orderDesk.spot y) * share := by
  have constant : ∀ y, next y = next direct.initHistory := by intro y; cases step <;> rfl
  by_cases same : r = next direct.initHistory
  · refine ⟨1, fun y fits => ?_⟩
    rw [same, ← constant y] at fits ⊢
    obtain ⟨prev, onward⟩ := move_previous step fits
    rw [reach_eq, mul_one, tsum_eq_single y.prior, Set.indicator_of_mem prev,
      weighted_flow program step rest prev, ite_eq_left onward]
    intro x other
    by_cases fitX : orderDesk.Fits x d
    · rw [Set.indicator_of_mem fitX, weighted_flow program step rest fitX,
        ite_eq_right (fun h => other (Outline.Onward.unique id id h onward))]
    · exact Set.indicator_of_notMem fitX _
  · refine ⟨0, fun y _ => ?_⟩
    rw [mul_zero]
    refine tsum_eq_zero_iff.mpr fun x => ?_
    by_cases fitX : orderDesk.Fits x d
    · rw [Set.indicator_of_mem fitX, flow_moves program step rest fitX, constant,
        ite_eq_right same, mul_zero]
    · exact Set.indicator_of_notMem fitX _

end Flow

/-! ## Automatic steps, submissions and silence -/

private theorem advance_map {x : direct.History} {j : Unit → Option Bool}
    (legal : direct.Legal x.state j) {α : Type} (read : direct.History → α) :
    (orderDesk.advance x j).map read =
      (Ticket.step x.state (j ())).map (read ∘ ticketHistory) := by
  rw [advance_eq]
  apply x.follow_map_eq legal
  intro s mem
  exact congrArg read (ticketHistory_eta (x.extend legal mem)).symm

private theorem desk_action {h : desk.History} {s : Stage} (hs : h.state = s)
    (live : s.done = false) (active : s.active) (b : Option Bool) :
    (h.follow (desk.singletonJoint () (some b))).map orderDesk.place =
      (s.step (some b)).map Stage.place := by
  have ok : desk.Legal h.state (desk.singletonJoint () (some b)) := by
    rw [hs]
    exact ⟨by change s.done ≠ true; simp [live],
      fun i => by cases i; exact ⟨active, Set.mem_univ _⟩⟩
  rw [h.follow_map_eq ok orderDesk.place Stage.place (by intros; rfl)]
  change (Stage.step h.state (some b)).map Stage.place = _
  rw [hs]

private theorem submit_order {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (acting : orderDesk.Acting i h x d) :
    ∀ way choice, orderDesk.omission i (orderDesk.view i ((observed desk).infoOf i h.trace)) ≠
      some choice →
      (h.follow (desk.singletonJoint i
        (orderDesk.play i ((observed desk).infoOf i h.trace) way choice).1)).map orderDesk.place =
      (orderDesk.advance x (direct.singletonJoint i choice.1)).map fun y =>
        some (y, orderDesk.sent d way y) := by
  cases i
  rw [info_state]
  obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting
  all_goals
    rw [hs]
    intro w c _
    obtain ⟨v, legal⟩ := c
    change LegalOption direct (Ticket.choose t) () v at legal
    cases v with
    | none => exact (legal rfl).elim
    | some b =>
      have ok : direct.Legal (ticketHistory (.choose t)).state
          (direct.singletonJoint () (some b)) :=
        ⟨Bool.false_ne_true, fun i => by cases i; exact ⟨rfl, Set.mem_univ _⟩⟩
      rw [advance_map ok]
      refine (desk_action hs rfl rfl (some b)).trans ?_
      simp only [Stage.step, ticketHistory_state, singletonJoint_self, Ticket.step, PMF.pure_map]
      rfl

private theorem silent_order {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (acting : orderDesk.Acting i h x d) :
    (h.follow (desk.singletonJoint i
      (orderDesk.silence i ((observed desk).infoOf i h.trace)).1)).map orderDesk.place =
      PMF.pure (some (x, orderDesk.kept d x)) := by
  cases i
  rw [info_state]
  obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting
  all_goals
    rw [hs]
    exact (desk_action hs rfl rfl none).trans (PMF.pure_map _ _)


private theorem passes {h : desk.History} {x : direct.History} {d : Phase}
    (placed : orderDesk.place h = some (x, d)) (live : ¬ desk.terminal h.state)
    (turn : orderDesk.turn d = none)
    (profile : (i : Unit) → (observed desk).BehavioralPolicy i) :
    ((observed desk).runBehavioralFrom profile 1 h).map orderDesk.place =
      (orderDesk.passage d).bind fun p => p.arrive x (orderDesk.advance x direct.noop) := by
  have idle : ∀ i, ¬ desk.active h.state i := by
    intro i active
    have impossible := turn.symm.trans (active_turn placed active).2
    cases impossible
  rw [runBehavioralFrom_one_of_idle _ _ live idle,
    h.follow_map_eq (desk.noop_isLegal live idle) orderDesk.place Stage.place (by intros; rfl)]
  change (Stage.step h.state none).map Stage.place =
    d.passage.bind fun p => p.arrive x (orderDesk.advance x direct.noop)
  change Stage.place h.state = _ at placed
  change ¬ Stage.done h.state at live
  change d.turn = none at turn
  cases hs : h.state <;> simp [hs, Stage.done] at live <;>
    simp [hs, Stage.place] at placed <;> obtain ⟨rfl, rfl⟩ := placed <;> try contradiction
  · have ok : direct.Legal (ticketHistory .draw).state direct.noop :=
      ⟨Bool.false_ne_true, fun _ => Bool.false_ne_true⟩
    simp only [Stage.step, Phase.passage, PMF.pure_bind, Passage.arrive, advance_map ok,
      ticketHistory_state, noop, Ticket.step, PMF.map_comp]
    rfl
  · simp only [Stage.step, Phase.passage, PMF.pure_bind, Passage.arrive, PMF.pure_map]
    rfl
  · rw [Stage.step, Phase.passage, PMF.map_comp, PMF.bind_map]
    unfold PMF.map
    apply congrArg (PMF.bind (uniformLaw Bool))
    funext a
    cases a <;> rfl

private theorem no_strays {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (acting : orderDesk.Acting i h x d) :
    ∀ c, ¬ orderDesk.Stray i ((observed desk).infoOf i h.trace) c := by
  have own : orderDesk.Own i ((observed desk).infoOf i h.trace) := ⟨h, x, d, acting, rfl⟩
  rw [info_state] at own ⊢
  obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting
  all_goals
    rw [hs] at own ⊢
    rintro ⟨_ | (_ | b), legal⟩ ⟨notSilent, notSent⟩
    · exact legal rfl
    · exact notSilent rfl
    · exact notSent own () ⟨some b, ⟨rfl, Set.mem_univ _⟩⟩ (by intro h; cases h) rfl

/-! ## The delivery laws -/

private theorem acting_live {i : Unit} {h : desk.History} {x : direct.History} {d : Phase}
    (acting : orderDesk.Acting i h x d) :
    ¬ desk.terminal h.state ∧ desk.active h.state i ∧
      ¬ direct.terminal x.state ∧ direct.active x.state i := by
  obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting <;>
    rw [hs] <;> exact ⟨Bool.false_ne_true, rfl, Bool.false_ne_true, rfl⟩

/-- The desk implements the direct game through the phase record. -/
theorem laws : orderDesk.Laws where
  alone := fun _ _ => Subsingleton.elim _ _
  alone' := fun _ _ => Subsingleton.elim _ _
  start := by
    refine ⟨.draw, rfl, rfl, rfl, ?_⟩
    intro x fits
    rw [← ticketHistory_eta x] at fits ⊢
    cases hs : x.state <;> rw [hs] at fits <;> first | rfl | contradiction
  rests := fun _ => id
  fits := fit
  fits_spot := by
    intro x y d same fits
    change x = y at same
    rw [← same]
    exact fits
  recalls := recalls
  even := by
    intro x d p _
    cases p with
    | fails => exact True.intro
    | moves next | stays next => exact fun same => congrArg next same
    | drops back next =>
      intro u v _ _ same
      exact ⟨congrArg back same, congrArg (next ∘ back) same⟩
  closed := by
    rintro ⟨s, trace⟩ failed
    cases trace with
    | start => exact failed
    | extend _ _ legal _ => exact False.elim (legal.1 (rejected_done failed))
  over := by
    intro h h' x x' d first second
    exact (done_iff second).mpr ∘ (done_iff first).mp
  finished := by
    intro h x d placed over
    have eq := (done_iff placed).mp over
    subst d
    have fits := fit placed
    change Phase.settled.fits x.state at fits
    refine ⟨?_, rfl⟩
    cases hs : x.state <;> rw [hs] at fits <;> first | rfl | contradiction
  passes := fun placed live idle profile _ => passes placed live idle profile
  chance := by
    intro x d next idle possible
    obtain ⟨h, placed, _⟩ := possible.1
    obtain ⟨live, inactive⟩ := moving (event possible) (fit placed)
    exact ⟨live, inactive idle⟩
  acting := acting_live
  view_eq := by
    intro i h x d acting
    rw [info_state, info_state]
    obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting <;> rw [hs] <;> rfl
  key_eq := by
    intro i h x d acting
    rw [info_state]
    obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases acting <;> rw [hs] <;> rfl
  visible := by
    rintro h x d later final n i _ _ _ failed reached ⟨h', x', d', acting, same⟩
    have done := rejected_done failed
    rw [reached.eq_of_terminal done, info_state, info_state] at same
    change h'.state = later.state at same
    apply (acting_live acting).1
    rw [same]
    exact done
  aware := by
    intro i h x d h' x' d' acting placed same
    rw [info_state, info_state] at same
    change h'.state = h.state at same
    have active : desk.active h'.state i := by
      rw [same]
      exact (acting_live acting).2.1
    exact (active_turn placed active).2
  tells := by
    intro i h x d h' x' d' first second same key
    rw [info_state, info_state] at same ⊢
    obtain ⟨t, rfl, (⟨hs, rfl⟩ | ⟨hs, rfl⟩)⟩ := acting_cases first <;>
      obtain ⟨u, rfl, (⟨hu, rfl⟩ | ⟨hu, rfl⟩)⟩ := acting_cases second <;> try contradiction
    all_goals
      simp only [ticketHistory_state] at same
      rw [hu, hs, Ticket.choose.inj same]
  owner := fun _ _ _ => Subsingleton.elim _ _
  knows := by
    intro i h x d h' x' d' y first second _ same
    rw [info_state, info_state] at same
    change Phase.fits d' y.state
    rw [same]
    obtain ⟨t, rfl, _⟩ := acting_cases first
    obtain ⟨u, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases second <;> exact True.intro
  plays := submit_order
  silent := silent_order
  strays := by
    intro i h x d placed _ active choice stray
    exact False.elim (no_strays (active_turn placed active) choice stray)
  fails := by
    intro x d possible
    cases event possible <;> exact ⟨⟨(), rfl⟩, fun _ _ => rfl⟩
  drops := by intro x d back next possible; cases event possible
  punctual := by
    intro x d p y d' i possible leads late
    cases event possible <;> try contradiction
    all_goals
      obtain ⟨_, rfl⟩ := leads
      first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  waits := fun _ _ => Subsingleton.elim _ _
  steady := by
    intro x x' d p y y' r r' possible _ one two
    cases event possible <;> try contradiction
    all_goals exact Or.inl (one.2.trans two.2.symm)
  arrives := by
    intro i h x d way y acting prompt _
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting <;> first | rfl | contradiction
  overdue := by
    intro i h x d acting later
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting <;> first | rfl | contradiction
  before_eq := by
    intro i h x d acting
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting <;> rfl
  first := by
    intro i h x d way acting prompt
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting <;> first | rfl | contradiction
  began := by
    intro i h x d acting later
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting
    · contradiction
    · exact ⟨false, List.mem_singleton_self _, rfl⟩
  waited_kept := by
    intro i h x d acting
    obtain ⟨t, _, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ := acting_cases acting <;> rfl
  waited_stays := by
    intro x d next idle possible
    cases event possible <;> first | rfl | contradiction
  waited_moves := by
    intro x d next y possible _
    cases event possible <;> rfl
  waited_drops := by intro x d back next possible; cases event possible
  waiting := by
    intro h x d placed waited
    have fits := fit placed
    change Phase.fits d x.state at fits
    cases d <;> try contradiction
    all_goals
      cases hs : x.state <;> rw [hs] at fits <;> try contradiction
      exact ⟨(), rfl, Bool.false_ne_true, rfl⟩
  dropped := by intro i x d back next possible; cases event possible
  mixes := by
    intro program _ x d p possible _ moving rest _ _ r
    cases p with
    | moves next => exact mixes_move program (event possible) rest r
    | drops => cases event possible
    | stays next => exact False.elim (moving next rfl)
    | fails =>
      refine ⟨0, fun y _ => ?_⟩
      simp [Delivery.flow]

/-! ## Receipts, payoffs and equilibrium transport -/

/-- A receipt records both demand and the order filled. No receipt is
issued for a rejected order. -/
abbrev Receipt := Option (Bool × Bool)

/-- The demand and filled order at the end of a direct history. -/
def directReceipt (x : direct.History) : Receipt :=
  match x.state with
  | Ticket.bought t b => some (t, b)
  | _ => none

/-- An immediate fill or a successful review yields a receipt. -/
def Stage.receipt : Stage → Receipt
  | .instant t b | .accepted t b => some (t, b)
  | _ => none

/-- The observable receipt of a desk history, including the possibility of no fill. -/
def deskReceipt (h : desk.History) : Receipt := Stage.receipt h.state

private theorem receipt_agrees {h : desk.History} {x : direct.History} {d : Phase}
    (placed : orderDesk.place h = some (x, d)) (done : desk.terminal h.state) :
    deskReceipt h = directReceipt x := by
  change Stage.place h.state = _ at placed
  change Stage.done h.state at done
  unfold deskReceipt
  cases hs : h.state <;> simp [hs, Stage.done] at done <;>
    simp [hs, Stage.place] at placed <;> obtain ⟨rfl, rfl⟩ := placed <;> rfl

/-- Filling an order earns one unit, plus one more for matching demand. -/
def benefit : Receipt → ℝ
  | some (t, b) => if t = b then 2 else 1
  | none => 0

/-- The buyer receives the benefit of the direct order. -/
def directPayoff (_ : Unit) (x : direct.History) : ℝ := benefit (directReceipt x)

/-- The buyer earns the benefit of a filled order and zero on rejection. -/
def deskPayoff (_ : Unit) (h : desk.History) : ℝ := benefit (deskReceipt h)

/-- Regular receipts pay the direct benefit. All rejections pay zero. -/
theorem stakes : orderDesk.Stakes directPayoff deskPayoff (fun _ => 0) where
  pays := fun placed done => congrArg benefit (receipt_agrees placed done)
  spot := by
    intro i x y eq _
    change x = y at eq
    exact congrArg (directPayoff i) eq
  below := by
    intro _ i x _
    unfold directPayoff
    cases directReceipt x with
    | none => exact le_rfl
    | some p =>
      obtain ⟨t, b⟩ := p
      change 0 ≤ (if t = b then (2 : ℝ) else 1)
      split <;> norm_num
  omits := by intro i x c _ omits; cases omits
  drops := by intro i x d back next possible; cases event possible
  forfeits := by
    intro i h x d later _ _ _ failed _ n final reached _
    rw [reached.eq_of_terminal (rejected_done failed)]
    change Stage.place later.state = _ at failed
    unfold deskPayoff deskReceipt
    cases hs : later.state <;> simp [hs, Stage.place] at failed
    rfl
  idles := by
    intro i h x d placed _ active idle
    cases idle.symm.trans (active_turn placed active).2

/-- A sequential equilibrium of the direct game lifts to the order desk.
The assessment follows the source, including beliefs after a deferral.
The entire distribution of receipts is preserved. -/
theorem lift_equilibrium {source : (observed direct).BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium
      (remember direct_tree).decisionInformationAntichain
      direct.wellFoundedHistories_of_fintype directPayoff) :
    ∃ (target : (observed desk).BehavioralAssessment)
      (lottery : Bool → PMF (Option Unit)) (hidden : Bool → PMF Phase),
      orderDesk.Follows laws source target lottery hidden ∧
      target.IsSequentialEquilibrium (remember desk_tree).decisionInformationAntichain
        desk.wellFoundedHistories_of_fintype deskPayoff ∧
      ((observed desk).runBehavioralTerminalFrom desk.wellFoundedHistories_of_fintype
        target.strategy desk.initHistory).map deskReceipt =
      ((observed direct).runBehavioralTerminalFrom direct.wellFoundedHistories_of_fintype
        source.strategy direct.initHistory).map directReceipt := by
  obtain ⟨target, ⟨lottery, hidden, follows⟩, same, optimal⟩ :=
    laws.preserves stakes (remember direct_tree) (remember desk_tree)
      direct.wellFoundedHistories_of_fintype desk.wellFoundedHistories_of_fintype
      (PMF.pure ∘ directReceipt) (PMF.pure ∘ deskReceipt)
      (fun placed over => congrArg PMF.pure (receipt_agrees placed over)) source equilibrium
  exact ⟨target, lottery, hidden, follows, optimal, same⟩

/-- The direct game has a sequential equilibrium. -/
theorem direct_equilibrium :
    ∃ source : (observed direct).BehavioralAssessment,
      source.IsSequentialEquilibrium (remember direct_tree).decisionInformationAntichain
        direct.wellFoundedHistories_of_fintype directPayoff := by
  apply (observed direct).exists_sequentialEquilibrium (remember direct_tree) _
  intro i s
  change Ticket at s
  exact ⟨if s.active then some true else none, by
    change LegalOption direct s i _
    cases s <;> simp [direct, LegalOption, Ticket.active]⟩

/-! ## Solving the direct game and computing the delivered law -/

private theorem direct_follow {x : direct.History} {j : Unit → Option Bool}
    (legal : direct.Legal x.state j) :
    x.follow j = (Ticket.step x.state (j ())).map ticketHistory := by
  have move := advance_map legal id
  rw [advance_eq, PMF.map_id, Function.id_comp] at move
  exact move

/-- The direct decision site after observing demand `t`. -/
def site (t : Bool) : (observed direct).InformationSite () :=
  ⟨Ticket.choose t, ⟨⟨ticketHistory (.choose t), rfl⟩, Bool.false_ne_true, t,
    ⟨rfl, Set.mem_univ _⟩⟩⟩

/-- Choosing order `b` at the direct decision site for demand `t`. -/
def buy (t b : Bool) : (observed direct).Choice () (site t).1 :=
  ⟨some b, ⟨rfl, Set.mem_univ _⟩⟩

private theorem buy_cases {t : Bool} (c : (observed direct).Choice () (site t).1) :
    ∃ b, c = buy t b := by
  obtain ⟨v, legal⟩ := c
  change LegalOption direct (Ticket.choose t) () v at legal
  cases v with
  | none => exact (legal rfl).elim
  | some b => exact ⟨b, rfl⟩

private theorem buy_follow (t b : Bool) :
    (ticketHistory (.choose t)).follow (direct.singletonJoint () (buy t b).1) =
      PMF.pure (ticketHistory (.bought t b)) := by
  have ok : direct.Legal (ticketHistory (.choose t)).state
      (direct.singletonJoint () (buy t b).1) :=
    ⟨Bool.false_ne_true, fun i => by cases i; exact ⟨rfl, Set.mem_univ _⟩⟩
  rw [direct_follow ok]
  exact PMF.pure_map _ _

private theorem signal_identifies {t : Bool}
    (x : (observed direct).InformationHistory () (site t).1) :
    x.1 = ticketHistory (.choose t) := by
  have atSignal := x.2
  rw [info_state] at atSignal
  exact (ticketHistory_eta _).symm.trans (congrArg ticketHistory atSignal)

open Classical in
private theorem value_buy (source : (observed direct).BehavioralAssessment) (t b : Bool) :
    source.onceValue direct.wellFoundedHistories_of_fintype (directPayoff ()) (site t)
      (PMF.pure (buy t b)) = if t = b then 2 else 1 := by
  have running : ∀ h ∈ (source.belief () (site t)).support, ¬ direct.terminal h.1.state := by
    intro h _
    rw [signal_identifies h]
    exact Bool.false_ne_true
  rw [source.onceValue_eq (remember direct_tree) _ _ laws.alone _ running]
  trans expect (source.belief () (site t)) (fun _ => if t = b then 2 else 1)
  · refine expect_congr_on_support (fun h _ => ?_)
    rw [signal_identifies h, PMF.pure_bind, buy_follow, PMF.pure_bind,
      runBehavioralTerminalFrom, direct.randomizedBackwardLaw_of_terminal
        (history := ticketHistory (.bought t b)) rfl, expect_pure]
    rfl
  · exact expect_constant _ _

open Classical in
/-- The buyer matches demand with certainty at either signal. -/
theorem matches_demand {source : (observed direct).BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium
      (remember direct_tree).decisionInformationAntichain
      direct.wellFoundedHistories_of_fintype directPayoff) (t : Bool) :
    source.strategy () (site t).1 = PMF.pure (buy t t) := by
  let law := source.strategy () (site t).1
  let value := source.onceValue direct.wellFoundedHistories_of_fintype (directPayoff ()) (site t)
  have optimal := ((source.isSequentialEquilibrium_iff_locallyOptimal (observed direct)
    (remember direct_tree) _ _).mp equilibrium).2 () (site t) (PMF.pure (buy t t))
  have gain : value (PMF.pure (buy t t)) ≤ value law := by
    dsimp only [value, law, BehavioralAssessment.onceValue]
    rw [BehavioralPolicy.withLaw_eq_self]
    exact optimal
  have lottery : value law = expect law (fun c => value (PMF.pure c)) := by
    have eq := source.onceValue_bind (remember direct_tree).actsOnceWhereItMatters
      direct.wellFoundedHistories_of_fintype (directPayoff ()) (site t) law PMF.pure
    rw [PMF.bind_pure] at eq
    exact eq
  rw [lottery] at gain
  apply pmf_eq_pure_of_support_subset_singleton
  intro c member
  obtain ⟨b, rfl⟩ := buy_cases c
  by_cases h : t = b
  · subst b
    exact rfl
  have upper : ∀ c ∈ law.support, value (PMF.pure c) ≤ value (PMF.pure (buy t t)) := by
    intro c _
    obtain ⟨b, rfl⟩ := buy_cases c
    dsimp only [value]
    rw [value_buy, value_buy, ite_eq_left rfl]
    split <;> norm_num
  have strict : value (PMF.pure (buy t b)) < value (PMF.pure (buy t t)) := by
    dsimp only [value]
    rw [value_buy, value_buy, ite_eq_left rfl, ite_eq_right h]
    norm_num
  have improvement := expect_lt_of_mem_support (payoffIntegrable_of_finite law _)
    (payoffIntegrable_constant law (value (PMF.pure (buy t t)))) upper _ member strict
  rw [expect_constant] at improvement
  exact False.elim (not_lt_of_ge gain improvement)


private theorem conditional_order {source : (observed direct).BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium
      (remember direct_tree).decisionInformationAntichain
      direct.wellFoundedHistories_of_fintype directPayoff) (t : Bool) :
    (observed direct).runBehavioralTerminalFrom direct.wellFoundedHistories_of_fintype
        source.strategy (ticketHistory (.choose t)) = PMF.pure (ticketHistory (.bought t t)) := by
  have running : ¬ direct.terminal (ticketHistory (.choose t)).state := Bool.false_ne_true
  rw [runBehavioralTerminalFrom_eq_bind_runBehavioralFrom _ _ _ 1,
    runBehavioralFrom_one_of_active _ _ running (who := ()) (fun _ _ => Subsingleton.elim _ _)]
  change ((source.strategy () (site t).1).bind fun c =>
    (ticketHistory (.choose t)).follow (direct.singletonJoint () c.1)).bind _ = _
  rw [matches_demand equilibrium, PMF.pure_bind, buy_follow, PMF.pure_bind,
    runBehavioralTerminalFrom, direct.randomizedBackwardLaw_of_terminal
      (history := ticketHistory (.bought t t)) rfl]

/-- Every direct equilibrium fills the matching order at each signal. -/
theorem direct_receipt_law {source : (observed direct).BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium
      (remember direct_tree).decisionInformationAntichain
      direct.wellFoundedHistories_of_fintype directPayoff) :
    ((observed direct).runBehavioralTerminalFrom direct.wellFoundedHistories_of_fintype
      source.strategy direct.initHistory).map directReceipt =
      (uniformLaw Bool).map fun t => some (t, t) := by
  have ok : direct.IsChance direct.initHistory.state :=
    ⟨Bool.false_ne_true, fun _ => Bool.false_ne_true⟩
  rw [runBehavioralTerminalFrom_eq_bind_runBehavioralFrom _ _ _ 1,
    runBehavioralFrom_one_of_idle _ _ ok.1 ok.2, direct_follow (direct.noop_isLegal ok.1 ok.2)]
  change ((((uniformLaw Bool).map Ticket.choose).map ticketHistory).bind _).map _ = _
  rw [PMF.map_comp, PMF.bind_map, PMF.map_bind]
  apply congrArg (PMF.bind (uniformLaw Bool))
  funext t
  simp only [Function.comp_apply, conditional_order equilibrium, PMF.pure_map]
  rfl

/-- The order desk has a sequential equilibrium in which both demands are
served, each with its matching order and with no rejections. -/
theorem desk_equilibrium :
    ∃ target : (observed desk).BehavioralAssessment,
      target.IsSequentialEquilibrium (remember desk_tree).decisionInformationAntichain
        desk.wellFoundedHistories_of_fintype deskPayoff ∧
      ((observed desk).runBehavioralTerminalFrom desk.wellFoundedHistories_of_fintype
        target.strategy desk.initHistory).map deskReceipt =
        (uniformLaw Bool).map fun t => some (t, t) := by
  obtain ⟨source, optimal⟩ := direct_equilibrium
  obtain ⟨target, _, _, _, lifted, same⟩ := lift_equilibrium optimal
  exact ⟨target, lifted, same.trans (direct_receipt_law optimal)⟩

/-! ## The cost of a late submission -/

/-- After the signal, silence at the first deadline leads to the last call. -/
def lastCall (t : Bool) : desk.History :=
  let early := desk.initHistory.extend (joint := desk.noop) (target := Stage.early t)
    ⟨Bool.false_ne_true, fun _ => Bool.false_ne_true⟩
    (by
      change Stage.early t ∈ ((uniformLaw Bool).map Stage.early).support
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t, mem_support_uniformLaw t, rfl⟩)
  early.extend (joint := fun _ => some none) (target := Stage.last t)
    ⟨Bool.false_ne_true, fun _ => ⟨rfl, Set.mem_univ _⟩⟩
    (by
      change Stage.last t ∈ (PMF.pure (Stage.last t)).support
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)

/-- A history with a genuinely late order, pending an automatic review. -/
def pending (t b : Bool) : desk.History :=
  (lastCall t).extend (joint := fun _ => some (some b)) (target := Stage.review t b)
    ⟨Bool.false_ne_true, fun _ => ⟨rfl, Set.mem_univ _⟩⟩
    (by
      change Stage.review t b ∈ (PMF.pure (Stage.review t b)).support
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)

/-- A last-minute order faces rejection with
probability one half. The reviewed signal and order may be arbitrary. -/
theorem late_loss (t b : Bool) :
    ((pending t b).follow desk.noop).map deskReceipt none = (2 : ℝ≥0∞)⁻¹ := by
  have ok : desk.Legal (pending t b).state desk.noop :=
    ⟨Bool.false_ne_true, fun _ => Bool.false_ne_true⟩
  rw [(pending t b).follow_map_eq ok deskReceipt Stage.receipt (by intros; rfl)]
  change (((uniformLaw Bool).map (reviewResult t b)).map Stage.receipt) none = _
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [reviewResult, Stage.receipt]

end GameTheory.Analysis.Compilation.ContingentOrder
