module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Trembles

@[expose] public section

/-! # What delivered play is worth

A player whose delivery fails ends with a fixed payoff `e`. If all players follow the rules
and send at their first chance, then a player's value at a regular history is
`e + γ (V - e)`, where `V` is its value in the program and `γ` is the probability that what is
late still arrives, which depends on the record only. If the player that has kept silent
omits its choice, then everybody's value is the value of the program after the omission
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_arrival`).
The value of any single choice at a turn follows
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_worth`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

/-- The player who has sent nothing yet omits its choice with positive probability. If it did
not want to omit it, it would have sent it at its first chance. -/
def Silent (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i) (x : T.History)
    (d : D.Record) : Prop :=
  D.waited d ≠ [] ∧ D.omitted program x d ≠ 0

/-- The value after the player who is late omits its choice. -/
def omittedValue (D : Delivery M N) (value : T.History → ℝ) (x : T.History) (d : D.Record) : ℝ :=
  (D.late d).elim 0 fun i => (D.omission i (M.infoOf i x.trace)).elim 0 fun choice =>
    expect (D.advance x (T.singletonJoint i choice.1)) value

open Classical in
/-- What a place is worth to a player, given the arrival probabilities. -/
def worth (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i) (floor : ℝ)
    (arrival : D.Record → ℝ) (value : T.History → ℝ) : Option (T.History × D.Record) → ℝ
  | none => floor
  | some (x, d) => if D.Silent program x d then D.omittedValue value x d else
      floor + arrival d * (value x - floor)

theorem worth_of_not_silent {program : (i : ι) → M.BehavioralPolicy i} {floor : ℝ}
    {arrival : D.Record → ℝ} {value : T.History → ℝ} {x : T.History} {d : D.Record}
    (loud : ¬ D.Silent program x d) :
    D.worth program floor arrival value (some (x, d)) = floor + arrival d * (value x - floor) :=
  ite_eq_right loud

theorem worth_of_silent {program : (i : ι) → M.BehavioralPolicy i} {floor : ℝ}
    {arrival : D.Record → ℝ} {value : T.History → ℝ} {x : T.History} {d : D.Record}
    (silent : D.Silent program x d) :
    D.worth program floor arrival value (some (x, d)) = D.omittedValue value x d :=
  ite_eq_left silent

theorem not_silent_of_nil {program : (i : ι) → M.BehavioralPolicy i} {x : T.History} {d : D.Record}
    (fresh : D.waited d = []) : ¬ D.Silent program x d := fun silent => silent.1 fresh

/-- What a silent player omits. -/
theorem Silent.exists_omission {program : (i : ι) → M.BehavioralPolicy i} {x : T.History}
    {d : D.Record} (silent : D.Silent program x d) : ∃ i choice, D.late d = some i ∧
      D.omission i (M.infoOf i x.trace) = some choice ∧
        program i (M.infoOf i x.trace) choice ≠ 0 := by
  have omits' := silent.2
  unfold omitted at omits'
  cases late : D.late d with
  | none => exact (omits' (by rw [late]; rfl)).elim
  | some i =>
      rw [late, Option.elim_some, omits] at omits'
      cases offered : D.omission i (M.infoOf i x.trace) with
      | none => exact (omits' (by rw [offered]; rfl)).elim
      | some choice => exact ⟨i, choice, rfl, offered, by rwa [offered] at omits'⟩

theorem omittedValue_eq {value : T.History → ℝ} {x : T.History} {d : D.Record} {i : ι}
    {choice : M.Choice i (M.infoOf i x.trace)} (late : D.late d = some i)
    (offered : D.omission i (M.infoOf i x.trace) = some choice) :
    D.omittedValue value x d = expect (D.advance x (T.singletonJoint i choice.1)) value := by
  rw [omittedValue, late, Option.elim_some, offered, Option.elim_some]

variable [T.FiniteMovers] [E.FiniteMovers]

/-- A passage out of a record leads to records with one arrival probability. A delivery that
is dropped or fails does not arrive. -/
theorem exists_common_arrival (laws : D.Laws) {arrival : D.Record → ℝ}
    (between : ∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1)
    (onTime : ∀ d, D.late d = none → arrival d = 1) (d : D.Record) (p : Passage T D.Record) :
    ∃ common : ℝ, 0 ≤ common ∧ common ≤ 1 ∧
      (p = .fails ∨ (∃ back next, p = .drops back next) → common = 0) ∧
      ((∃ next, p = .stays next ∨ p = .moves next) →
        ∀ x y r, D.Possible x d p → D.Leads p x y r → arrival r = common) := by
  by_cases regular : ∃ next, p = .stays next ∨ p = .moves next
  · have never : ¬ (p = .fails ∨ ∃ back next, p = .drops back next) := by
      obtain ⟨next, rfl | rfl⟩ := regular <;> simp
    by_cases some' : ∃ x y r, D.Possible x d p ∧ D.Leads p x y r
    · obtain ⟨x, y, r, possible, leads⟩ := some'
      refine ⟨arrival r, (between r).1, (between r).2, fun lost => (never lost).elim,
        fun _ x' y' r' possible' leads' => ?_⟩
      rcases laws.steady possible' possible leads' leads with rfl | ⟨first, second⟩
      · rfl
      · rw [onTime _ first, onTime _ second]
    · exact ⟨0, le_rfl, zero_le_one, fun _ => rfl, fun _ x y r possible leads =>
        (some' ⟨x, y, r, possible, leads⟩).elim⟩
  · exact ⟨0, le_rfl, zero_le_one, fun _ => rfl, fun holds => (regular holds).elim⟩

section Program

variable [Finite T.History]

/-- A player's value in the program from a history on. -/
def programValue (M : InformationModel T) (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) (x : T.History) : ℝ :=
  expect (M.runBehavioralTerminalFrom ends program x) payoff

omit [DecidableEq ι] in
theorem programValue_step (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) (x : T.History) :
    expect (M.runBehavioralFrom program 1 x) (programValue M ends program payoff) =
      programValue M ends program payoff x := by
  conv_rhs => rw [programValue, M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends _ 1 x,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  rfl

omit [DecidableEq ι] in
/-- Where the program moves by itself, its value is an average. -/
theorem programValue_of_chance (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) {x : T.History}
    (idle : T.IsChance x.state) :
    expect (x.follow T.noop) (programValue M ends program payoff) =
      programValue M ends program payoff x := by
  rw [← M.runBehavioralFrom_one_of_idle program idle.1 idle.2]
  exact programValue_step ends program payoff x

/-- Steps that do not matter do not change the value. -/
theorem programValue_settle (O : Outline M) (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) (x : T.History) :
    programValue M ends program payoff (O.settle x) = programValue M ends program payoff x := by
  have passes := Outline.passes_settle (O := O) x
  generalize O.settle x = y at passes
  induction passes with
  | refl => rfl
  | tail _ step ih =>
      rw [← ih, ← programValue_of_chance ends program payoff (O.forced step.1).1, step.2,
        expect_pure]

theorem expect_advance (O : Outline M) (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) (x : T.History)
    (joint : ∀ i, Option (T.Action i)) :
    expect (O.advance x joint) (programValue M ends program payoff) =
      expect (x.follow joint) (programValue M ends program payoff) := by
  rw [Outline.advance, expect_map]
  exact congrArg _ (funext fun y => programValue_settle O ends program payoff y)

/-- Where a player moves, the value is an average over its choices. -/
theorem programValue_of_active (O : Outline M) (ends : T.WellFoundedHistories)
    (alone : ∀ {state i j}, T.active state i → T.active state j → i = j)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) {x : T.History} {i : ι}
    (running : ¬ T.terminal x.state) (active : T.active x.state i) :
    (expect (program i (M.infoOf i x.trace)) fun choice =>
      expect (O.advance x (T.singletonJoint i choice.1)) (programValue M ends program payoff)) =
      programValue M ends program payoff x := by
  simp only [expect_advance]
  rw [← programValue_step ends program payoff x,
    M.runBehavioralFrom_one_of_active program running fun _ other => alone other active,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]

/-- The value depends only on what matters. -/
theorem programValue_congr (O : Outline M)
    (alone : ∀ {state i j}, T.active state i → T.active state j → i = j)
    (ends : T.WellFoundedHistories) (program : (i : ι) → M.BehavioralPolicy i)
    {payoff : T.History → ℝ}
    (even : ∀ {x y}, O.spot x = O.spot y → T.terminal x.state → payoff x = payoff y)
    {x y : T.History} (same : O.spot x = O.spot y) :
    programValue M ends program payoff x = programValue M ends program payoff y := by
  classical
  let read (s : O.Spot) : ℝ := if found : ∃ z : T.History, O.spot z = s ∧ T.terminal z.state then
    payoff found.choose else 0
  have reads (x : T.History) : programValue M ends program payoff x =
      expect ((M.runBehavioralTerminalFrom ends program x).map O.spot) read := by
    rw [expect_map]
    refine expect_congr_on_support fun z member => ?_
    have over := M.runBehavioralTerminalFrom_support_terminal ends program x z member
    have found : ∃ w : T.History, O.spot w = O.spot z ∧ T.terminal w.state := ⟨z, rfl, over⟩
    change _ = read (O.spot z)
    simp only [read]
    rw [dite_eq_left found]
    exact even found.choose_spec.1.symm over
  rw [reads, reads, O.runBehavioralTerminalFrom alone ends program same]

end Program

variable [Finite E.History]

omit [T.FiniteMovers] [DecidableEq ι] in
/-- Nothing changes the payoff of a lost player. -/
theorem Lost.value {payoff : E.History → ℝ} {floor : ℝ} {h : E.History}
    (lost : Lost payoff floor h) (ends : E.WellFoundedHistories)
    (profile : (i : ι) → N.BehavioralPolicy i) :
    expect (N.runBehavioralTerminalFrom ends profile h) payoff = floor := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  refine (expect_congr_on_support fun later member => ?_).trans (expect_constant _ _)
  refine lost bound later ?_ (N.runBehavioralTerminalFrom_support_terminal ends profile h _ member)
  rw [N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded] at member
  exact N.runBehavioralFrom_reachesWithin profile bound h later member

variable [Finite T.History]
  {source : ι → T.History → ℝ} {target : ι → E.History → ℝ} {floor : ι → ℝ}

omit [E.FiniteMovers] [Finite E.History] in
/-- Omitting a choice costs the player who omits it. -/
theorem Stakes.omission_value (stakes : D.Stakes source target floor)
    (ends : T.WellFoundedHistories) (program : (i : ι) → M.BehavioralPolicy i) {i : ι}
    {x : T.History} {choice : M.Choice i (M.infoOf i x.trace)} (active : T.active x.state i)
    (offered : D.omission i (M.infoOf i x.trace) = some choice) :
    expect (D.advance x (T.singletonJoint i choice.1)) (programValue M ends program (source i)) =
      floor i :=
  (expect_congr_on_support fun y member =>
    Lost.value (stakes.omits active offered y member) ends program).trans (expect_constant _ _)

omit [T.FiniteMovers] [E.FiniteMovers] [Finite E.History] in
/-- What places are worth is bounded. -/
theorem worth_integrable {program : (i : ι) → M.BehavioralPolicy i} {floor : ℝ}
    {arrival : D.Record → ℝ} (between : ∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1)
    (value : T.History → ℝ) (law : PMF (Option (T.History × D.Record))) :
    PayoffIntegrable law (D.worth program floor arrival value) := by
  classical
  let _ : Fintype T.History := Fintype.ofFinite _
  let top : ℝ := ∑ x, |value x|
  have atMost (x : T.History) : |value x| ≤ top :=
    Finset.single_le_sum (f := fun x => |value x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  have positive : 0 ≤ top := (abs_nonneg _).trans (atMost T.initHistory)
  refine payoffIntegrable_of_bounded (C := |floor| + (top + |floor|)) _ _ fun place => ?_
  rcases place with _ | ⟨x, d⟩
  · exact le_add_of_nonneg_right (by positivity)
  rw [worth]
  split_ifs
  · refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg floor))
    refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg floor))
    unfold omittedValue
    cases D.late d with
    | none => simpa using positive
    | some i =>
        cases offered : D.omission i (M.infoOf i x.trace) with
        | none => simpa [offered] using positive
        | some choice =>
            simp only [Option.elim_some, offered]
            refine abs_le.mpr ⟨?_, expect_le_const _ _ (payoffIntegrable_of_finite _ _) _
              fun y _ => (abs_le.mp (atMost y)).2⟩
            rw [← expect_constant (D.advance x (T.singletonJoint i choice.1)) (-top)]
            exact expect_mono (fun y _ => (abs_le.mp (atMost y)).1)
              (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _)
  · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (between d).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (between d).2).trans
      ((abs_sub _ _).trans (add_le_add (atMost x) le_rfl))

/-- **A result of the delivered game that can be read from the program**, up to the losses of one
player: if a delivery of this player fails, then the result is `floor`. With `none` instead of a
player there are no losses. -/
structure Reads (D : Delivery M N) (who : Option ι) (source : T.History → ℝ)
    (target : E.History → ℝ) (floor : ℝ) : Prop where
  pays : ∀ {h x d}, D.place h = some (x, d) → E.terminal h.state → target h = source x
  drops : ∀ {x d back next}, D.Possible x d (.drops back next) → D.late d = who →
    Lost source floor (back x)
  fails : ∀ {h x d later}, D.place h = some (x, d) → D.Possible x d .fails → D.late d = who →
    later ≠ E.initHistory → later.prior = h → D.place later = none → Lost target floor later

omit [T.FiniteMovers] [E.FiniteMovers] [Finite E.History] [Finite T.History] in
/-- The payoffs of a player can be read from the program, up to its losses. -/
theorem Stakes.reads (stakes : D.Stakes source target floor) (i : ι) :
    D.Reads (some i) (source i) (target i) (floor i) where
  pays := stakes.pays
  drops := stakes.drops
  fails placed possible late moved prior gone := stakes.forfeits placed moved prior gone
    (.inr ⟨possible, late⟩)

/-- The results of a player are settled at a place if nothing is late, if its own delivery is, or
if the player that is late omits its choice. With `none` instead of a player, play is on time. -/
def Settled (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i) (who : Option ι)
    (x : T.History) (d : D.Record) : Prop :=
  D.late d = none ∨ D.late d = who ∨ D.Silent program x d

omit [T.FiniteMovers] [Finite T.History] in
/-- Expectations after one step of the delivered game, read through the place. -/
theorem expect_of_step {payoff : E.History → ℝ} {least : ℝ} (ends : E.WellFoundedHistories)
    (profile : (i : ι) → N.BehavioralPolicy i) {program : (i : ι) → M.BehavioralPolicy i}
    {arrival : D.Record → ℝ} {value : T.History → ℝ} {step : PMF E.History}
    {law : PMF (Option (T.History × D.Record))} (moved : step.map D.place = law)
    (lost : ∀ later ∈ step.support, D.place later = none → Lost payoff least later)
    (known : ∀ later ∈ step.support, ∀ y r, D.place later = some (y, r) →
      expect (N.runBehavioralTerminalFrom ends profile later) payoff =
        D.worth program least arrival value (some (y, r))) :
    expect (step.bind (N.runBehavioralTerminalFrom ends profile)) payoff =
      expect law (D.worth program least arrival value) := by
  rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _), ← moved, expect_map]
  refine expect_congr_on_support fun later member => ?_
  change _ = D.worth program least arrival value (D.place later)
  cases found : D.place later with
  | some place => exact known later member place.1 place.2 found
  | none => exact (lost later member found).value ends profile

section Decisions

variable {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
  (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))

omit [E.FiniteMovers] [T.FiniteMovers] [Finite E.History] [Finite T.History]

omit prompt in
/-- At its first chance a player surely decides. -/
theorem ready_of_first {key : D.Key} (start : D.before key = []) {omitted : ℝ≥0∞} :
    ready (rest lottery (D.before key)) omitted = 1 := by
  rw [start, show rest lottery ([] : List D.Key) = 1 from rfl, ready, unsent_one]
  simp

open Classical in
include prompt in
/-- At its first chance a player sends its choice, or omits it. -/
theorem decide_of_first {key : D.Key} {way : D.Way} (first : D.prompt key = some way)
    (start : D.before key = []) (i : ι) (info : M.InfoState i) :
    D.decide program lottery key i info = (program i info).map fun choice =>
      if D.omission i info = some choice then none else some (way, choice) := by
  simp only [decide, decision, ready_of_first start, mix_one, prompt key way first, PMF.pure_bind,
    Option.elim_some]
  refine congrArg (fun read => PMF.map read (program i info)) (funext fun choice => ?_)
  split_ifs <;> rfl

include prompt in
/-- **At every chance a player draws whether to speak now, and then says what the program says**, if
an omission reads like silence. At its first chance it surely speaks. -/
theorem exists_decide_map (key : D.Key) (i : ι) (info : M.InfoState i) {β : Type*} {nothing : β}
    {read : Option (D.Way × M.Choice i info) → β} {said : M.Choice i info → β}
    (silent : read none = nothing) (omitted : ∀ choice, D.omission i info = some choice →
      said choice = nothing)
    (speaks : ∀ way choice, D.omission i info ≠ some choice →
      read (some (way, choice)) = said choice) :
    ∃ now : PMF Bool,
      (∀ way, D.prompt key = some way → D.before key = [] → now = PMF.pure true) ∧
      (D.decide program lottery key i info).map read =
        now.bind fun now => if now then (program i info).map said else PMF.pure nothing := by
  refine ⟨_, fun way first start => ?_, decision_map silent omitted speaks⟩
  simp only [ready_of_first start, mix_one, prompt key way first, PMF.pure_map, Option.isSome_some]

/-- A player that does not omit its choice sends it by its lottery. -/
theorem decide_of_never {key : D.Key} {i : ι} {info : M.InfoState i}
    (never : omits (D.omission i info) (program i info) = 0) :
    D.decide program lottery key i info = (lottery key).bind fun way => way.elim (PMF.pure none)
      fun way => (program i info).map fun choice => some (way, choice) :=
  decision_of_never never

/-- A player that has not sent its choice at its first chance, although it might have omitted it,
has omitted it. -/
theorem decide_of_late {key : D.Key} (gone : rest lottery (D.before key) = 0) {i : ι}
    {info : M.InfoState i} (omitted : omits (D.omission i info) (program i info) ≠ 0) :
    D.decide program lottery key i info = PMF.pure none := by
  rw [decide, gone, decision_of_late omitted]

end Decisions

namespace Laws

variable {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}

omit [Finite E.History] [Finite T.History] in
/-- Nothing is left to send after a first chance. -/
theorem rest_eq_zero (laws : D.Laws)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
    (again : D.prompt (D.keyOf d) = none) : rest lottery (D.before (D.keyOf d)) = 0 := by
  rw [laws.before_eq acts]
  obtain ⟨key, member, first⟩ := laws.began acts again
  obtain ⟨way, first⟩ := Option.isSome_iff_exists.mp first
  refine List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨key, member, ?_⟩)
  rw [prompt key way first]
  simp

omit [Finite E.History] [Finite T.History] in
/-- Whether a player is silent after keeping silent depends on what it knows. -/
theorem silent_kept_iff (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) : D.late (D.kept d x) = some i ∧
      (D.Silent program x (D.kept d x) ↔
        omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) ≠ 0) := by
  obtain ⟨h', placed⟩ := laws.exists_kept acts
  have waited : D.waited (D.kept d x) ≠ [] := by simp [laws.waited_kept acts]
  obtain ⟨j, late, _, active⟩ := laws.waiting placed waited
  obtain rfl := laws.alone active (laws.acting acts).2.2.2
  exact ⟨late, by rw [Silent, omitted_of_late late, and_iff_right waited]⟩

omit [Finite E.History] [Finite T.History] in
/-- A silent player at its turn. -/
theorem omits_of_silent (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) (waited : D.waited d ≠ []) : D.late d = some i ∧
      (D.Silent program x d ↔
        omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) ≠ 0) := by
  obtain ⟨j, late, _, active⟩ := laws.waiting acts.1 waited
  obtain rfl := laws.alone active (laws.acting acts).2.2.2
  exact ⟨late, by rw [Silent, omitted_of_late late, and_iff_right waited]⟩

omit [Finite E.History] [Finite T.History] in
/-- What is sent leaves nothing to be silent about. -/
theorem not_silent_sent (laws : D.Laws) {i : ι} {h : E.History} {x y : T.History} {d : D.Record}
    (acts : D.Acting i h x d) {way : D.Way} (onward : D.Onward x y) :
    ¬ D.Silent program y (D.sent d way y) :=
  not_silent_of_nil (laws.waited_moves (laws.possible_act acts (some way)) onward)

variable {floor : ℝ} {arrival : D.Record → ℝ} {value : T.History → ℝ}

omit [Finite E.History] in
/-- What it is worth to send a choice. -/
theorem worth_sent (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) {way : D.Way} {common : ℝ}
    (constant : ∀ y, D.Onward x y → arrival (D.sent d way y) = common)
    (choice : M.Choice i (M.infoOf i x.trace)) :
    expect (D.after x d i (some (way, choice))) (D.worth program floor arrival value) =
      floor + common * (expect (D.advance x (T.singletonJoint i choice.1)) value - floor) := by
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  rw [after, expect_map]
  calc _ = expect (D.advance x (T.singletonJoint i choice.1)) fun y =>
          common * value y + (floor - common * floor) := by
        refine expect_congr_on_support fun y member => ?_
        have onward := laws.onward going active choice member
        refine (worth_of_not_silent (laws.not_silent_sent acts onward)).trans ?_
        rw [constant y onward]
        ring
    _ = _ := by
        rw [expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_constant _ _),
          expect_const_mul, expect_constant]
        ring

omit [Finite E.History] [Finite T.History] in
/-- What it is worth to keep silent. -/
theorem worth_kept (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) :
    (omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) = 0 →
      expect (D.after x d i none) (D.worth program floor arrival value) =
        floor + arrival (D.kept d x) * (value x - floor)) ∧
    ∀ choice, D.omission i (M.infoOf i x.trace) = some choice →
      program i (M.infoOf i x.trace) choice ≠ 0 →
        expect (D.after x d i none) (D.worth program floor arrival value) =
          expect (D.advance x (T.singletonJoint i choice.1)) value := by
  obtain ⟨late, silent⟩ := laws.silent_kept_iff (program := program) acts
  refine ⟨fun never => ?_, fun choice offered used => ?_⟩
  · rw [after, expect_pure, worth_of_not_silent fun holds => silent.mp holds never]
  · rw [after, expect_pure, worth_of_silent (silent.mpr (by rwa [offered])),
      omittedValue_eq late offered]

variable (between : ∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1)
  (onTime : ∀ d, D.late d = none → arrival d = 1)

omit [Finite E.History] in
include between onTime in
/-- At a first chance the program goes on as if there were no delivery. -/
theorem worth_first (laws : D.Laws)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way)) {i : ι}
    {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d) {way : D.Way}
    (first : D.prompt (D.keyOf d) = some way) :
    expect (D.move program lottery x d) (D.worth program floor arrival value) =
      expect (program i (M.infoOf i x.trace)) fun choice =>
        expect (D.advance x (T.singletonJoint i choice.1)) value := by
  classical
  have start : D.before (D.keyOf d) = [] := (laws.before_eq acts).trans (laws.first acts first)
  rw [move_of_turn acts.2, decide_of_first prompt first start, PMF.bind_map,
    expect_bind_tower _ _ _ (worth_integrable between value _)]
  refine expect_congr_on_support fun choice member => ?_
  rw [Function.comp_apply]
  split_ifs with offered
  · exact (laws.worth_kept acts).2 choice offered ((PMF.mem_support_iff _ _).mp member)
  · rw [laws.worth_sent acts (common := 1)
      (fun y onward => onTime _ (laws.arrives acts first onward))]
    ring

omit [Finite E.History] in
include between in
/-- A player that does not omit its choice averages over its ways. -/
theorem worth_of_never (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) {ends : T.WellFoundedHistories} {payoff : T.History → ℝ}
    (never : omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) = 0)
    {common : Option D.Way → ℝ} (bounded : ∀ way, 0 ≤ common way ∧ common way ≤ 1)
    (kept : arrival (D.kept d x) = common none)
    (sent : ∀ way y, D.Onward x y → arrival (D.sent d way y) = common (some way)) :
    expect (D.move program lottery x d)
        (D.worth program floor arrival (programValue M ends program payoff)) =
      floor + expect (lottery (D.keyOf d)) common *
        (programValue M ends program payoff x - floor) := by
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  let V := programValue M ends program payoff
  have average := programValue_of_active D.toOutline ends laws.alone program payoff going active
  rw [move_of_turn acts.2, decide_of_never never, PMF.bind_bind,
    expect_bind_tower _ _ _ (worth_integrable between _ _)]
  calc _ = expect (lottery (D.keyOf d)) fun way => floor + (V x - floor) * common way := by
        refine expect_congr_on_support fun way _ => ?_
        cases way with
        | none =>
            rw [Option.elim_none, PMF.pure_bind, (laws.worth_kept acts).1 never, kept, mul_comm]
        | some way =>
            rw [Option.elim_some, PMF.bind_map,
              expect_bind_tower _ _ _ (worth_integrable between _ _)]
            have each (choice : M.Choice i (M.infoOf i x.trace)) :=
              laws.worth_sent (program := program) (floor := floor) (value := V) acts (sent way)
                choice
            simp only [Function.comp_apply]
            refine (expect_congr_on_support fun choice _ => each choice).trans ?_
            have integrable := payoffIntegrable_bind_conditionalExpectation
              (program i (M.infoOf i x.trace))
              (fun choice => D.advance x (T.singletonJoint i choice.1)) V
              (payoffIntegrable_of_finite _ _)
            calc _ = expect (program i (M.infoOf i x.trace)) fun choice =>
                    common (some way) * expect (D.advance x (T.singletonJoint i choice.1)) V +
                      (floor - common (some way) * floor) :=
                  expect_congr_on_support fun _ _ => by ring
              _ = _ := by
                  rw [expect_add (payoffIntegrable_const_mul integrable)
                    (payoffIntegrable_constant _ _), expect_const_mul, expect_constant, average]
                  ring
    _ = _ := by
        have integrable : PayoffIntegrable (lottery (D.keyOf d)) common :=
          payoffIntegrable_of_bounded (C := 1) _ _ fun way =>
            abs_le.mpr ⟨by linarith [(bounded way).1], (bounded way).2⟩
        rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_const_mul integrable),
          expect_const_mul, expect_constant, mul_comm]

omit [Finite E.History] in
include between in
/-- A player that has omitted its choice keeps silent. -/
theorem worth_of_silent (laws : D.Laws)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    (onTime : ∀ d, D.late d = none → arrival d = 1) {h : E.History} {x : T.History}
    {d : D.Record} (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    (silent : D.Silent program x d) :
    expect (D.move program lottery x d) (D.worth program floor arrival value) =
      D.omittedValue value x d := by
  obtain ⟨i, choice, late, offered, used⟩ := silent.exists_omission
  obtain ⟨j, late', going, active⟩ := laws.waiting placed silent.1
  obtain rfl := Option.some.inj (late.symm.trans late')
  rw [omittedValue_eq late offered]
  cases turn : D.turn d with
  | some k =>
      have acts : D.Acting k h x d := ⟨placed, turn⟩
      obtain rfl := laws.alone active (laws.acting acts).2.2.2
      have again : D.prompt (D.keyOf d) = none := by
        by_contra first
        obtain ⟨way, first⟩ := Option.ne_none_iff_exists'.mp first
        exact silent.1 (laws.first acts first)
      rw [move_of_turn turn, decide_of_late (laws.rest_eq_zero prompt acts again)
        ((laws.omits_of_silent acts silent.1).2.mp silent), PMF.pure_bind]
      exact (laws.worth_kept acts).2 choice offered used
  | none =>
      rw [move_of_idle turn, expect_bind_tower _ _ _ (worth_integrable between _ _)]
      refine (expect_congr_on_support fun p member => ?_).trans (expect_constant _ _)
      have possible : D.Possible x d p := ⟨⟨h, placed, running⟩, .inl ⟨turn, member⟩⟩
      cases p with
      | fails => cases offered.symm.trans ((laws.fails possible).2 i _)
      | moves next => exact ((laws.chance turn possible).2 i active).elim
      | stays next =>
          obtain ⟨h', here, _⟩ := laws.exists_later program lottery placed running
            (place := some (x, next x)) (by
              rw [move_of_idle turn]
              exact (PMF.mem_support_bind_iff _ _ _).mpr
                ⟨_, member, (PMF.mem_support_pure_iff _ _).mpr rfl⟩)
          have waited := laws.waited_stays turn possible
          have fresh := waited.trans_ne silent.1
          have same := laws.late_congr placed here silent.1 fresh
          rw [Passage.arrive, expect_pure, Delivery.worth_of_silent
            ⟨fresh, (omitted_congr same).trans_ne silent.2⟩,
            omittedValue_eq (same.trans late) offered]
      | drops back next =>
          obtain ⟨other, offered', law⟩ := laws.dropped possible silent.1 active
          obtain rfl := Option.some.inj (offered.symm.trans offered')
          rw [Passage.arrive, expect_pure, law, expect_pure,
            worth_of_not_silent (not_silent_of_nil (laws.waited_drops possible)),
            onTime _ (laws.drops possible).2]
          ring

omit [Finite E.History] in
include between in
/-- An automatic step at a record that is late for a player. -/
theorem worth_of_idle (laws : D.Laws) {payoff : T.History → ℝ}
    (onTime : ∀ d, D.late d = none → arrival d = 1) {h : E.History} {x : T.History}
    {d : D.Record} (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    (loud : ¬ D.Silent program x d) (idle : D.turn d = none)
    {ends : T.WellFoundedHistories}
    (dropped : ∀ {back next}, D.Possible x d (.drops back next) →
      programValue M ends program payoff (back x) = floor)
    {common : Passage T D.Record → ℝ} (bounded : ∀ p, 0 ≤ common p ∧ common p ≤ 1)
    (lost : ∀ {p}, (p = .fails ∨ ∃ back next, p = .drops back next) → common p = 0)
    (constant : ∀ {p}, (∃ next, p = .stays next ∨ p = .moves next) →
      ∀ x y r, D.Possible x d p → D.Leads p x y r → arrival r = common p) :
    expect (D.move program lottery x d)
        (D.worth program (floor) arrival (programValue M ends program payoff)) =
      floor + (if D.late d = none then 1 else expect (D.passage d) common) *
        (programValue M ends program payoff x - floor) := by
  let V := programValue M ends program payoff
  have integrable : PayoffIntegrable (D.passage d) common :=
    payoffIntegrable_of_bounded (C := 1) _ _ fun p =>
      abs_le.mpr ⟨by linarith [(bounded p).1], (bounded p).2⟩
  rw [move_of_idle idle, expect_bind_tower _ _ _ (worth_integrable between _ _)]
  have each (p : Passage T D.Record) (member : p ∈ (D.passage d).support) :
      expect (p.arrive x (D.advance x T.noop)) (D.worth program (floor) arrival V) =
        floor + (V x - floor) * (if D.late d = none then 1 else common p) := by
    have possible : D.Possible x d p := ⟨⟨h, placed, running⟩, .inl ⟨idle, member⟩⟩
    have onward {y : T.History} {r : D.Record} (leads : D.Leads p x y r)
        (regular : ∃ next, p = .stays next ∨ p = .moves next) :
        arrival r = if D.late d = none then 1 else common p := by
      split_ifs with punctual
      · refine onTime r (by_contra fun late => ?_)
        obtain ⟨j, late⟩ := Option.ne_none_iff_exists'.mp late
        rcases laws.punctual possible leads late with same | same
        · cases punctual.symm.trans same
        · cases idle.symm.trans same
      · exact constant regular x y r possible leads
    cases p with
    | fails =>
        obtain ⟨⟨j, late⟩, _⟩ := laws.fails possible
        rw [Passage.arrive, expect_pure, ite_eq_right (by simp [late]), lost (.inl rfl), mul_zero,
          add_zero]
        rfl
    | drops back next =>
        obtain ⟨⟨j, late⟩, arrived⟩ := laws.drops possible
        rw [Passage.arrive, expect_pure, ite_eq_right (by simp [late]),
          lost (.inr ⟨back, next, rfl⟩), mul_zero, add_zero,
          worth_of_not_silent (not_silent_of_nil (laws.waited_drops possible)), onTime _ arrived,
          show V (back x) = floor from dropped possible]
        ring
    | stays next =>
        obtain ⟨h', here, _⟩ := laws.exists_later program lottery placed running
          (place := some (x, next x)) (by
            rw [move_of_idle idle]
            exact (PMF.mem_support_bind_iff _ _ _).mpr
              ⟨_, member, (PMF.mem_support_pure_iff _ _).mpr rfl⟩)
        have waited := laws.waited_stays idle possible
        have still : ¬ D.Silent program x (next x) := fun silent => loud (by
          have fresh := waited.symm.trans_ne silent.1
          exact ⟨fresh, (omitted_congr (laws.late_congr placed here fresh silent.1)).symm.trans_ne
            silent.2⟩)
        rw [Passage.arrive, expect_pure, worth_of_not_silent still,
          onward ⟨rfl, rfl⟩ ⟨next, .inl rfl⟩, mul_comm]
    | moves next =>
        have still := laws.chance idle possible
        rw [Passage.arrive, expect_map]
        have average := (expect_advance D.toOutline ends program payoff x _).trans
          (programValue_of_chance ends program payoff still)
        calc _ = expect (D.advance x T.noop) fun y =>
                (if D.late d = none then 1 else common (.moves next)) * V y + (floor -
                  (if D.late d = none then 1 else common (.moves next)) * floor) := by
              refine expect_congr_on_support fun y reached => ?_
              have moved := laws.onward_of_idle idle possible reached
              refine (worth_of_not_silent (not_silent_of_nil
                (laws.waited_moves possible moved))).trans ?_
              rw [onward ⟨moved, rfl⟩ ⟨next, .inr rfl⟩]
              ring
          _ = _ := by
              rw [expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_constant _ _),
                expect_const_mul, expect_constant, average]
              ring
  rw [expect_congr_on_support each]
  split_ifs with punctual
  · rw [expect_constant, mul_comm]
  · rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_const_mul integrable),
      expect_const_mul, expect_constant, mul_comm]

omit [Finite E.History] [Finite T.History] in
/-- If a value is settled, it stays so. -/
theorem settled_step (laws : D.Laws)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {who : Option ι} {h : E.History} {x y : T.History} {d r : D.Record}
    (placed : D.place h = some (x, d))
    (running : ¬ E.terminal h.state) (settled : D.Settled program who x d)
    (member : some (y, r) ∈ (D.move program lottery x d).support) :
    D.Settled program who y r := by
  classical
  cases late : D.late r with
  | none => exact .inl late
  | some k =>
  obtain ⟨p, possible, ⟨same, _⟩ | ⟨y', r', same, leads⟩⟩ :=
    laws.exists_passage_of_mem placed running member
  · cases same
  cases same
  have before := laws.punctual possible leads late
  cases turn : D.turn d with
  | none =>
      have before : D.late d = some k := before.resolve_right (by simp [turn])
      rcases settled with none' | mine | silent
      · cases none'.symm.trans before
      · exact .inr (.inl (late.trans (before.symm.trans mine)))
      · obtain ⟨j, _, _, active⟩ := laws.waiting placed silent.1
        cases p with
        | fails => exact leads.elim
        | moves next => exact ((laws.chance turn possible).2 j active).elim
        | drops back next =>
            obtain ⟨rfl, rfl⟩ := leads
            cases late.symm.trans (laws.drops possible).2
        | stays next =>
            obtain ⟨rfl, rfl⟩ := leads
            have waited := laws.waited_stays turn possible
            exact .inr (.inr ⟨waited.trans_ne silent.1,
              (omitted_congr (late.trans before.symm)).trans_ne silent.2⟩)
  | some j =>
      have acts : D.Acting j h x d := ⟨placed, turn⟩
      rw [move_of_turn turn, PMF.mem_support_bind_iff] at member
      obtain ⟨decided, chosen, arrived⟩ := member
      cases first : D.prompt (D.keyOf d) with
      | some way =>
          rw [decide_of_first prompt first ((laws.before_eq acts).trans (laws.first acts first))]
            at chosen
          obtain ⟨choice, used, same⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
          split_ifs at same with offered <;> subst same
          · cases (PMF.mem_support_pure_iff _ _).mp arrived
            refine .inr (.inr ((laws.silent_kept_iff acts).2.mpr ?_))
            rw [offered]
            exact (PMF.mem_support_iff _ _).mp used
          · obtain ⟨z, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
            cases same
            obtain ⟨_, _, going, active⟩ := laws.acting acts
            cases late.symm.trans
              (laws.arrives acts first (laws.onward going active choice reached))
      | none =>
          have overdue := laws.overdue acts first
          obtain rfl : k = j := by
            rcases before with same | same
            · exact Option.some.inj (same.symm.trans overdue)
            · exact Option.some.inj (same.symm.trans turn)
          rcases settled with none' | mine | silent
          · cases none'.symm.trans overdue
          · exact .inr (.inl (late.trans (overdue.symm.trans mine)))
          · have omits' := (laws.omits_of_silent acts silent.1).2.mp silent
            rw [decide_of_late (laws.rest_eq_zero prompt acts first) omits'] at chosen
            obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
            cases (PMF.mem_support_pure_iff _ _).mp arrived
            exact .inr (.inr ((laws.silent_kept_iff acts).2.mpr omits'))

omit [Finite E.History] [Finite T.History] in
/-- A delivery fails for good only at the cost of the player whose results are settled. -/
theorem fails_of_settled (laws : D.Laws) {who : Option ι} {h : E.History} {x : T.History}
    {d : D.Record} (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    (settled : D.Settled program who x d) (member : none ∈ (D.move program lottery x d).support) :
    D.Possible x d .fails ∧ D.late d = who := by
  obtain ⟨p, possible, ⟨_, rfl⟩ | ⟨_, _, same, _⟩⟩ :=
    laws.exists_passage_of_mem placed running member
  · obtain ⟨⟨j, late⟩, never⟩ := laws.fails possible
    refine ⟨possible, ?_⟩
    rcases settled with none' | mine | silent
    · cases none'.symm.trans late
    · exact mine
    · obtain ⟨_, _, _, offered, _⟩ := silent.exists_omission
      cases offered.symm.trans (never _ _)
  · cases same

end Laws

variable {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}

/-- **The value at a regular history factors.** The arrival probability depends on
the record only, and is one if nothing is late. -/
theorem Laws.exists_arrival (laws : D.Laws)
    (ends : E.WellFoundedHistories) (ends' : T.WellFoundedHistories)
    {profile : (i : ι) → N.BehavioralPolicy i} (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way)) :
    ∃ arrival : D.Record → ℝ, (∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1) ∧
      (∀ d, D.late d = none → arrival d = 1) ∧
      ∀ {who source target floor}, D.Reads who source target floor →
        ∀ h x d, D.place h = some (x, d) → D.Settled program who x d →
          expect (N.runBehavioralTerminalFrom ends profile h) target =
            D.worth program floor arrival (programValue M ends' program source)
              (some (x, d)) := by
  classical
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n, ∃ arrival : D.Record → ℝ, (∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1) ∧
      (∀ d, D.late d = none → arrival d = 1) ∧
      ∀ who source target floor, D.Reads who source target floor →
        ∀ h x d, bound ≤ h.trace.length + n → D.place h = some (x, d) →
          D.Settled program who x d →
          expect (N.runBehavioralTerminalFrom ends profile h) target =
            D.worth program floor arrival (programValue M ends' program source)
              (some (x, d)) by
    obtain ⟨arrival, between, onTime, values⟩ := claim bound
    exact ⟨arrival, between, onTime, fun reads h x d =>
      values _ _ _ _ reads h x d (Nat.le_add_left _ _)⟩
  have finished {arrival : D.Record → ℝ} (onTime : ∀ d, D.late d = none → arrival d = 1)
      {who : Option ι} {source : T.History → ℝ} {target : E.History → ℝ} {floor : ℝ}
      (reads : D.Reads who source target floor)
      {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
      (terminal : E.terminal h.state) :
      expect (N.runBehavioralTerminalFrom ends profile h) target =
        D.worth program floor arrival (programValue M ends' program source)
          (some (x, d)) := by
    have here : N.runBehavioralTerminalFrom ends profile h = PMF.pure h :=
      E.randomizedBackwardLaw_of_terminal terminal
    have there : M.runBehavioralTerminalFrom ends' program x = PMF.pure x :=
      T.randomizedBackwardLaw_of_terminal (laws.finished placed terminal).1
    have punctual := (laws.finished placed terminal).2
    have loud : ¬ D.Silent program x d := fun silent => by
      obtain ⟨_, _, late, _⟩ := silent.exists_omission
      cases punctual.symm.trans late
    rw [here, expect_pure, worth_of_not_silent loud, programValue, there, expect_pure,
      reads.pays placed terminal, onTime d punctual]
    ring
  intro n
  induction n with
  | zero =>
      exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl,
        fun _ _ _ _ reads h x d long placed _ =>
          finished (fun _ _ => rfl) reads placed (bounded _ h.trace long)⟩
  | succ n ih =>
      obtain ⟨arrival, between, onTime, values⟩ := ih
      choose common nonnegative le_one lost constant using
        exists_common_arrival laws between onTime
      let onward (d : D.Record) : ℝ := (D.turn d).elim (expect (D.passage d) (common d)) fun _ =>
        if (D.prompt (D.keyOf d)).isSome then 1 else
          expect (lottery (D.keyOf d)) fun o => common d (D.act d o)
      have onwardBetween (d : D.Record) : 0 ≤ onward d ∧ onward d ≤ 1 := by
        simp only [onward]
        cases D.turn d with
        | none =>
            exact ⟨expect_nonneg _ _ fun p _ => nonnegative d p, expect_le_const _ _
              (payoffIntegrable_of_bounded (C := 1) _ _ fun p =>
                abs_le.mpr ⟨by linarith [nonnegative d p], le_one d p⟩) 1 fun p _ => le_one d p⟩
        | some i =>
            rw [Option.elim_some]
            split_ifs
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨expect_nonneg _ _ fun o _ => nonnegative d _, expect_le_const _ _
                (payoffIntegrable_of_bounded (C := 1) _ _ fun o =>
                  abs_le.mpr ⟨by linarith [nonnegative d (D.act d o)], le_one d _⟩) 1
                  fun o _ => le_one d _⟩
      refine ⟨fun d => if D.late d = none then 1 else onward d, fun d => ?_,
        fun d punctual => ite_eq_left punctual, ?_⟩
      · dsimp only
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact onwardBetween d
      intro who source target floor reads h x d long placed settled
      by_cases terminal : E.terminal h.state
      · exact finished (fun d punctual => ite_eq_left punctual) reads placed terminal
      have total : expect (N.runBehavioralTerminalFrom ends profile h) target =
          expect (D.move program lottery x d)
            (D.worth program floor arrival (programValue M ends' program source)) := by
        rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile 1 h]
        have step := laws.step plays placed terminal
        have reached {later : E.History} {place : Option (T.History × D.Record)}
            (member : later ∈ (N.runBehavioralFrom profile 1 h).support)
            (found : D.place later = place) : place ∈ (D.move program lottery x d).support := by
          rw [← step, PMF.mem_support_map_iff]
          exact ⟨later, member, found⟩
        refine expect_of_step ends profile step (fun later member gone => ?_)
          fun later member y r found => ?_
        · obtain ⟨possible, late⟩ :=
            laws.fails_of_settled placed terminal settled (reached member gone)
          obtain ⟨moved, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile terminal member
          exact reads.fails placed possible late moved prior gone
        obtain ⟨later', prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile terminal member
        have lengths := History.trace_length_of_prior later' prior
        exact values _ _ _ _ reads later y r (by omega) found
          (laws.settled_step prompt placed terminal settled (reached member found))
      rw [total]
      by_cases silent : D.Silent program x d
      · rw [laws.worth_of_silent between prompt onTime placed terminal silent,
          Delivery.worth_of_silent silent]
      rw [worth_of_not_silent silent]
      have settled : D.late d = none ∨ D.late d = who :=
        settled.imp_right fun rest => rest.resolve_right silent
      cases turn : D.turn d with
      | none =>
          rw [laws.worth_of_idle between onTime placed terminal silent turn
            (fun possible => (reads.drops possible (settled.resolve_left fun punctual => by
              obtain ⟨⟨_, late⟩, _⟩ := laws.drops possible
              cases punctual.symm.trans late)).value ends' program)
            (common := common d) (fun p => ⟨nonnegative d p, le_one d p⟩) (lost d _)
            (constant d _)]
          simp only [onward, turn, Option.elim_none]
      | some j =>
          have acts : D.Acting j h x d := ⟨placed, turn⟩
          obtain ⟨_, _, going, active⟩ := laws.acting acts
          cases first : D.prompt (D.keyOf d) with
          | some way =>
              rw [laws.worth_first between onTime prompt acts first,
                programValue_of_active D.toOutline ends' laws.alone program _ going active]
              simp only [onward, turn, first, Option.elim_some, Option.isSome_some, ↓reduceIte,
                ite_self]
              ring
          | none =>
              have overdue := laws.overdue acts first
              have waited : D.waited d ≠ [] := by
                obtain ⟨key, member, _⟩ := laws.began acts first
                exact List.ne_nil_of_mem member
              have never := not_not.mp fun used =>
                silent ((laws.omits_of_silent (program := program) acts waited).2.mpr used)
              rw [laws.worth_of_never between acts never (common := fun o => common d (D.act d o))
                (fun o => ⟨nonnegative d _, le_one d _⟩)
                (constant d _ ⟨_, .inl rfl⟩ x x _ (laws.possible_act acts none) ⟨rfl, rfl⟩)
                fun way y moved => constant d _ ⟨_, .inr rfl⟩ x y _
                  (laws.possible_act acts (some way)) ⟨moved, rfl⟩]
              simp only [onward, turn, first, overdue, Option.elim_some, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte, reduceCtorEq]

omit [Finite E.History] in
/-- What an action is worth in the program depends only on what matters. -/
theorem Laws.advance_congr (laws : D.Laws) (stakes : D.Stakes source target floor)
    (ends : T.WellFoundedHistories) {i j : ι} {x y : T.History} (same : D.spot x = D.spot y)
    (running : ¬ T.terminal x.state) (active : T.active x.state i)
    (action : Option (T.Action i)) :
    expect (D.advance x (T.singletonJoint i action)) (programValue M ends program (source j)) =
      expect (D.advance y (T.singletonJoint i action))
        (programValue M ends program (source j)) := by
  let V := programValue M ends program (source j)
  have factors : Function.FactorsThrough V D.spot := fun _ _ same =>
    programValue_congr D.toOutline laws.alone ends program stakes.spot same
  have reads : Function.extend D.spot V 0 ∘ D.spot = V := funext fun z => factors.extend_apply 0 z
  change expect _ V = expect _ V
  rw [← reads, ← expect_map, ← expect_map, Outline.advance_step same running active action]

/-- **What a choice is worth.** If play goes on by the rules, then sending a choice is worth
`e + γ (V - e)`, with `V` the program's value after the choice. The probability `γ` depends on the
record and the way only, and is one at a first chance. Keeping silent is worth the same
expression with the present value, or `e` if the player omits its choice. Any other choice is
worth `e`. -/
theorem Laws.exists_worth (laws : D.Laws) (stakes : D.Stakes source target floor)
    (ends : E.WellFoundedHistories) (ends' : T.WellFoundedHistories)
    {profile : (i : ι) → N.BehavioralPolicy i} (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way)) :
    ∃ send : D.Record → Option D.Way → ℝ, (∀ d o, 0 ≤ send d o ∧ send d o ≤ 1) ∧
      (∀ i h x d way, D.Acting i h x d → D.prompt (D.keyOf d) = some way →
        send d (some way) = 1) ∧
      ∀ i h x d, D.Acting i h x d →
        (∀ way choice, D.omission i (D.view i (N.infoOf i h.trace)) ≠ some choice →
          expect ((h.follow (E.singletonJoint i (D.play i (N.infoOf i h.trace) way choice).1)).bind
              (N.runBehavioralTerminalFrom ends profile)) (target i) =
            floor i + send d (some way) * (expect (D.advance x (T.singletonJoint i choice.1))
              (programValue M ends' program (source i)) - floor i)) ∧
        (omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) = 0 →
          expect ((h.follow (E.singletonJoint i (D.silence i (N.infoOf i h.trace)).1)).bind
              (N.runBehavioralTerminalFrom ends profile)) (target i) =
            floor i + send d none * (programValue M ends' program (source i) x - floor i)) ∧
        (omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) ≠ 0 →
          expect ((h.follow (E.singletonJoint i (D.silence i (N.infoOf i h.trace)).1)).bind
              (N.runBehavioralTerminalFrom ends profile)) (target i) = floor i) ∧
        ∀ choice, D.Stray i (N.infoOf i h.trace) choice →
          expect ((h.follow (E.singletonJoint i choice.1)).bind
            (N.runBehavioralTerminalFrom ends profile)) (target i) = floor i := by
  classical
  obtain ⟨arrival, between, onTime, values⟩ :=
    laws.exists_arrival ends ends' plays prompt
  choose common nonnegative le_one lost constant using exists_common_arrival laws between onTime
  have legal {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (choice : N.Choice i (N.infoOf i h.trace)) :
      E.Legal h.state (E.singletonJoint i choice.1) :=
    N.legal_singletonJoint (laws.acting acts).1
      (fun _ other => laws.alone' other (laws.acting acts).2.1) choice
  have lost {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (choice : N.Choice i (N.infoOf i h.trace)) {later : E.History}
      (member : later ∈ (h.follow (E.singletonJoint i choice.1)).support)
      (gone : D.place later = none) : Lost (target i) (floor i) later :=
    have extends' := History.prior_of_mem_follow (legal acts choice) member
    stakes.forfeits acts.1 extends'.1 extends'.2 gone (.inl acts.2)
  let send (d : D.Record) (o : Option D.Way) : ℝ :=
    if o.isSome ∧ D.prompt (D.keyOf d) = o then 1 else common d (D.act d o)
  have onward {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (way : D.Way) {y : T.History} (moved : D.Onward x y) :
      arrival (D.sent d way y) = send d (some way) := by
    simp only [send, Option.isSome_some, true_and]
    split_ifs with first
    · exact onTime _ (laws.arrives acts first moved)
    · exact constant d _ ⟨_, .inr rfl⟩ x y _ (laws.possible_act acts (some way)) ⟨moved, rfl⟩
  have silence {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d) :
      expect ((h.follow (E.singletonJoint i (D.silence i (N.infoOf i h.trace)).1)).bind
          (N.runBehavioralTerminalFrom ends profile)) (target i) =
        expect (D.after x d i none) (D.worth program (floor i) arrival
          (programValue M ends' program (source i))) := by
    refine expect_of_step ends profile (laws.silent acts) (fun later member gone => lost acts _
      member gone) fun later member y r found => ?_
    have reached : some (y, r) ∈ (PMF.pure (some (x, D.kept d x))).support := by
      rw [← laws.silent acts, PMF.mem_support_map_iff]
      exact ⟨later, member, found⟩
    cases (PMF.mem_support_pure_iff _ _).mp reached
    exact values (stakes.reads i) later x _ found
      (.inr (.inl (laws.silent_kept_iff (program := program) acts).1))
  refine ⟨send, fun d o => ?_, fun i h x d way _ first => ite_eq_left ⟨rfl, first⟩,
    fun i h x d acts => ⟨fun way choice regular => ?_, fun never => ?_, fun used => ?_,
      fun choice stray => ?_⟩⟩
  · dsimp only [send]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨nonnegative _ _, le_one _ _⟩
  · have worths : ∀ {info : M.InfoState i} (_ : info = M.infoOf i x.trace)
        (choice : M.Choice i info),
        expect ((D.advance x (T.singletonJoint i choice.1)).map fun y => some (y, D.sent d way y))
          (D.worth program (floor i) arrival (programValue M ends' program (source i))) =
        floor i + send d (some way) * (expect (D.advance x (T.singletonJoint i choice.1))
          (programValue M ends' program (source i)) - floor i) := by
      rintro _ rfl choice
      exact laws.worth_sent acts (fun y moved => onward acts way moved) choice
    have moves : ∀ {info : M.InfoState i} (_ : info = M.infoOf i x.trace)
        (choice : M.Choice i info), ∀ y ∈ (D.advance x (T.singletonJoint i choice.1)).support,
          D.Onward x y := by
      rintro _ rfl choice y member
      exact laws.onward (laws.acting acts).2.2.1 (laws.acting acts).2.2.2 choice member
    rw [← worths (laws.view_eq acts) choice]
    refine expect_of_step ends profile (laws.plays acts way choice regular)
      (fun later member gone => lost acts _ member gone) fun later member y r found => ?_
    have reached : some (y, r) ∈ ((D.advance x (T.singletonJoint i choice.1)).map
        fun y => some (y, D.sent d way y)).support := by
      rw [← laws.plays acts way choice regular, PMF.mem_support_map_iff]
      exact ⟨later, member, found⟩
    obtain ⟨z, chosen, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    cases same
    have moved := moves (laws.view_eq acts) choice y chosen
    refine values (stakes.reads i) later _ _ found ?_
    cases late : D.late (D.sent d way y) with
    | none => exact .inl late
    | some k =>
        have mine : k = i := by
          rcases laws.punctual (laws.possible_act acts (some way)) ⟨moved, rfl⟩ late with
            same | same
          · exact laws.waits same acts.2
          · exact Option.some.inj (same.symm.trans acts.2)
        exact .inr (.inl (late.trans (congrArg some mine)))
  · rw [silence acts, (laws.worth_kept acts).1 never]
    simp only [send, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
    rw [constant d _ ⟨_, .inl rfl⟩ x x _ (laws.possible_act acts none) ⟨rfl, rfl⟩]
    rfl
  · rw [silence acts]
    cases offered : D.omission i (M.infoOf i x.trace) with
    | none => exact (used (by rw [offered]; rfl)).elim
    | some choice =>
        rw [(laws.worth_kept acts).2 choice offered (by rwa [offered] at used),
          stakes.omission_value ends' program (laws.acting acts).2.2.2 offered]
  · rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    exact (expect_congr_on_support fun later member => (lost acts choice member
      (laws.strays acts.1 (laws.acting acts).1 (laws.acting acts).2.1 choice stray later
        member)).value ends profile).trans
        (expect_constant _ _)

end GameTheory.Protocol.InformationModel.Delivery
