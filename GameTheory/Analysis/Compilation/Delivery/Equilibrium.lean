module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Consistency
public import GameTheory.Analysis.Compilation.Delivery.Values
public import GameTheory.Analysis.Protocol.Decisions.OneShotValue

@[expose] public section

/-! # Optimal play in a delivered game

At a turn, every choice is worth `e + γ (V - e)`, where `V` is a value in the program
and `γ` depends on the way to act and on the key
(`GameTheory.Protocol.InformationModel.Delivery.Follows.exists_factor`). So a player
gains nothing by sending another choice if it gains nothing in the program, and
nothing by another way if the shared lotteries are undominated
(`GameTheory.Protocol.InformationModel.Delivery.Follows.gain_nonpos`). If the player might omit
its choice, then the omission is optimal in the program, so everything is worth `e`.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}
  [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] [Finite E.History]
  {payoff : ι → T.History → ℝ} {payoff' : ι → E.History → ℝ} {floor : ι → ℝ}

/-- An assessment of the delivered game that follows an assessment of the program: the
player acts by lotteries that depend on the key and sends the program's choices, and
its belief is the program's belief together with a belief about the record that depends
on the key only. -/
structure Follows (D : Delivery M N) (laws : D.Laws) (source : M.BehavioralAssessment)
    (target : N.BehavioralAssessment) (lottery : D.Key → PMF (Option D.Way))
    (hidden : D.Key → PMF D.Record) : Prop where
  plays : D.Plays target.strategy source.strategy lottery
  prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way)
  belief : ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
    D.placeBelief target site =
      (D.programBelief source ⟨_, laws.isDecisionInfo own⟩).bind fun s =>
        (hidden (D.key i site.1)).map fun d => some (s, d)

/-- The value in the program of making the choice at a turn once by the given law. -/
def Laws.turnValue (laws : D.Laws) (source : M.BehavioralAssessment)
    (ends : T.WellFoundedHistories) (payoff : ι → T.History → ℝ) {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1)
    (choices : PMF (M.Choice i (D.view i site.1))) : ℝ :=
  source.onceValue ends (payoff i) ⟨_, laws.isDecisionInfo own⟩ choices

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
theorem Laws.turnValue_strategy (laws : D.Laws) (source : M.BehavioralAssessment)
    (ends : T.WellFoundedHistories) {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) :
    laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) =
      expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) fun x =>
        programValue M ends source.strategy (payoff i) x.1 :=
  source.onceValue_strategy ends (payoff i) ⟨_, laws.isDecisionInfo own⟩

variable (D) in
/-- What a player does if its lottery says how to send. -/
def component (program : (i : ι) → M.BehavioralPolicy i) (i : ι) (info : N.InfoState i)
    (o : Option D.Way) : PMF (N.Choice i info) :=
  open Classical in
  if omits (D.omission i (D.view i info)) (program i (D.view i info)) = 0 then
    o.elim (PMF.pure (D.silence i info)) fun way =>
      (program i (D.view i info)).map (D.play i info way)
  else PMF.pure (D.silence i info)

namespace Follows

variable {laws : D.Laws} {source : M.BehavioralAssessment} {target : N.BehavioralAssessment}
  {lottery : D.Key → PMF (Option D.Way)} {hidden : D.Key → PMF D.Record}
  (follows : D.Follows laws source target lottery hidden)
include follows

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] [Finite E.History] in
/-- Every pair of a believed history of the program and a believed record is a turn. -/
theorem acting {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {x : M.InformationHistory i (D.view i site.1)}
    (believed : x ∈ (source.belief i ⟨_, laws.isDecisionInfo own⟩).support) {d : D.Record}
    (possible : d ∈ (hidden (D.key i site.1)).support) :
    ∃ h y, D.Acting i h y d ∧ D.spot y = D.spot x.1 ∧ N.infoOf i h.trace = site.1 := by
  refine laws.acting_of_placeBelief (assessment := target) own ?_
  rw [follows.belief i site own, ← PMF.mem_support_iff, PMF.mem_support_bind_iff]
  exact ⟨D.spot x.1, (PMF.mem_support_map_iff _ _ _).mpr ⟨x, believed, rfl⟩,
    (PMF.mem_support_map_iff _ _ _).mpr ⟨d, possible, rfl⟩⟩

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] [Finite E.History] in
/-- In every believed history of the program the player moves. -/
theorem moves {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {x : M.InformationHistory i (D.view i site.1)}
    (believed : x ∈ (source.belief i ⟨_, laws.isDecisionInfo own⟩).support) :
    ¬ T.terminal x.1.state ∧ T.active x.1.state i := by
  obtain ⟨d, possible⟩ := (hidden (D.key i site.1)).support_nonempty
  obtain ⟨h, y, acts, same, _⟩ := follows.acting own believed possible
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  exact ⟨mt (D.terminal same.symm) going, D.active same active⟩

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] [Finite E.History] in
/-- At a turn the player believes in turns only. -/
theorem acting_of_belief {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {h : N.InformationHistory i site.1} (member : h ∈ (target.belief i site).support) :
    ∃ x d, D.Acting i h.1 x d := by
  have placed : D.sketch (D.place h.1) ∈ (D.placeBelief target site).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h, member, rfl⟩
  rw [follows.belief i site own] at placed
  obtain ⟨s, _, placed⟩ := (PMF.mem_support_bind_iff _ _ _).mp placed
  obtain ⟨d, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp placed
  obtain ⟨x, here, _⟩ := exists_place_of_sketch same.symm
  obtain ⟨h₀, x₀, d₀, acts, info⟩ := own
  exact ⟨x, d, here, laws.aware acts here (h.2.trans info.symm)⟩

omit [∀ i, DecidableEq (M.InfoState i)] [∀ i, DecidableEq (N.InfoState i)]
  [Finite T.History] in
/-- Expectations at a turn, by the record first. -/
theorem expect_belief {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {value : N.InformationHistory i site.1 → ℝ} {read : T.History → D.Record → ℝ}
    (reads : ∀ h x d, D.Acting i h.1 x d → value h = read x d)
    (even : ∀ {x y} d, D.spot x = D.spot y → ¬ T.terminal x.state → T.active x.state i →
      read x d = read y d) :
    expect (target.belief i site) value = expect (hidden (D.key i site.1)) fun d =>
      expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) fun x => read x.1 d := by
  classical
  let lifted (s : D.Spot) (d : D.Record) : ℝ :=
    if found : ∃ x : T.History, D.spot x = s ∧ ¬ T.terminal x.state ∧ T.active x.state i then
      read found.choose d else 0
  have lifts {x : T.History} (running : ¬ T.terminal x.state) (active : T.active x.state i)
      (d : D.Record) : lifted (D.spot x) d = read x d := by
    have found : ∃ y : T.History, D.spot y = D.spot x ∧ ¬ T.terminal y.state ∧
        T.active y.state i := ⟨x, rfl, running, active⟩
    simp only [lifted]
    rw [dite_eq_left found]
    exact even d found.choose_spec.1 found.choose_spec.2.1 found.choose_spec.2.2
  let total : Option (D.Spot × D.Record) → ℝ := fun place => place.elim 0 fun p => lifted p.1 p.2
  have mapped : D.placeBelief target site = (hidden (D.key i site.1)).bind fun d =>
      (D.programBelief source ⟨_, laws.isDecisionInfo own⟩).map fun s => some (s, d) := by
    rw [follows.belief i site own]
    exact PMF.bind_comm _ _ _
  have finite : (D.placeBelief target site).support.Finite := by
    rw [placeBelief, PMF.support_map]
    exact (Set.toFinite _).image _
  calc _ = expect (target.belief i site) (total ∘ fun h => D.sketch (D.place h.1)) := by
        refine expect_congr_on_support fun h member => ?_
        obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
        obtain ⟨_, _, going, active⟩ := laws.acting acts
        rw [reads h x d acts, Function.comp_apply, acts.1]
        exact (lifts going active d).symm
    _ = expect (D.placeBelief target site) total := (expect_map _ _ _).symm
    _ = _ := by
        rw [mapped] at finite ⊢
        rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite_support _ _ finite)]
        refine expect_congr_on_support fun d _ => ?_
        simp only [programBelief, expect_map]
        refine expect_congr_on_support fun x believed => ?_
        obtain ⟨running, active⟩ := follows.moves own believed
        exact lifts running active d

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
/-- The value of a law at a turn, in the program. -/
theorem turnValue_eq (remembers : M.DecisionRecall) (ends : T.WellFoundedHistories) {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1)
    (choices : PMF (M.Choice i (D.view i site.1))) :
    laws.turnValue source ends payoff own choices =
      expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) fun x => expect choices fun choice =>
        expect (D.advance x.1 (T.singletonJoint i choice.1))
          (programValue M ends source.strategy (payoff i)) := by
  refine (source.onceValue_eq remembers ends (payoff i) laws.alone
    ⟨_, laws.isDecisionInfo own⟩ (fun x believed => (follows.moves own believed).1)
    choices).trans ?_
  refine expect_congr_on_support fun x _ => ?_
  rw [PMF.bind_bind, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  exact expect_congr_on_support fun choice _ =>
    (expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)).trans
      (expect_advance D.toOutline ends _ _ _ _).symm

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
/-- Omitting the choice is worth the payoff after a failure. -/
theorem turnValue_omission (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (ends : T.WellFoundedHistories) {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    {choice : M.Choice i (D.view i site.1)}
    (offered : D.omission i (D.view i site.1) = some choice) :
    laws.turnValue source ends payoff own (PMF.pure choice) = floor i := by
  rw [follows.turnValue_eq remembers ends own]
  refine (expect_congr_on_support fun x believed => ?_).trans (expect_constant _ (floor i))
  rw [expect_pure]
  have omits' : ∀ {info : M.InfoState i} (_ : M.infoOf i x.1.trace = info)
      (choice : M.Choice i info), D.omission i info = some choice →
      expect (D.advance x.1 (T.singletonJoint i choice.1))
        (programValue M ends source.strategy (payoff i)) = floor i := by
    rintro _ rfl choice offered
    exact stakes.omission_value ends source.strategy (follows.moves own believed).2 offered
  exact omits' x.2 choice offered

omit [∀ i, DecidableEq (N.InfoState i)] [Finite E.History] in
/-- The program is worth at least the payoff after a failure. -/
theorem floor_le_turnValue (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (ends : T.WellFoundedHistories) {i : ι} {site : N.InformationSite i} (own : D.Own i site.1)
    (optimal : ∀ choice, laws.turnValue source ends payoff own (PMF.pure choice) ≤
      laws.turnValue source ends payoff own (source.strategy i (D.view i site.1))) :
    floor i ≤ laws.turnValue source ends payoff own (source.strategy i (D.view i site.1)) := by
  cases offered : D.omission i (D.view i site.1) with
  | some choice =>
      exact (follows.turnValue_omission stakes remembers ends own offered).ge.trans
        (optimal choice)
  | none =>
      rw [laws.turnValue_strategy, ← expect_constant (source.belief i _) (floor i)]
      refine expect_mono (fun x _ => ?_) (payoffIntegrable_constant _ _)
        (payoffIntegrable_of_finite _ _)
      rw [programValue, ← expect_constant (M.runBehavioralTerminalFrom ends source.strategy x.1)
        (floor i)]
      exact expect_mono (fun final member => stakes.below ⟨i, _, offered⟩
        (M.runBehavioralTerminalFrom_support_terminal ends _ x.1 final member))
        (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _)

/-- **What a choice is worth at a turn.** There is a factor for each key and way, and
sending a choice in this way is worth `e + γ (V - e)`, with `γ` the factor and `V` the value of
the choice in the program. Keeping silent is worth the same expression with the present value, or
`e` if the player omits its choice. A stray choice is worth `e`. -/
theorem exists_factor (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) :
    ∃ factor : D.Key → Option D.Way → ℝ, (∀ key o, 0 ≤ factor key o ∧ factor key o ≤ 1) ∧
      ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
        (∀ way, D.prompt (D.key i site.1) = some way →
          factor (D.key i site.1) (some way) = 1) ∧
        (∀ way choice, D.omission i (D.view i site.1) ≠ some choice →
          target.onceValue ends' (payoff' i) site (PMF.pure (D.play i site.1 way choice)) =
            floor i + factor (D.key i site.1) (some way) *
              (laws.turnValue source ends payoff own (PMF.pure choice) - floor i)) ∧
        (omits (D.omission i (D.view i site.1)) (source.strategy i (D.view i site.1)) = 0 →
          target.onceValue ends' (payoff' i) site (PMF.pure (D.silence i site.1)) =
            floor i + factor (D.key i site.1) none * (laws.turnValue source ends payoff own
              (source.strategy i (D.view i site.1)) - floor i)) ∧
        (omits (D.omission i (D.view i site.1)) (source.strategy i (D.view i site.1)) ≠ 0 →
          target.onceValue ends' (payoff' i) site (PMF.pure (D.silence i site.1)) = floor i) ∧
        ∀ choice, D.Stray i site.1 choice →
          target.onceValue ends' (payoff' i) site (PMF.pure choice) = floor i := by
  classical
  obtain ⟨send, between, first, worths⟩ :=
    laws.exists_worth stakes ends' ends follows.plays follows.prompt
  have bounded (key : D.Key) (o : Option D.Way) :
      PayoffIntegrable (hidden key) fun d => send d o :=
    payoffIntegrable_of_bounded (C := 1) _ _ fun d => by
      rw [abs_of_nonneg (between d o).1]
      exact (between d o).2
  refine ⟨fun key o => expect (hidden key) fun d => send d o, fun key o =>
    ⟨expect_nonneg _ _ fun d _ => (between d o).1,
      expect_le_const _ _ (bounded key o) _ fun d _ => (between d o).2⟩, fun i site own => ?_⟩
  let V := programValue M ends source.strategy (payoff i)
  have once (choice : N.Choice i site.1) :
      target.onceValue ends' (payoff' i) site (PMF.pure choice) =
        expect (target.belief i site) fun h =>
          expect ((h.1.follow (E.singletonJoint i choice.1)).bind
            (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) := by
    rw [target.onceValue_eq remembers' ends' (payoff' i) laws.alone' site fun h member => by
      obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
      exact (laws.acting acts).1]
    simp only [PMF.pure_bind]
  have average (o : Option D.Way) {read : T.History → ℝ}
      (even : ∀ {x y}, D.spot x = D.spot y → ¬ T.terminal x.state → T.active x.state i →
        read x = read y) {choice : N.Choice i site.1}
      (reads : ∀ h x d, D.Acting i h x d → N.infoOf i h.trace = site.1 →
        expect ((h.follow (E.singletonJoint i choice.1)).bind
          (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) =
            floor i + send d o * (read x - floor i)) :
      target.onceValue ends' (payoff' i) site (PMF.pure choice) =
        floor i + (expect (hidden (D.key i site.1)) fun d => send d o) *
          (expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) (fun x => read x.1) -
            floor i) := by
    rw [once, follows.expect_belief own (read := fun x d => floor i + send d o *
        (read x - floor i)) (fun h x d acts => reads h.1 x d acts h.2)
      fun d same running active => by rw [even same running active]]
    set mean := expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) fun x => read x.1
    calc _ = expect (hidden (D.key i site.1)) fun d => floor i + (mean - floor i) * send d o := by
          refine expect_congr_on_support fun d _ => ?_
          calc _ = expect (source.belief i ⟨_, laws.isDecisionInfo own⟩) fun x =>
                  send d o * read x.1 + (floor i - send d o * floor i) :=
                expect_congr_on_support fun _ _ => by ring
            _ = _ := by
                rw [expect_affine]
                ring
      _ = _ := by
          rw [expect_add (payoffIntegrable_constant _ _)
            (payoffIntegrable_const_mul (bounded _ o)), expect_constant, expect_const_mul, mul_comm]
  have info {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (here : N.infoOf i h.trace = site.1) : D.view i site.1 = M.infoOf i x.trace := by
    rw [← here]
    exact laws.view_eq acts
  refine ⟨fun way prompt => ?_, fun way choice regular => ?_, fun never => ?_, fun used => ?_,
    fun choice stray => ?_⟩
  · refine (expect_congr_on_support fun d possible => ?_).trans (expect_constant _ 1)
    obtain ⟨x, believed⟩ := (source.belief i ⟨_, laws.isDecisionInfo own⟩).support_nonempty
    obtain ⟨h, y, acts, _, here⟩ := follows.acting own believed possible
    exact first i h y d way acts (by rw [← laws.key_eq acts, here, prompt])
  · rw [average (some way) (read := fun x => expect (D.advance x (T.singletonJoint i choice.1)) V)
      (fun same running active => laws.advance_congr stakes ends same running active _)
      fun h x d acts here => ?_, follows.turnValue_eq remembers ends own]
    · simp only [expect_pure]
      rfl
    · have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h.trace = info)
          (choice : M.Choice i (D.view i info)), D.omission i (D.view i info) ≠ some choice →
          expect ((h.follow (E.singletonJoint i (D.play i info way choice).1)).bind
              (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) =
            floor i + send d (some way) *
              (expect (D.advance x (T.singletonJoint i choice.1)) V - floor i) := by
        rintro _ rfl choice regular
        exact (worths i h x d acts).1 way choice regular
      exact moved here choice regular
  · rw [average none (read := V) (fun same _ _ => programValue_congr D.toOutline laws.alone ends
      source.strategy stakes.spot same) fun h x d acts here => ?_, laws.turnValue_strategy]
    have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h.trace = info),
        expect ((h.follow (E.singletonJoint i (D.silence i info).1)).bind
            (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) =
          floor i + send d none * (V x - floor i) := by
      rintro _ rfl
      rw [info acts here] at never
      exact (worths i h x d acts).2.1 never
    exact moved here
  · rw [once]
    refine (expect_congr_on_support fun h member => ?_).trans (expect_constant _ (floor i))
    obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
    have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h.1.trace = info),
        expect ((h.1.follow (E.singletonJoint i (D.silence i info).1)).bind
            (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) = floor i := by
      rintro _ rfl
      rw [info acts h.2] at used
      exact (worths i h.1 x d acts).2.2.1 used
    exact moved h.2
  · rw [once]
    refine (expect_congr_on_support fun h member => ?_).trans (expect_constant _ (floor i))
    obtain ⟨x, d, acts⟩ := follows.acting_of_belief own member
    have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h.1.trace = info)
        (choice : N.Choice i info), D.Stray i info choice →
        expect ((h.1.follow (E.singletonJoint i choice.1)).bind
          (N.runBehavioralTerminalFrom ends' target.strategy)) (payoff' i) = floor i := by
      rintro _ rfl choice stray
      exact (worths i h.1 x d acts).2.2.2 choice stray
    exact moved h.2 choice stray

/-- What the player can expect at a turn, if the program is played optimally. -/
private theorem exists_values (stakes : D.Stakes payoff payoff' floor)
    (remembers : M.DecisionRecall) (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories)
    (optimal : ∀ i (site : M.InformationSite i) law, source.gain ends payoff site law ≤ 0) :
    ∃ factor : D.Key → Option D.Way → ℝ, (∀ key o, 0 ≤ factor key o ∧ factor key o ≤ 1) ∧
      ∀ i (site : N.InformationSite i), D.Own i site.1 → ∃ surplus : ℝ, 0 ≤ surplus ∧
        (∀ way, D.prompt (D.key i site.1) = some way →
          factor (D.key i site.1) (some way) = 1) ∧
        (∀ o, target.onceValue ends' (payoff' i) site (D.component source.strategy i site.1 o) =
          floor i + factor (D.key i site.1) o * surplus) ∧
        target.onceValue ends' (payoff' i) site (target.strategy i site.1) = floor i +
          expect (lottery (D.key i site.1)) (factor (D.key i site.1)) * surplus ∧
        ∀ choice, target.onceValue ends' (payoff' i) site (PMF.pure choice) = floor i ∨
          ∃ o, target.onceValue ends' (payoff' i) site (PMF.pure choice) ≤
            floor i + factor (D.key i site.1) o * surplus := by
  classical
  obtain ⟨factor, between, turns⟩ := follows.exists_factor stakes remembers remembers' ends ends'
  refine ⟨factor, between, fun i site own => ?_⟩
  obtain ⟨first, sends, waits, gives, strays⟩ := turns i site own
  let law := source.strategy i (D.view i site.1)
  let decision : M.InformationSite i := ⟨_, laws.isDecisionInfo own⟩
  set best := laws.turnValue source ends payoff own law with isBest
  have worse (choice) : laws.turnValue source ends payoff own (PMF.pure choice) ≤ best := by
    have := optimal i decision (PMF.pure choice)
    rwa [source.gain_eq_onceValue_sub, sub_nonpos] at this
  have used {choice} (member : choice ∈ law.support) :
      laws.turnValue source ends payoff own (PMF.pure choice) = best := by
    have _ : Finite (M.Choice i (D.view i site.1)) :=
      InformationSite.finite_choice M i decision
    have split : best = expect law fun choice =>
        laws.turnValue source ends payoff own (PMF.pure choice) := by
      have := source.onceValue_bind remembers.actsOnceWhereItMatters ends (payoff i) decision
        law PMF.pure
      rwa [PMF.bind_pure] at this
    rw [split]
    exact eq_expect_of_le (fun other _ => (worse other).trans_eq split) member
  have above : floor i ≤ best := follows.floor_le_turnValue stakes remembers ends own worse
  have flat (omitted : omits (D.omission i (D.view i site.1)) law ≠ 0) : best = floor i := by
    cases offered : D.omission i (D.view i site.1) with
    | none => exact (omitted (by rw [offered]; rfl)).elim
    | some choice =>
        rw [offered] at omitted
        exact (used ((PMF.mem_support_iff _ _).mpr omitted)).symm.trans
          (follows.turnValue_omission stakes remembers ends own offered)
  have silence : target.onceValue ends' (payoff' i) site (PMF.pure (D.silence i site.1)) =
      floor i + factor (D.key i site.1) none * (best - floor i) := by
    by_cases never : omits (D.omission i (D.view i site.1)) law = 0
    · exact waits never
    · rw [gives never, flat never, sub_self, mul_zero, add_zero]
  have sent {way choice} (regular : D.omission i (D.view i site.1) ≠ some choice)
      (member : choice ∈ law.support) :
      target.onceValue ends' (payoff' i) site (PMF.pure (D.play i site.1 way choice)) =
        floor i + factor (D.key i site.1) (some way) * (best - floor i) := by
    rw [sends way choice regular, used member]
  have components (o : Option D.Way) :
      target.onceValue ends' (payoff' i) site (D.component source.strategy i site.1 o) =
        floor i + factor (D.key i site.1) o * (best - floor i) := by
    by_cases never : omits (D.omission i (D.view i site.1)) law = 0
    · rw [component, ite_eq_left never]
      cases o with
      | none => exact silence
      | some way =>
          rw [Option.elim_some, show (source.strategy i (D.view i site.1)).map
            (D.play i site.1 way) = law.bind fun choice =>
              PMF.pure (D.play i site.1 way choice) from rfl,
            target.onceValue_bind remembers'.actsOnceWhereItMatters ends' (payoff' i) site]
          refine (expect_congr_on_support fun choice member => ?_).trans (expect_constant _ _)
          refine sent (fun offered => ?_) member
          rw [offered] at never
          exact (PMF.mem_support_iff _ _).mp member never
    · rw [component, ite_eq_right never, silence, flat never, sub_self, mul_zero, mul_zero]
  refine ⟨best - floor i, sub_nonneg.mpr above, first, components, ?_, fun choice => ?_⟩
  · rw [follows.plays i site.1 (laws.asked own), carry_of_own own]
    by_cases never : omits (D.omission i (D.view i site.1)) law = 0
    · have split : (D.decide source.strategy lottery (D.key i site.1) i (D.view i site.1)).map
          (D.respond i site.1) = (lottery (D.key i site.1)).bind
            (D.component source.strategy i site.1) := by
        rw [decide_of_never never, PMF.map_bind]
        refine congrArg _ (funext fun o => ?_)
        rw [component, ite_eq_left never]
        cases o with
        | none => exact PMF.pure_map _ _
        | some way => exact PMF.map_comp _ _ _
      rw [split,
        target.onceValue_bind remembers'.actsOnceWhereItMatters ends' (payoff' i) site]
      simp only [components, mul_comm _ (best - floor i)]
      rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_const_mul
        (payoffIntegrable_of_bounded (C := 1) _ _ fun o => by
          rw [abs_of_nonneg (between _ o).1]
          exact (between _ o).2)), expect_constant, expect_const_mul]
    · rw [show (D.decide source.strategy lottery (D.key i site.1) i (D.view i site.1)).map
          (D.respond i site.1) = (D.decide source.strategy lottery (D.key i site.1) i
            (D.view i site.1)).bind fun decided => PMF.pure (D.respond i site.1 decided) from rfl,
        target.onceValue_bind remembers'.actsOnceWhereItMatters ends' (payoff' i) site,
        flat never,
        sub_self, mul_zero, add_zero]
      refine (expect_congr_on_support fun decided member => ?_).trans (expect_constant _ (floor i))
      rcases decided with _ | ⟨way, choice⟩
      · exact gives never
      · obtain ⟨regular, _, chosen⟩ := mem_decision member
        exact (sent regular chosen).trans (by rw [flat never, sub_self, mul_zero, add_zero])
  · by_cases stray : D.Stray i site.1 choice
    · exact .inl (strays choice stray)
    refine .inr ?_
    by_cases still : choice = D.silence i site.1
    · subst choice
      exact ⟨none, silence.le⟩
    · obtain ⟨way, carried, regular, rfl⟩ : ∃ way carried,
          D.omission i (D.view i site.1) ≠ some carried ∧ D.play i site.1 way carried = choice := by
        by_contra never
        exact stray ⟨still, fun _ way carried regular same => never ⟨way, carried, regular, same⟩⟩
      refine ⟨some way, (sends way carried regular).trans_le ?_⟩
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right (worse carried) _)
        (between _ _).1)

omit [∀ i, DecidableEq (M.InfoState i)] [Finite T.History] in
/-- Without a turn no choice is a gain: a player who could break the silence has nothing left to
lose. -/
theorem gain_nonpos_of_idle (stakes : D.Stakes payoff payoff' floor)
    (ends' : E.WellFoundedHistories) {i : ι} {site : N.InformationSite i} (asked : D.Asked i site.1)
    (idle : ¬ D.Own i site.1) (choice : N.Choice i site.1) :
    target.gain ends' payoff' site (PMF.pure choice) ≤ 0 := by
  have silent := (follows.plays i site.1 asked).trans (carry_of_not_own idle)
  by_cases still : choice = D.silence i site.1
  · rw [still, ← silent, target.gain_strategy]
  · have lost (h : N.InformationHistory i site.1) : Lost (payoff' i) (floor i) h.1 := by
      obtain ⟨h₀, x, d, placed, running, active, turn, same⟩ :=
        (laws.own_or_idle asked).resolve_left idle
      have moved : ∀ {info : N.InfoState i} (_ : N.infoOf i h₀.trace = info)
          (choice : N.Choice i info), choice ≠ D.silence i info → ∀ later : E.History,
          N.infoOf i later.trace = info → Lost (payoff' i) (floor i) later := by
        rintro _ rfl choice loud later here
        exact stakes.idles placed running active turn choice loud here
      exact moved same choice still h.1 h.2
    have settled (law : PMF (N.Choice i site.1)) :
        target.onceValue ends' (payoff' i) site law = floor i := by
      rw [BehavioralAssessment.onceValue, target.continuationContext_value,
        expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
      exact (expect_congr_on_support fun h _ => (lost h).value ends' _).trans
        (expect_constant _ _)
    rw [target.gain_eq_onceValue_sub, settled, settled, sub_self]

/-- **No choice at a turn is a gain**, if none is in the program and the lotteries are
undominated: at a key without a prompt way, a way that is nowhere worse than the lottery
is nowhere better. -/
theorem gain_nonpos (stakes : D.Stakes payoff payoff' floor) (remembers : M.DecisionRecall)
    (remembers' : N.DecisionRecall) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories)
    (optimal : ∀ i (site : M.InformationSite i) law, source.gain ends payoff site law ≤ 0)
    (undominated : ∀ key o, D.prompt key = none →
      (∀ i (site : N.InformationSite i), D.Own i site.1 → D.key i site.1 = key →
        0 ≤ target.gain ends' payoff' site (D.component source.strategy i site.1 o)) →
      ∀ i (site : N.InformationSite i), D.Own i site.1 → D.key i site.1 = key →
        target.gain ends' payoff' site (D.component source.strategy i site.1 o) ≤ 0)
    {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) (choice : N.Choice i site.1) :
    target.gain ends' payoff' site (PMF.pure choice) ≤ 0 := by
  obtain ⟨factor, between, turns⟩ :=
    follows.exists_values stakes remembers remembers' ends ends' optimal
  have ways (o : Option D.Way) :
      target.gain ends' payoff' site (D.component source.strategy i site.1 o) ≤ 0 := by
    by_cases better : factor (D.key i site.1) o ≤
        expect (lottery (D.key i site.1)) (factor (D.key i site.1))
    · obtain ⟨surplus, above, _, components, now, _⟩ := turns i site own
      rw [target.gain_eq_onceValue_sub, components, now]
      linarith [mul_le_mul_of_nonneg_right better above]
    · cases prompt : D.prompt (D.key i site.1) with
      | none =>
          refine undominated _ o prompt (fun j other own' same => ?_) i site own rfl
          obtain ⟨surplus, above, _, components, now, _⟩ := turns j other own'
          rw [target.gain_eq_onceValue_sub, components, now, same]
          linarith [mul_le_mul_of_nonneg_right (not_le.mp better).le above]
      | some way =>
          obtain ⟨_, _, first, _⟩ := turns i site own
          refine (better ?_).elim
          rw [follows.prompt _ way prompt, expect_pure, first way prompt]
          exact (between _ o).2
  obtain ⟨surplus, above, _, components, now, choices⟩ := turns i site own
  rcases choices choice with same | ⟨o, below⟩
  · rw [target.gain_eq_onceValue_sub, now, same]
    linarith [mul_nonneg (expect_nonneg (lottery (D.key i site.1)) _
      fun o _ => (between (D.key i site.1) o).1) above]
  · refine le_trans ?_ (ways o)
    rw [target.gain_eq_onceValue_sub, target.gain_eq_onceValue_sub, components]
    exact sub_le_sub_right below _

end Follows

end GameTheory.Protocol.InformationModel.Delivery
