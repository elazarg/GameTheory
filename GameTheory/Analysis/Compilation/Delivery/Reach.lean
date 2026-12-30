module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Preservation

@[expose] public section

/-! # Every history of the program is played

Every decision of the program comes up in the delivered game, at a first chance
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_first_turn`). And what a record
allows, happens with it: if a record occurs, then it occurs with each history of the
program that it fits (`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_place`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

/-- **A record occurs with every history of the program that it fits**, up to what does not matter
of the history. -/
theorem Laws.exists_place [Finite E.History] [Finite D.Way] (laws : D.Laws)
    {program : (i : ι) → M.BehavioralPolicy i}
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    {h : E.History} {x y : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (fits : D.Fits y d) : ∃ h' y', D.place h' = some (y', d) ∧ D.spot y' = D.spot y := by
  classical
  let _ : Fintype D.Way := Fintype.ofFinite _
  let lottery : D.Key → PMF (Option D.Way) := fun _ => uniformLaw (Option D.Way)
  have waits (key : D.Key) : lottery key none ≠ 0 := mem_support_uniformLaw none
  obtain ⟨weight, factors⟩ := laws.exists_weight mixed waits h.trace.length
  have reached := laws.chainLaw_ne_zero mixed (fun _ => mem_support_uniformLaw) placed
  have used : weight d ≠ 0 := fun zero => by
    have mass := factors x d (laws.fits placed)
    rw [zero, zero_mul, mul_zero, map_sketch_apply] at mass
    exact reached ((Set.indicator_of_mem (show x ∈ {y | D.spot y = D.spot x} from rfl) _).symm.trans
      (tsum_eq_zero_iff.mp mass x))
  have weighs : D.reach program (D.spot y) ≠ 0 := fun zero =>
    (M.historyReachWeight_pos_of_fullSupport program mixed y).ne' ((Set.indicator_of_mem
      (show y ∈ {z | D.spot z = D.spot y} from rfl) _).symm.trans (tsum_eq_zero_iff.mp zero y))
  have mass := (factors y d fits).trans_ne
    (mul_ne_zero weighs (mul_ne_zero used (held_ne_zero waits y d)))
  rw [map_sketch_apply] at mass
  obtain ⟨y', nonzero⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr mass)
  obtain ⟨same, likely⟩ := Set.indicator_apply_ne_zero.mp nonzero
  obtain ⟨h', here⟩ := laws.exists_of_chainLaw _ y' d likely
  exact ⟨h', y', here, same⟩

/-- Where an automatic step can arrive. -/
private theorem Laws.exists_passed (laws : D.Laws) {h : E.History} {x y : T.History}
    {d r : D.Record} (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    (idle : D.turn d = none) {p : Passage T D.Record} (chosen : p ∈ (D.passage d).support)
    (arrived : some (y, r) ∈ (p.arrive x (D.advance x T.noop)).support)
    (program : (i : ι) → M.BehavioralPolicy i) :
    ∃ later, D.place later = some (y, r) ∧ later.trace.length = h.trace.length + 1 := by
  refine laws.exists_later program (fun _ => PMF.pure none) placed running ?_
  rw [move_of_idle idle]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨p, chosen, arrived⟩

/-- A player can send every choice but the omission. -/
private theorem Laws.exists_sent (laws : D.Laws) {i : ι} {h : E.History} {x y : T.History}
    {d : D.Record} (acts : D.Acting i h x d) (way : D.Way) {info : M.InfoState i}
    (same : D.view i (N.infoOf i h.trace) = info) {choice : M.Choice i info}
    (regular : D.omission i info ≠ some choice)
    (step : y ∈ (D.advance x (T.singletonJoint i choice.1)).support) :
    ∃ later, D.place later = some (y, D.sent d way y) := by
  subst same
  have member := (PMF.mem_support_map_iff (fun z => some (z, D.sent d way z)) _ _).mpr
    ⟨y, step, rfl⟩
  rw [← laws.plays acts way choice regular, PMF.mem_support_map_iff] at member
  obtain ⟨later, _, here⟩ := member
  exact ⟨later, here⟩

/-- If nothing is late, then the program goes on some time, at a first chance if a player is to
move. -/
private theorem Laws.exists_onward [Finite E.History] (laws : D.Laws)
    (program : (i : ι) → M.BehavioralPolicy i) {h : E.History} {x : T.History}
    {d : D.Record} (running : ¬ T.terminal x.state) (placed : D.place h = some (x, d))
    (onTime : D.late d = none) :
    ∃ h d, D.place h = some (x, d) ∧ D.late d = none ∧ ¬ E.terminal h.state ∧
      ((∃ i way, D.turn d = some i ∧ D.prompt (D.keyOf d) = some way) ∨
        D.turn d = none ∧ ∃ next, .moves next ∈ (D.passage d).support) := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n (h : E.History) d, bound ≤ h.trace.length + n →
      D.place h = some (x, d) → D.late d = none → _ from
    claim bound h d (Nat.le_add_left _ _) placed onTime
  intro n
  induction n with
  | zero =>
      exact fun h d long placed _ =>
        (running (laws.finished placed (bounded _ h.trace long)).1).elim
  | succ n ih =>
      intro h d long placed onTime
      have going : ¬ E.terminal h.state := fun over => running (laws.finished placed over).1
      cases turn : D.turn d with
      | some i =>
          cases first : D.prompt (D.keyOf d) with
          | none => cases onTime.symm.trans (laws.overdue ⟨placed, turn⟩ first)
          | some way => exact ⟨h, d, placed, onTime, going, .inl ⟨i, way, turn, first⟩⟩
      | none =>
          obtain ⟨p, chosen⟩ := (D.passage d).support_nonempty
          have possible : D.Possible x d p := ⟨⟨h, placed, going⟩, .inl ⟨turn, chosen⟩⟩
          cases p with
          | fails =>
              obtain ⟨⟨_, late⟩, _⟩ := laws.fails possible
              cases onTime.symm.trans late
          | drops back next =>
              obtain ⟨⟨_, late⟩, _⟩ := laws.drops possible
              cases onTime.symm.trans late
          | moves next => exact ⟨h, d, placed, onTime, going, .inr ⟨turn, next, chosen⟩⟩
          | stays next =>
              obtain ⟨later, here, longer⟩ := laws.exists_passed placed going turn chosen
                ((PMF.mem_support_pure_iff _ _).mpr rfl) program
              refine ih later _ (by omega) here (by_contra fun late => ?_)
              obtain ⟨j, late⟩ := Option.ne_none_iff_exists'.mp late
              rcases laws.punctual possible ⟨rfl, rfl⟩ late with same | same
              · cases onTime.symm.trans same
              · cases turn.symm.trans same

/-- If a player keeps silent although it could omit its choice, then the choice is omitted at
last. -/
private theorem Laws.exists_dropped [Finite E.History] (laws : D.Laws)
    (program : (i : ι) → M.BehavioralPolicy i) {h : E.History} {x : T.History} {d : D.Record}
    {i : ι} {choice : M.Choice i (M.infoOf i x.trace)} (placed : D.place h = some (x, d))
    (waited : D.waited d ≠ []) (active : T.active x.state i)
    (offered : D.omission i (M.infoOf i x.trace) = some choice) :
    ∃ h y r, D.place h = some (y, r) ∧ D.late r = none ∧
      D.advance x (T.singletonJoint i choice.1) = PMF.pure y := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n (h : E.History) d, bound ≤ h.trace.length + n →
      D.place h = some (x, d) → D.waited d ≠ [] → _ from
    claim bound h d (Nat.le_add_left _ _) placed waited
  intro n
  induction n with
  | zero =>
      intro h d long placed waited
      obtain ⟨_, late, _⟩ := laws.waiting placed waited
      cases (laws.finished placed (bounded _ h.trace long)).2.symm.trans late
  | succ n ih =>
      intro h d long placed waited
      obtain ⟨j, late, _, active'⟩ := laws.waiting placed waited
      obtain rfl := laws.alone active active'
      have going : ¬ E.terminal h.state := fun over => by
        cases (laws.finished placed over).2.symm.trans late
      cases turn : D.turn d with
      | some k =>
          have acts : D.Acting k h x d := ⟨placed, turn⟩
          have kept := (PMF.mem_support_pure_iff (some (x, D.kept d x)) _).mpr rfl
          rw [← laws.silent acts, PMF.mem_support_map_iff] at kept
          obtain ⟨later, member, here⟩ := kept
          obtain ⟨moved, prior⟩ := History.prior_of_mem_follow (N.legal_singletonJoint going
            (fun _ other => laws.alone' other (laws.acting acts).2.1) _) member
          have longer := History.trace_length_of_prior moved prior
          exact ih later _ (by omega) here (by simp [laws.waited_kept acts])
      | none =>
          obtain ⟨p, chosen⟩ := (D.passage d).support_nonempty
          have possible : D.Possible x d p := ⟨⟨h, placed, going⟩, .inl ⟨turn, chosen⟩⟩
          cases p with
          | fails => cases offered.symm.trans ((laws.fails possible).2 _ _)
          | moves next => exact ((laws.chance turn possible).2 _ active).elim
          | stays next =>
              obtain ⟨later, here, longer⟩ := laws.exists_passed placed going turn chosen
                ((PMF.mem_support_pure_iff _ _).mpr rfl) program
              exact ih later _ (by omega) here ((laws.waited_stays turn possible).trans_ne waited)
          | drops back next =>
              obtain ⟨later, here, _⟩ := laws.exists_passed placed going turn chosen
                ((PMF.mem_support_pure_iff _ _).mpr rfl) program
              obtain ⟨other, offered', law⟩ := laws.dropped possible waited active
              obtain rfl := Option.some.inj (offered.symm.trans offered')
              exact ⟨later, _, _, here, (laws.drops possible).2, law⟩

/-- **Every decision of the program comes up, at a first chance.** -/
theorem Laws.exists_first_turn [Finite E.History] (laws : D.Laws) (ends : T.WellFoundedHistories)
    {program : (i : ι) → M.BehavioralPolicy i}
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    (x : T.History) {i : ι} (running : ¬ T.terminal x.state) (active : T.active x.state i) :
    ∃ h d way, D.Acting i h x d ∧ D.prompt (D.keyOf d) = some way := by
  classical
  have reached : ∀ {state} (trace : T.Trace state),
      ∃ h d, D.place h = some (D.settle ⟨state, trace⟩, d) ∧ D.late d = none := by
    intro state trace
    induction trace with
    | start =>
        obtain ⟨d, begins, onTime, _⟩ := laws.start
        refine ⟨E.initHistory, d, ?_, onTime⟩
        change D.place E.initHistory = some (D.settle T.initHistory, d)
        rwa [Outline.settle_of_not_skips (laws.rests begins)]
    | extend prior joint legal realized ih =>
        obtain ⟨h, d, placed, onTime⟩ := ih
        set x : T.History := ⟨_, prior⟩ with isBefore
        set y : T.History := ⟨_, prior.extend joint legal realized⟩ with isAfter
        have moved : y ≠ T.initHistory := fun same => by
          cases congrArg (fun x : T.History => x.trace.length) same
        have step : y ∈ (M.runBehavioralFrom program 1 x).support := by
          refine (PMF.mem_support_iff _ _).mpr fun zero => ?_
          have positive := M.historyReachWeight_pos_of_fullSupport program mixed y
          rw [← reach_mul_step M program (before := x) moved rfl, zero, mul_zero] at positive
          exact positive.false
        by_cases skips : D.skips x
        · obtain ⟨idle, z, forced⟩ := D.forced skips
          rw [M.runBehavioralFrom_one_of_idle program idle.1 idle.2, forced,
            PMF.mem_support_pure_iff] at step
          subst z
          rw [Outline.settle_of_skipped ends ⟨skips, forced⟩] at placed
          exact ⟨h, d, placed, onTime⟩
        rw [Outline.settle_of_not_skips skips] at placed
        have settles {law : PMF T.History} (step : y ∈ law.support) :
            D.settle y ∈ (law.map D.settle).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨y, step, rfl⟩
        obtain ⟨h, d, placed, onTime, going, ⟨i, way, turn, first⟩ | ⟨turn, next, chosen⟩⟩ :=
          laws.exists_onward program legal.1 placed onTime
        · have acts : D.Acting i h x d := ⟨placed, turn⟩
          obtain ⟨_, _, _, active⟩ := laws.acting acts
          rw [M.runBehavioralFrom_one_of_active program legal.1 fun _ other =>
            laws.alone other active, PMF.mem_support_bind_iff] at step
          obtain ⟨choice, _, step⟩ := step
          by_cases offered : D.omission i (M.infoOf i x.trace) = some choice
          · obtain ⟨h', kept⟩ := laws.exists_kept acts
            obtain ⟨h', y', r, here, late, law⟩ := laws.exists_dropped program kept
              (by simp [laws.waited_kept acts]) active offered
            have settled := settles step
            rw [show PMF.map D.settle _ = _ from law, PMF.mem_support_pure_iff] at settled
            subst y'
            exact ⟨h', r, here, late⟩
          · obtain ⟨later, here⟩ :=
              laws.exists_sent acts way (laws.view_eq acts) offered (settles step)
            exact ⟨later, _, here, laws.arrives acts first ⟨y, moved, rfl, rfl⟩⟩
        · have possible : D.Possible x d (.moves next) :=
            ⟨⟨h, placed, going⟩, .inl ⟨turn, chosen⟩⟩
          have still := laws.chance turn possible
          rw [M.runBehavioralFrom_one_of_idle program still.1 still.2] at step
          obtain ⟨later, here, _⟩ := laws.exists_passed placed going turn chosen
            ((PMF.mem_support_map_iff _ _ _).mpr ⟨_, settles step, rfl⟩) program
          refine ⟨later, _, here, by_contra fun late => ?_⟩
          obtain ⟨j, late⟩ := Option.ne_none_iff_exists'.mp late
          rcases laws.punctual possible ⟨⟨y, moved, rfl, rfl⟩, rfl⟩ late with same | same
          · cases onTime.symm.trans same
          · cases turn.symm.trans same
  obtain ⟨h, d, placed, onTime⟩ := reached x.trace
  rw [Outline.settle_of_not_skips fun skips => (D.forced skips).1.2 i active] at placed
  obtain ⟨h, d, placed, onTime, going, ⟨j, way, turn, first⟩ | ⟨turn, next, chosen⟩⟩ :=
    laws.exists_onward program running placed onTime
  · obtain rfl := laws.alone (laws.acting ⟨placed, turn⟩).2.2.2 active
    exact ⟨h, d, way, ⟨placed, turn⟩, first⟩
  · exact ((laws.chance turn ⟨⟨h, placed, going⟩, .inl ⟨turn, chosen⟩⟩).2 i active).elim

end GameTheory.Protocol.InformationModel.Delivery
