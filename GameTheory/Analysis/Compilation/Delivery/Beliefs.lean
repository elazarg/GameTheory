module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Basic
public import GameTheory.Analysis.Protocol.Beliefs.ReachBounds
public import GameTheory.Analysis.Protocol.SequentialRationality

@[expose] public section

/-! # Beliefs in a delivered game factor

If the players of a delivered game follow a program and lotteries that depend on their
keys, then the place moves as a chain
(`GameTheory.Protocol.InformationModel.Delivery.chainLaw`). The probability of a record,
together with what matters of the program's history, is a product of three factors: the
probability of the history in the program, a weight of the record, and the probability that
the player who has sent nothing so far would have sent nothing
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_weight`). The player knows the last
factor. So what it learns from the delivery says nothing about the program beyond what the
program shows.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

variable [E.FiniteMovers]

/-- The law of the place after some number of steps. -/
def placeLaw (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i) (n : ℕ) :
    PMF (Option (T.History × D.Record)) :=
  (N.runBehavioral profile n).map D.place

/-- The game is over at the record. -/
def Over (D : Delivery M N) (d : D.Record) : Prop :=
  ∃ h x, D.place h = some (x, d) ∧ E.terminal h.state

variable [T.FiniteMovers]

/-- After an irregular history, no history is regular. -/
theorem Laws.step_of_irregular (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i)
    {h : E.History} (irregular : D.place h = none) :
    (N.runBehavioralFrom profile 1 h).map D.place = PMF.pure none := by
  by_cases ended : E.terminal h.state
  · rw [N.runBehavioralFrom_of_terminal profile 1 ended, PMF.pure_map, irregular]
  · refine (bind_congr_on_support _ fun later member => ?_).trans (PMF.bind_const _ _)
    obtain ⟨_, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile ended member
    exact congrArg PMF.pure (laws.closed ((congrArg D.place prior).trans irregular))

theorem Laws.step_of_over (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (ended : D.Over d) :
    (N.runBehavioralFrom profile 1 h).map D.place = PMF.pure (some (x, d)) := by
  obtain ⟨h', x', placed', terminal⟩ := ended
  rw [N.runBehavioralFrom_of_terminal profile 1 (laws.over placed' placed terminal), PMF.pure_map,
    placed]

open Classical in
/-- One step of the place. -/
def chain (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) :
    Option (T.History × D.Record) → PMF (Option (T.History × D.Record))
  | none => PMF.pure none
  | some (x, d) => if D.Over d then PMF.pure (some (x, d)) else D.move program lottery x d

/-- The law of the place if everyone follows the program and the lotteries. -/
def chainLaw (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) (n : ℕ) : PMF (Option (T.History × D.Record)) :=
  (fun law => law.bind (D.chain program lottery))^[n] (PMF.pure (D.place E.initHistory))

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem chainLaw_succ (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) (n : ℕ) :
    D.chainLaw program lottery (n + 1) =
      (D.chainLaw program lottery n).bind (D.chain program lottery) :=
  Function.iterate_succ_apply' _ _ _

/-- Where a step of regular play can arrive. -/
theorem Laws.exists_later (laws : D.Laws) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) {h : E.History} {x : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    {place : Option (T.History × D.Record)}
    (member : place ∈ (D.move program lottery x d).support) :
    ∃ later, D.place later = place ∧ later.trace.length = h.trace.length + 1 := by
  let profile : (i : ι) → N.BehavioralPolicy i := fun i info => D.carry program lottery i info
  rw [← laws.step (profile := profile) (fun _ _ _ => rfl) placed running] at member
  obtain ⟨later, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
  obtain ⟨moved, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile running supported
  exact ⟨later, same, History.trace_length_of_prior moved prior⟩

/-- Where regular play stands with positive probability, there is a history. -/
theorem Laws.exists_of_chainLaw (laws : D.Laws) {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} (n : ℕ) (x : T.History) (d : D.Record)
    (reached : D.chainLaw program lottery n (some (x, d)) ≠ 0) :
    ∃ h, D.place h = some (x, d) := by
  classical
  induction n generalizing x d with
  | zero => exact ⟨_, ((PMF.mem_support_pure_iff _ _).mp reached).symm⟩
  | succ n ih =>
      rw [← PMF.mem_support_iff, chainLaw_succ, PMF.mem_support_bind_iff] at reached
      obtain ⟨_ | ⟨x₀, d₀⟩, earlier, member⟩ := reached
      · cases (PMF.mem_support_pure_iff _ _).mp member
      obtain ⟨h, placed⟩ := ih x₀ d₀ earlier
      rw [chain] at member
      split_ifs at member with ended
      · cases (PMF.mem_support_pure_iff _ _).mp member
        exact ⟨h, placed⟩
      · obtain ⟨later, here, _⟩ := laws.exists_later program lottery placed
          (fun over => ended ⟨h, x₀, placed, over⟩) member
        exact ⟨later, here⟩

/-- What matters of a place. -/
def sketch (D : Delivery M N) : Option (T.History × D.Record) → Option (D.Spot × D.Record) :=
  Option.map fun place => (D.spot place.1, place.2)

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem map_sketch_apply (law : PMF (Option (T.History × D.Record))) (s : D.Spot) (d : D.Record) :
    law.map D.sketch (some (s, d)) =
      ∑' x, {x | D.spot x = s}.indicator (fun x => law (some (x, d))) x := by
  classical
  rw [PMF.map_apply, tsum_option, sketch, Option.map_none, ite_eq_right (by simp), zero_add,
    tsum_prod']
  refine tsum_congr fun x => ?_
  refine (tsum_eq_single d fun other different => ite_eq_right fun same =>
    different (congrArg Prod.snd (Option.some.inj same)).symm).trans ?_
  by_cases here : D.spot x = s
  · rw [Set.indicator_of_mem (show x ∈ {x | D.spot x = s} from here)]
    exact ite_eq_left (by rw [← here])
  · rw [Set.indicator_of_notMem (show x ∉ {x | D.spot x = s} from here)]
    exact ite_eq_right fun same => here (congrArg Prod.fst (Option.some.inj same)).symm

/-- The probability that the player who is late, if there is one, would have sent nothing. -/
def held (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) (x : T.History) (d : D.Record) : ℝ≥0∞ :=
  unsent (rest lottery (D.waited d)) (D.omitted program x d)

section Held

variable {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem held_of_nil {x : T.History} {d : D.Record} (fresh : D.waited d = []) :
    D.held program lottery x d = 1 := by
  rw [held, fresh]
  exact unsent_one

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem omitted_of_late {x : T.History} {d : D.Record} {i : ι} (late : D.late d = some i) :
    D.omitted program x d =
      omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace)) := by
  rw [omitted, late, Option.elim_some]

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem omitted_le_one (x : T.History) (d : D.Record) : D.omitted program x d ≤ 1 := by
  unfold omitted
  cases D.late d with
  | none => exact zero_le_one
  | some i => exact omits_le_one _ _

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem rest_ne_zero (waits : ∀ key, lottery key none ≠ 0) (keys : List D.Key) :
    rest lottery keys ≠ 0 := by
  induction keys with
  | nil => exact one_ne_zero
  | cons key keys ih => exact mul_ne_zero (waits key) ih

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem held_ne_zero (waits : ∀ key, lottery key none ≠ 0) (x : T.History) (d : D.Record) :
    D.held program lottery x d ≠ 0 :=
  ((pos_iff_ne_zero.mpr (rest_ne_zero waits (D.waited d))).trans_le rest_le_unsent).ne'

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem held_ne_top (x : T.History) (d : D.Record) : D.held program lottery x d ≠ ⊤ :=
  unsent_ne_top (rest_le_one _ _) (omitted_le_one x d)

/-- Whoever is late knows whether it would have sent something. -/
theorem Laws.held_congr (laws : D.Laws) {h : E.History} {x y : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) (same : D.spot x = D.spot y) :
    D.held program lottery x d = D.held program lottery y d := by
  by_cases fresh : D.waited d = []
  · rw [held_of_nil fresh, held_of_nil fresh]
  · obtain ⟨i, late, _, active⟩ := laws.waiting placed fresh
    rw [held, held, omitted_of_late late, omitted_of_late late, D.info same active]

/-- At a turn the player itself is the one who may have sent nothing, and it knows how likely
that is. -/
theorem Laws.held_of_info (laws : D.Laws) {i : ι} {h : E.History} {x y : T.History} {d : D.Record}
    (acts : D.Acting i h x d) (alike : M.infoOf i y.trace = M.infoOf i x.trace) :
    D.held program lottery y d = unsent (rest lottery (D.before (D.keyOf d)))
      (omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace))) := by
  rw [laws.before_eq acts]
  by_cases fresh : D.waited d = []
  · rw [held_of_nil fresh, fresh]
    exact unsent_one.symm
  · obtain ⟨j, late, _, active⟩ := laws.waiting acts.1 fresh
    obtain rfl := laws.alone active (laws.acting acts).2.2.2
    rw [held, omitted_of_late late, alike]

/-- As long as a player keeps silent, the same player is late. -/
theorem Laws.late_congr (laws : D.Laws) {h h' : E.History} {x : T.History} {d r : D.Record}
    (placed : D.place h = some (x, d)) (placed' : D.place h' = some (x, r))
    (waited : D.waited d ≠ []) (waited' : D.waited r ≠ []) : D.late r = D.late d := by
  obtain ⟨i, late, _, active⟩ := laws.waiting placed waited
  obtain ⟨j, late', _, active'⟩ := laws.waiting placed' waited'
  rw [late, late', laws.alone active active']

/-- Nothing changes about it in an automatic step. -/
theorem Laws.held_stays (laws : D.Laws) {h h' : E.History} {x : T.History} {d r : D.Record}
    (placed : D.place h = some (x, d)) (placed' : D.place h' = some (x, r))
    (same : D.waited r = D.waited d) :
    D.held program lottery x r = D.held program lottery x d := by
  by_cases fresh : D.waited d = []
  · rw [held_of_nil fresh, held_of_nil (same.trans fresh)]
  · rw [held, held, omitted, omitted, same,
      laws.late_congr placed placed' fresh (same.trans_ne fresh)]

omit [T.FiniteMovers] [E.FiniteMovers] in
theorem omitted_congr {x : T.History} {d r : D.Record} (same : D.late r = D.late d) :
    D.omitted program x r = D.omitted program x d := by
  rw [omitted, omitted, same]

/-- A player can keep silent at its turn. -/
theorem Laws.exists_kept (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) : ∃ h', D.place h' = some (x, D.kept d x) := by
  have moved := laws.silent acts
  have member := (PMF.mem_support_pure_iff (some (x, D.kept d x)) _).mpr rfl
  rw [← moved, PMF.mem_support_map_iff] at member
  obtain ⟨later, _, here⟩ := member
  exact ⟨later, here⟩

/-- Silence at a turn. -/
theorem Laws.held_kept (laws : D.Laws) {i : ι} {h h' : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) (placed' : D.place h' = some (x, D.kept d x)) :
    D.held program lottery x (D.kept d x) = D.held program lottery x d *
      D.decide program lottery (D.keyOf d) i (M.infoOf i x.trace) none := by
  have waited := laws.waited_kept acts
  obtain ⟨j, late, _, active⟩ := laws.waiting placed' (by simp [waited])
  obtain rfl := laws.alone active (laws.acting acts).2.2.2
  rw [laws.held_of_info acts rfl, decide, unsent_mul_decision_none (rest_le_one _ _), held,
    omitted_of_late late, waited, laws.before_eq acts, mul_comm (rest lottery (D.waited d))]
  rfl

end Held

open Classical in
/-- How much of the weight of a history a passage brings to a place. -/
def brings (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) (d : D.Record) (x : T.History)
    (place : D.Spot × D.Record) : Passage T D.Record → ℝ≥0∞
  | .stays next => if (D.spot x, next x) = place then D.held program lottery x (next x) else 0
  | p => D.flow program (rest lottery (D.waited d)) d x place p

/-- One step out of a record is made of passages, each with its own chance. -/
structure Splits (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) (d : D.Record) {J : Type*} (chance : J → ℝ≥0∞)
    (passage : J → Passage T D.Record) : Prop where
  possible : ∀ {j}, chance j ≠ 0 → ∀ {h x}, D.place h = some (x, d) → D.Possible x d (passage j)
  stays : ∀ {j}, chance j ≠ 0 → ∀ {h x next}, D.place h = some (x, d) →
    passage j = .stays next → ∃ h', D.place h' = some (x, next x)
  steps : ∀ {h x}, D.place h = some (x, d) → ∀ place, D.held program lottery x d *
      (D.move program lottery x d).map D.sketch (some place) =
    ∑' j, chance j * D.brings program lottery d x place (passage j)

section Shares

variable {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
  {d d' : D.Record} {p : Passage T D.Record}

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem tell_congr {next : T.History → D.Record}
    (even : ∀ {x y}, D.spot x = D.spot y → next x = next y) {law law' : PMF T.History}
    (same : law.map D.spot = law'.map D.spot) :
    law.map (fun y => (D.spot y, next y)) = law'.map fun y => (D.spot y, next y) :=
  map_congr_of_factors D.spot _ same fun here => by rw [here, even here]

/-- What a passage brings depends only on what matters. -/
theorem Laws.brings_congr (laws : D.Laws) {h : E.History} {x y : T.History}
    (placed : D.place h = some (x, d)) (possible : D.Possible x d p)
    (stays : ∀ next, p = .stays next → ∃ h', D.place h' = some (x, next x))
    (same : D.spot x = D.spot y) (place : D.Spot × D.Record) :
    D.brings program lottery d x place p = D.brings program lottery d y place p := by
  have even := laws.even possible
  cases p with
  | fails => rfl
  | stays next =>
      obtain ⟨h', placed'⟩ := stays next rfl
      rw [brings, brings, ← even same, ← same, laws.held_congr placed' same]
  | drops back next =>
      have fits := laws.fits placed
      obtain ⟨spots, nexts⟩ := even fits (laws.fits_spot same fits) same
      have held := laws.held_congr (program := program) (lottery := lottery) placed same
      simp only [Delivery.held] at held
      simp only [brings, flow, held]
      rw [show (D.spot (back x), next (back x)) = (D.spot (back y), next (back y)) from
        Prod.ext spots nexts]
  | moves next =>
      cases turn : D.turn d with
      | none =>
          simp only [brings, flow, turn, Option.elim_none]
          rw [tell_congr even (Outline.advance_chance same (laws.chance turn possible))]
      | some i =>
          obtain ⟨_, _, running, active⟩ := laws.acting ⟨placed, turn⟩
          simp only [brings, flow, turn, Option.elim_some, sending,
            fun action => tell_congr even (Outline.advance_step same running active action)]
          rw [D.info same active]

/-- A place that a passage brings weight to has not waited, unless the program stayed. -/
theorem Laws.waited_of_brings (laws : D.Laws) {h : E.History} {x : T.History} {s : D.Spot}
    (placed : D.place h = some (x, d)) (possible : D.Possible x d p)
    (moves : ∀ next, p ≠ .stays next)
    (brought : D.brings program lottery d x (s, d') p ≠ 0) : D.waited d' = [] := by
  classical
  cases p with
  | fails => exact (brought rfl).elim
  | stays next => exact (moves next rfl).elim
  | drops back next =>
      by_cases here : (D.spot (back x), next (back x)) = (s, d')
      · obtain rfl : next (back x) = d' := congrArg Prod.snd here
        exact laws.waited_drops possible
      · exact (brought (ite_eq_right here)).elim
  | moves next =>
      have arrived : ∃ y, D.Onward x y ∧ next y = d' := by
        cases turn : D.turn d with
        | none =>
            simp only [brings, flow, turn, Option.elim_none] at brought
            obtain ⟨y, member, same⟩ :=
              (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr brought)
            exact ⟨y, laws.onward_of_idle turn possible member, congrArg Prod.snd same⟩
        | some i =>
            simp only [brings, flow, turn, Option.elim_some, sending] at brought
            obtain ⟨choice, nonzero⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr brought)
            split_ifs at nonzero with omission
            · exact (nonzero rfl).elim
            obtain ⟨y, member, same⟩ := (PMF.mem_support_map_iff _ _ _).mp
              ((PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul nonzero))
            obtain ⟨_, _, running, active⟩ := laws.acting ⟨placed, turn⟩
            exact ⟨y, laws.onward running active choice member, congrArg Prod.snd same⟩
      obtain ⟨y, onward, rfl⟩ := arrived
      exact laws.waited_moves possible onward

/-- **A passage keeps the proportions of the program's histories.** -/
theorem Laws.exists_share (laws : D.Laws)
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    (possible : ∀ h x, D.place h = some (x, d) → D.Possible x d p)
    (stays : ∀ h x next, D.place h = some (x, d) → p = .stays next →
      ∃ h', D.place h' = some (x, next x))
    (met : ∀ x, D.Fits x d → ∃ h y, D.place h = some (y, d) ∧ D.spot y = D.spot x)
    (d' : D.Record) :
    ∃ share : ℝ≥0∞, ∀ y, D.Fits y d' → ∑' x, {x | D.Fits x d}.indicator (fun x =>
        M.historyReachWeight program x * D.brings program lottery d x (D.spot y, d') p) x =
      D.reach program (D.spot y) * (share * D.held program lottery y d') := by
  classical
  by_cases some' : ∃ x, D.Fits x d
  swap
  · exact ⟨0, fun y _ => by
      rw [zero_mul, mul_zero, tsum_eq_zero_iff]
      exact fun x => Set.indicator_of_notMem (fun fits => some' ⟨x, fits⟩) _⟩
  obtain ⟨h₀, x₀, placed₀, _⟩ := met _ some'.choose_spec
  by_cases remains : ∃ next, p = .stays next
  · obtain ⟨next, rfl⟩ := remains
    have even {x y : T.History} : D.spot x = D.spot y → next x = next y :=
      laws.even (possible h₀ x₀ placed₀)
    refine ⟨if ∃ x, D.Fits x d ∧ next x = d' then 1 else 0, fun y fits => ?_⟩
    have onward : (∃ x, D.Fits x d ∧ next x = d') ↔ D.Fits y d ∧ next y = d' := by
      refine ⟨fun ⟨x, fitsBefore, leads⟩ => ?_, fun holds => ⟨y, holds⟩⟩
      obtain ⟨h, x₁, placed, same⟩ := met x fitsBefore
      obtain ⟨x', z, fits', ⟨rfl, leads'⟩, same'⟩ := laws.recalls (possible h x₁ placed)
        ⟨rfl, ((even same).trans leads).symm⟩ fits
      exact ⟨laws.fits_spot same' fits', (even same').symm.trans leads'.symm⟩
    by_cases holds : D.Fits y d ∧ next y = d'
    · rw [ite_eq_left (onward.mpr holds), one_mul, reach, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      by_cases same : D.spot x = D.spot y
      · have fitted := laws.fits_spot same.symm holds.1
        obtain ⟨h, x₁, placed, same₁⟩ := met x fitted
        obtain ⟨h', placed'⟩ := stays h x₁ next placed rfl
        rw [Set.indicator_of_mem (show x ∈ {x | D.Fits x d} from fitted),
          Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot y} from same), brings,
          ite_eq_left (by rw [same, even same, holds.2]), ← even same₁,
          ← laws.held_congr placed' same₁, laws.held_congr placed' (same₁.trans same),
          even (same₁.trans same), holds.2]
      · rw [Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot y} from same), zero_mul]
        refine Set.indicator_apply_eq_zero.mpr fun _ => ?_
        rw [brings, ite_eq_right fun here => same (congrArg Prod.fst here), mul_zero]
    · rw [ite_eq_right (mt onward.mp holds), zero_mul, mul_zero, tsum_eq_zero_iff]
      refine fun x => Set.indicator_apply_eq_zero.mpr fun fitted => ?_
      rw [brings, ite_eq_right fun here => holds ?_, mul_zero]
      have same : D.spot x = D.spot y := congrArg Prod.fst here
      exact ⟨laws.fits_spot same fitted, (even same).symm.trans (congrArg Prod.snd here)⟩
  · have moves : ∀ next, p ≠ .stays next := fun next same => remains ⟨next, same⟩
    obtain ⟨share, shares⟩ := laws.mixes mixed (possible h₀ x₀ placed₀) met moves
      (rest lottery (D.waited d)) (rest_le_one _ _) (fun none => by rw [none]; rfl) d'
    have flows (x : T.History) (place : D.Spot × D.Record) :
        D.brings program lottery d x place p =
          D.flow program (rest lottery (D.waited d)) d x place p := by
      cases p with
      | stays next => exact (moves next rfl).elim
      | _ => rfl
    by_cases fresh : D.waited d' = []
    · refine ⟨share, fun y fits => ?_⟩
      rw [held_of_nil fresh, mul_one, ← shares y fits]
      simp only [flows]
    · refine ⟨0, fun y _ => ?_⟩
      rw [zero_mul, mul_zero, tsum_eq_zero_iff]
      refine fun x => Set.indicator_apply_eq_zero.mpr fun fitted => ?_
      obtain ⟨h, x₁, placed, same⟩ := met x fitted
      by_contra nonzero
      refine fresh (laws.waited_of_brings (program := program) (lottery := lottery)
        (s := D.spot y) placed (possible h x₁ placed) moves ?_)
      rw [laws.brings_congr placed (possible h x₁ placed)
        (fun next still => (moves next still).elim) same]
      exact right_ne_zero_of_mul nonzero

/-- The weight that one record sends on, when the weight before factors. -/
theorem Laws.exists_carried (laws : D.Laws)
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    (waits : ∀ key, lottery key none ≠ 0) {law : PMF (Option (T.History × D.Record))}
    (placed : ∀ x, law (some (x, d)) ≠ 0 → ∃ h, D.place h = some (x, d)) {weight : ℝ≥0∞}
    (factors : ∀ x, D.Fits x d → law.map D.sketch (some (D.spot x, d)) =
      D.reach program (D.spot x) * (weight * D.held program lottery x d))
    (positive : weight ≠ 0) {J : Type*} {chance : J → ℝ≥0∞} {passage : J → Passage T D.Record}
    (splits : D.Splits program lottery d chance passage) (d' : D.Record) :
    ∃ share : ℝ≥0∞, ∀ y, D.Fits y d' → ∑' x, law (some (x, d)) *
        (D.move program lottery x d).map D.sketch (some (D.spot y, d')) =
      D.reach program (D.spot y) * (share * D.held program lottery y d') := by
  classical
  have reaches (x : T.History) : D.reach program (D.spot x) ≠ 0 := fun zero =>
    (M.historyReachWeight_pos_of_fullSupport program mixed x).ne'
      ((Set.indicator_of_mem (show x ∈ {y | D.spot y = D.spot x} from rfl) _).symm.trans
        (tsum_eq_zero_iff.mp zero x))
  have met (x : T.History) (fits : D.Fits x d) :
      ∃ h y, D.place h = some (y, d) ∧ D.spot y = D.spot x := by
    have mass : law.map D.sketch (some (D.spot x, d)) ≠ 0 := by
      rw [factors x fits]
      exact mul_ne_zero (reaches x) (mul_ne_zero positive (held_ne_zero waits x d))
    rw [map_sketch_apply] at mass
    obtain ⟨y, nonzero⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr mass)
    obtain ⟨same, reached⟩ := Set.indicator_apply_ne_zero.mp nonzero
    obtain ⟨h, here⟩ := placed y reached
    exact ⟨h, y, here, same⟩
  let step (x : T.History) (place : D.Spot × D.Record) : ℝ≥0∞ :=
    (D.move program lottery x d).map D.sketch (some place)
  let brought (x : T.History) (place : D.Spot × D.Record) : ℝ≥0∞ :=
    ∑' j, chance j * D.brings program lottery d x place (passage j)
  have congr {h : E.History} {x y : T.History} (here : D.place h = some (x, d))
      (same : D.spot x = D.spot y) (place : D.Spot × D.Record) :
      brought x place = brought y place := by
    refine tsum_congr fun j => ?_
    by_cases never : chance j = 0
    · rw [never, zero_mul, zero_mul]
    · rw [laws.brings_congr here (splits.possible never here)
        (fun next still => splits.stays never here still) same]
  have transfer (place : D.Spot × D.Record) : ∑' x, law (some (x, d)) * step x place =
      weight * ∑' x, {x | D.Fits x d}.indicator
        (fun x => M.historyReachWeight program x * brought x place) x := by
    rw [← tsum_fibers D.spot, ← tsum_fibers D.spot
      ({x | D.Fits x d}.indicator fun x => M.historyReachWeight program x * brought x place),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s => ?_
    by_cases fitting : ∃ x, D.Fits x d ∧ D.spot x = s
    · obtain ⟨x₀, fits₀, rfl⟩ := fitting
      obtain ⟨h₁, x₁, here₁, same₁⟩ := met x₀ fits₀
      have nonzero := held_ne_zero (program := program) waits x₁ d
      have finite := held_ne_top (program := program) (lottery := lottery) x₁ d
      let factor := (D.held program lottery x₁ d)⁻¹ * brought x₁ place
      have before : ∑' x, {x | D.spot x = D.spot x₀}.indicator
            (fun x => law (some (x, d)) * step x place) x =
          law.map D.sketch (some (D.spot x₀, d)) * factor := by
        rw [map_sketch_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun x => ?_
        by_cases same : D.spot x = D.spot x₀
        · rw [Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot x₀} from same),
            Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot x₀} from same)]
          by_cases zero : law (some (x, d)) = 0
          · rw [zero, zero_mul, zero_mul]
          · obtain ⟨h, here⟩ := placed x zero
            have alike := same₁.trans same.symm
            refine congrArg _ ?_
            rw [show factor = (D.held program lottery x₁ d)⁻¹ * brought x₁ place from rfl,
              congr here₁ alike, show brought x place = _ from (splits.steps here place).symm,
              laws.held_congr here₁ alike, ← mul_assoc,
              ENNReal.inv_mul_cancel (held_ne_zero waits x d) (held_ne_top x d), one_mul]
        · rw [Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot x₀} from same),
            Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot x₀} from same), zero_mul]
      rw [before, factors x₀ fits₀, ← laws.held_congr here₁ same₁]
      calc _ = weight * (D.reach program (D.spot x₀) * ((D.held program lottery x₁ d *
              (D.held program lottery x₁ d)⁻¹) * brought x₁ place)) := by ring
        _ = weight * (D.reach program (D.spot x₀) * brought x₁ place) := by
            rw [ENNReal.mul_inv_cancel nonzero finite, one_mul]
        _ = _ := by
            rw [reach, ← ENNReal.tsum_mul_right]
            refine congrArg _ (tsum_congr fun x => ?_)
            by_cases same : D.spot x = D.spot x₀
            · rw [Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot x₀} from same),
                Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot x₀} from same),
                Set.indicator_of_mem (show x ∈ {x | D.Fits x d} from
                  laws.fits_spot same.symm fits₀), congr here₁ (same₁.trans same.symm)]
            · rw [Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot x₀} from same),
                Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot x₀} from same), zero_mul]
    · rw [tsum_eq_zero_iff.mpr, tsum_eq_zero_iff.mpr, mul_zero]
      · exact fun x => Set.indicator_apply_eq_zero.mpr fun same =>
          Set.indicator_of_notMem (fun fits => fitting ⟨x, fits, same⟩) _
      · refine fun x => Set.indicator_apply_eq_zero.mpr fun same => ?_
        have never : law (some (x, d)) = 0 := by
          by_contra reached
          obtain ⟨h, here⟩ := placed x reached
          exact fitting ⟨x, laws.fits here, same⟩
        rw [never, zero_mul]
  have shares (j : J) : ∃ share : ℝ≥0∞, ∀ y, D.Fits y d' →
      chance j * ∑' x, {x | D.Fits x d}.indicator (fun x => M.historyReachWeight program x *
        D.brings program lottery d x (D.spot y, d') (passage j)) x =
      D.reach program (D.spot y) * (share * D.held program lottery y d') := by
    by_cases never : chance j = 0
    · exact ⟨0, fun y _ => by rw [never, zero_mul, zero_mul, mul_zero]⟩
    · obtain ⟨share, holds⟩ :=
        laws.exists_share mixed (fun _ _ => splits.possible never)
          (fun _ _ _ => splits.stays never) met d'
      exact ⟨chance j * share, fun y fits => by rw [holds y fits]; ring⟩
  choose share holds using shares
  refine ⟨weight * ∑' j, share j, fun y fits => ?_⟩
  rw [show (∑' x, law (some (x, d)) * (D.move program lottery x d).map D.sketch
    (some (D.spot y, d'))) = _ from transfer (D.spot y, d')]
  calc _ = weight * ∑' j, chance j * ∑' x, {x | D.Fits x d}.indicator (fun x =>
          M.historyReachWeight program x *
            D.brings program lottery d x (D.spot y, d') (passage j)) x := by
        refine congrArg _ ?_
        simp only [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun x => ?_
        by_cases fitted : D.Fits x d
        · simp only [Set.indicator_of_mem (show x ∈ {x | D.Fits x d} from fitted), brought,
            ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => mul_left_comm _ _ _
        · simp only [Set.indicator_of_notMem (show x ∉ {x | D.Fits x d} from fitted), mul_zero,
            tsum_zero]
    _ = _ := by
        rw [tsum_congr fun j => holds j y fits, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        ring

omit [E.FiniteMovers] [T.FiniteMovers] in
/-- The place after an automatic passage. -/
theorem arrive_sketch (x : T.History) (law : PMF T.History) (place : D.Spot × D.Record) :
    (p.arrive x law).map D.sketch (some place) = match p with
      | .fails => 0
      | .stays next => PMF.pure (D.spot x, next x) place
      | .moves next => law.map (fun y => (D.spot y, next y)) place
      | .drops back next => PMF.pure (D.spot (back x), next (back x)) place := by
  classical
  cases p with
  | fails => simp [Passage.arrive, sketch, PMF.pure_map]
  | stays next | drops back next =>
      simp [Passage.arrive, sketch, PMF.pure_map, PMF.pure_apply]
  | moves next =>
      rw [Passage.arrive, PMF.map_comp]
      change law.map (some ∘ fun y => (D.spot y, next y)) (some place) = _
      rw [← PMF.map_comp, pmf_map_apply_of_injective _ (Option.some_injective _)]

/-- An automatic step is made of the passages of its law. -/
theorem Laws.splits_of_idle (laws : D.Laws) (running : ¬ D.Over d) (idle : D.turn d = none) :
    D.Splits program lottery d (D.passage d) fun p => p := by
  classical
  have going {h : E.History} {x : T.History} (placed : D.place h = some (x, d)) :
      ¬ E.terminal h.state := fun over => running ⟨h, x, placed, over⟩
  have possible {p : Passage T D.Record} (chosen : D.passage d p ≠ 0) {h : E.History}
      {x : T.History} (placed : D.place h = some (x, d)) : D.Possible x d p :=
    ⟨⟨h, placed, going placed⟩, .inl ⟨idle, (PMF.mem_support_iff _ _).mpr chosen⟩⟩
  have remains {next : T.History → D.Record} (chosen : D.passage d (.stays next) ≠ 0)
      {h : E.History} {x : T.History} (placed : D.place h = some (x, d)) :
      ∃ h', D.place h' = some (x, next x) := by
    obtain ⟨later, here, _⟩ := laws.exists_later program lottery placed (going placed)
      (place := some (x, next x)) (by
        rw [move_of_idle idle]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, (PMF.mem_support_iff _ _).mpr chosen,
          (PMF.mem_support_pure_iff _ _).mpr rfl⟩)
    exact ⟨later, here⟩
  refine ⟨possible, fun chosen _ _ _ placed same => ?_, fun {h x} placed place => ?_⟩
  · subst same
    exact remains chosen placed
  · rw [move_of_idle idle, PMF.map_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [mul_left_comm, arrive_sketch]
    by_cases never : D.passage d p = 0
    · rw [never, zero_mul, zero_mul]
    refine congrArg _ ?_
    cases p with
    | fails => simp [brings, flow]
    | stays next =>
        obtain ⟨h', here⟩ := remains never placed
        simp only [brings, PMF.pure_apply, mul_ite, mul_one, mul_zero]
        rw [laws.held_stays placed here (laws.waited_stays idle (possible never placed))]
        exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    | drops back next =>
        simp only [brings, flow, PMF.pure_apply, mul_ite, mul_one, mul_zero]
        exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl
    | moves next =>
        have fresh : D.waited d = [] := by
          by_contra waited
          obtain ⟨i, _, _, active⟩ := laws.waiting placed waited
          exact (laws.chance idle (possible never placed)).2 i active
        simp only [brings, flow, idle, Option.elim_none, held_of_nil fresh, one_mul]

/-- At a turn the player keeps silent, or sends in one of the ways. -/
theorem Laws.splits_of_turn (laws : D.Laws) {i : ι} (turn : D.turn d = some i) :
    D.Splits program lottery d
      (fun o : Option D.Way => o.elim 1 fun way =>
        rest lottery (D.before (D.keyOf d)) * lottery (D.keyOf d) (some way))
      (D.act d) := by
  classical
  have acting {h : E.History} {x : T.History} (placed : D.place h = some (x, d)) :
      D.Acting i h x d := ⟨placed, turn⟩
  have share : rest lottery (D.before (D.keyOf d)) ≤ 1 := rest_le_one _ _
  refine ⟨?_, ?_, fun {h x} placed place => ?_⟩
  · exact fun _ _ _ placed => laws.possible_act (acting placed) _
  · rintro (_ | way) _ h x next placed same
    · cases same
      exact laws.exists_kept (acting placed)
    · cases same
  · obtain ⟨h', here⟩ := laws.exists_kept (acting placed)
    rw [move_of_turn turn, PMF.map_bind, PMF.bind_apply, tsum_option, tsum_option, mul_add,
      ← mul_assoc, ← laws.held_kept (acting placed) here]
    refine congrArg₂ _ ?_ ?_
    · simp only [after, sketch, PMF.pure_map, Option.map_some, PMF.pure_apply,
        Option.some.injEq, Option.elim_none, act, brings, one_mul, mul_ite, mul_one, mul_zero,
        eq_comm]
    · rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_congr fun way => ?_
      simp only [Option.elim_some, act, brings, flow, turn, sending, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun choice => ?_
      rw [← mul_assoc, laws.held_of_info (acting placed) rfl, decide,
        unsent_mul_decision_some share]
      have moved := arrive_sketch (D := D) (p := .moves (D.sent d way)) x
        (D.advance x (T.singletonJoint i choice.1)) place
      simp only [Passage.arrive] at moved
      rw [after, moved]
      split_ifs
      · rw [zero_mul, mul_zero]
      · ring

/-- **The probability of a record together with what matters of the program factors.** -/
theorem Laws.exists_weight (laws : D.Laws)
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    (waits : ∀ key, lottery key none ≠ 0) (n : ℕ) :
    ∃ weight : D.Record → ℝ≥0∞, ∀ x d, D.Fits x d →
      (D.chainLaw program lottery n).map D.sketch (some (D.spot x, d)) =
        D.reach program (D.spot x) * (weight d * D.held program lottery x d) := by
  classical
  induction n with
  | zero =>
      obtain ⟨start, begins, _, fresh, only⟩ := laws.start
      refine ⟨fun d => if d = start then 1 else 0, fun x d fits => ?_⟩
      rw [show D.chainLaw program lottery 0 = PMF.pure (D.place E.initHistory) from rfl, begins,
        PMF.pure_map, sketch, Option.map_some, PMF.pure_apply]
      by_cases same : d = start
      · subst same
        obtain rfl := only x fits
        simp only [↓reduceIte]
        rw [held_of_nil fresh, one_mul, mul_one, reach,
          tsum_eq_single T.initHistory fun y different =>
            Set.indicator_of_notMem (fun same => different (only y (laws.fits_spot
              (show D.spot y = _ from same).symm fits))) _]
        exact (historyReachWeight_initHistory M program).symm.trans
          (Set.indicator_of_mem (show T.initHistory ∈ {y | D.spot y = _} from rfl) _).symm
      · simp [same]
  | succ n ih =>
      obtain ⟨weight, factors⟩ := ih
      have onward (d' d : D.Record) : ∃ share : ℝ≥0∞, ∀ y, D.Fits y d' →
          ∑' x, D.chainLaw program lottery n (some (x, d)) *
            (D.chain program lottery (some (x, d))).map D.sketch (some (D.spot y, d')) =
          D.reach program (D.spot y) * (share * D.held program lottery y d') := by
        by_cases ended : D.Over d
        · refine ⟨if d' = d then weight d else 0, fun y fits => ?_⟩
          simp only [chain, ended, ↓reduceIte, PMF.pure_map, sketch, Option.map_some,
            PMF.pure_apply, Option.some.injEq, Prod.mk.injEq]
          by_cases same : d' = d
          · subst same
            rw [ite_eq_left rfl, ← factors y d' fits, map_sketch_apply]
            refine tsum_congr fun x => ?_
            by_cases here : D.spot x = D.spot y
            · rw [Set.indicator_of_mem (show x ∈ {x | D.spot x = D.spot y} from here)]
              simp [here]
            · rw [Set.indicator_of_notMem (show x ∉ {x | D.spot x = D.spot y} from here)]
              simp [Ne.symm here]
          · simp [same]
        simp only [chain, ended, ↓reduceIte]
        by_cases positive : weight d = 0
        · refine ⟨0, fun y _ => ?_⟩
          rw [zero_mul, mul_zero, tsum_eq_zero_iff]
          intro x
          by_cases reached : D.chainLaw program lottery n (some (x, d)) = 0
          · rw [reached, zero_mul]
          · obtain ⟨h, here⟩ := laws.exists_of_chainLaw n x d reached
            have mass := factors x d (laws.fits here)
            rw [positive, zero_mul, mul_zero, map_sketch_apply] at mass
            exact (reached ((Set.indicator_of_mem
              (show x ∈ {y | D.spot y = D.spot x} from rfl) _).symm.trans
                (tsum_eq_zero_iff.mp mass x))).elim
        · cases turn : D.turn d with
          | none =>
              exact laws.exists_carried mixed waits (fun x => laws.exists_of_chainLaw n x d)
                (fun x => factors x d) positive (laws.splits_of_idle ended turn) d'
          | some i =>
              exact laws.exists_carried mixed waits (fun x => laws.exists_of_chainLaw n x d)
                (fun x => factors x d) positive (laws.splits_of_turn turn) d'
      choose share shares using onward
      refine ⟨fun d' => ∑' d, share d' d, fun y d' fits => ?_⟩
      rw [chainLaw_succ, PMF.map_bind, PMF.bind_apply, tsum_option, tsum_prod', tsum_comm]
      rw [show (D.chain program lottery none).map D.sketch (some (D.spot y, d')) = 0 by
        simp [chain, sketch, PMF.pure_map], mul_zero, zero_add,
        tsum_congr fun d => shares d' d y fits, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

end Shares

end GameTheory.Protocol.InformationModel.Delivery
