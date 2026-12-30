module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Outline
public import GameTheory.Analysis.Protocol.Beliefs.ReachBounds
public import GameTheory.Math.Probability.Support

@[expose] public section

/-! # Steps that do not matter

An outline can leave out steps in which nobody decides anything and only one thing can happen.
A move that matters is then followed by all such steps
(`GameTheory.Protocol.InformationModel.Outline.advance`), and they change neither the reach
weight (`GameTheory.Protocol.InformationModel.Outline.historyReachWeight_mul_advance`) nor
what follows.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Outline

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T : ExecutionProtocol ι} {M : InformationModel T}
  {O : Outline M}

/-- The step from `x` to `y` does not matter. -/
def Skipped (x y : T.History) : Prop := O.skips x ∧ x.follow T.noop = PMF.pure y

theorem Skipped.prior {x y : T.History} (skipped : O.Skipped x y) :
    y ≠ T.initHistory ∧ y.prior = x := by
  have idle := (O.forced skipped.1).1
  refine History.prior_of_mem_follow (T.noop_isLegal idle.1 idle.2) ?_
  rw [skipped.2]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

theorem skipped_rightUnique : Relator.RightUnique O.Skipped := fun _ _ _ first second => by
  simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using
    congrArg PMF.support (first.2.symm.trans second.2)

variable (O) in
open Classical in
/-- The first history from `x` on whose next step matters. -/
def settle (x : T.History) : T.History :=
  if found : ∃ y, Relation.ReflTransGen O.Skipped x y ∧ ¬ O.skips y then found.choose else x

theorem passes_settle (x : T.History) : Relation.ReflTransGen O.Skipped x (O.settle x) := by
  unfold settle
  split_ifs with found
  · exact found.choose_spec.1
  · exact .refl

theorem settle_eq {x y : T.History} (passes : Relation.ReflTransGen O.Skipped x y)
    (rests : ¬ O.skips y) : O.settle x = y := by
  have found : ∃ y, Relation.ReflTransGen O.Skipped x y ∧ ¬ O.skips y := ⟨y, passes, rests⟩
  have last {z w : T.History} (rests : ¬ O.skips z) (passes : Relation.ReflTransGen O.Skipped z w) :
      z = w := by
    rcases passes.cases_head with same | ⟨_, step, _⟩
    · exact same
    · exact (rests step.1).elim
  rw [settle, dite_eq_left found]
  rcases Relation.ReflTransGen.total_of_right_unique skipped_rightUnique
    found.choose_spec.1 passes with onward | onward
  · exact last found.choose_spec.2 onward
  · exact (last rests onward).symm

theorem settle_of_not_skips {x : T.History} (rests : ¬ O.skips x) : O.settle x = x :=
  settle_eq .refl rests

/-- In a game that ends, the next step after settling matters. -/
theorem rests_settle (ends : T.WellFoundedHistories) (x : T.History) : ¬ O.skips (O.settle x) := by
  have settles (z : T.History) : ∃ w, Relation.ReflTransGen O.Skipped z w ∧ ¬ O.skips w := by
    induction z using ends.induction with
    | _ z ih =>
        by_cases skips : O.skips z
        · obtain ⟨idle, w, forced⟩ := O.forced skips
          have member : w ∈ (z.follow T.noop).support := by
            rw [forced, PMF.mem_support_pure_iff]
          obtain ⟨_, realized, moved⟩ :=
            (History.mem_follow_support (T.noop_isLegal idle.1 idle.2)).mp member
          obtain ⟨last, passes, rests⟩ := ih w (by rw [moved]; exact ⟨_, _, realized⟩)
          exact ⟨last, passes.head ⟨skips, forced⟩, rests⟩
        · exact ⟨z, .refl, skips⟩
  obtain ⟨last, passes, rests⟩ := settles x
  rw [settle_eq passes rests]
  exact rests

/-- A step that does not matter changes nothing about where the game settles. -/
theorem settle_of_skipped (ends : T.WellFoundedHistories) {x y : T.History}
    (skipped : O.Skipped x y) : O.settle x = O.settle y :=
  settle_eq ((passes_settle y).head skipped) (rests_settle ends y)

/-- Settling preserves whatever tells which steps do not matter and what they lead to. -/
theorem settle_congr {α : Type*} (read : T.History → α)
    (skips : ∀ {x y}, read x = read y → O.skips x → O.skips y)
    (chance : ∀ {x y}, read x = read y → O.skips x →
      (x.follow T.noop).map read = (y.follow T.noop).map read)
    {x y : T.History} (same : read x = read y) : read (O.settle x) = read (O.settle y) := by
  have follows {x y z : T.History} (same : read x = read y)
      (passes : Relation.ReflTransGen O.Skipped x z) :
      ∃ w, Relation.ReflTransGen O.Skipped y w ∧ read z = read w := by
    induction passes with
    | refl => exact ⟨y, .refl, same⟩
    | tail _ step ih =>
        obtain ⟨w, passes, same⟩ := ih
        have still := skips same step.1
        obtain ⟨_, next, forced⟩ := O.forced still
        refine ⟨next, passes.tail ⟨still, forced⟩, ?_⟩
        have alike := chance same step.1
        rw [step.2, forced, PMF.pure_map, PMF.pure_map] at alike
        simpa only [PMF.support_pure, Set.singleton_eq_singleton_iff] using
          congrArg PMF.support alike
  by_cases found : ∃ z, Relation.ReflTransGen O.Skipped x z ∧ ¬ O.skips z
  · obtain ⟨z, passes, rests⟩ := found
    obtain ⟨w, passes', same'⟩ := follows same passes
    rw [settle_eq passes rests, settle_eq passes' (mt (skips same'.symm) rests), same']
  · have lost : ¬ ∃ z, Relation.ReflTransGen O.Skipped y z ∧ ¬ O.skips z := by
      rintro ⟨w, passes, rests⟩
      obtain ⟨z, passes', same'⟩ := follows same.symm passes
      exact found ⟨z, passes', mt (skips same'.symm) rests⟩
    rw [settle, settle, dite_eq_right found, dite_eq_right lost, same]

theorem spot_settle {x y : T.History} (same : O.spot x = O.spot y) :
    O.spot (O.settle x) = O.spot (O.settle y) :=
  settle_congr O.spot O.skips_congr (fun same skips => O.chance same (O.forced skips).1) same

/-! ## Moves that matter -/

variable (O) in
/-- The next history whose next step matters, after a joint action. -/
def advance (x : T.History) (joint : ∀ i, Option (T.Action i)) : PMF T.History :=
  (x.follow joint).map O.settle

variable (O) in
/-- One move that matters leads from `x` to `y`. -/
def Onward (x y : T.History) : Prop :=
  ∃ next, next ≠ T.initHistory ∧ next.prior = x ∧ O.settle next = y

theorem onward_of_mem_advance {x y : T.History} {joint : ∀ i, Option (T.Action i)}
    (legal : T.Legal x.state joint) (member : y ∈ (O.advance x joint).support) : O.Onward x y := by
  obtain ⟨next, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
  obtain ⟨moved, prior⟩ := History.prior_of_mem_follow legal reached
  exact ⟨next, moved, prior, same⟩

/-- The move that leads to a history is determined, if the steps before it matter. -/
private theorem onward_injective {x x' y next next' : T.History} (rests : ¬ O.skips x)
    (rests' : ¬ O.skips x') (moved : next ≠ T.initHistory ∧ next.prior = x ∧ O.settle next = y)
    (moved' : next' ≠ T.initHistory ∧ next'.prior = x' ∧ O.settle next' = y) : next = next' := by
  have unique : Relator.RightUnique (Function.swap O.Skipped) := fun _ _ _ first second =>
    first.prior.2.symm.trans second.prior.2
  have last {next next' : T.History} (rests : ¬ O.skips next'.prior)
      (passes : Relation.ReflTransGen (Function.swap O.Skipped) next' next) : next = next' := by
    rcases passes.cases_head with same | ⟨_, step, _⟩
    · exact same.symm
    · rw [step.prior.2] at rests
      exact (rests step.1).elim
  have back {next : T.History} (same : O.settle next = y) :
      Relation.ReflTransGen (Function.swap O.Skipped) y next := by
    rw [← same]
    exact (passes_settle next).swap
  obtain ⟨_, rfl, same⟩ := moved
  obtain ⟨_, rfl, same'⟩ := moved'
  rcases Relation.ReflTransGen.total_of_right_unique unique (back same) (back same') with
    onward | onward
  · exact (last rests onward).symm
  · exact last rests' onward

theorem Onward.unique {x x' y : T.History} (rests : ¬ O.skips x) (rests' : ¬ O.skips x')
    (onward : O.Onward x y) (onward' : O.Onward x' y) : x = x' := by
  obtain ⟨next, moved⟩ := onward
  obtain ⟨next', moved'⟩ := onward'
  rw [← moved.2.1, ← moved'.2.1, onward_injective rests rests' moved moved']

private theorem map_settle_congr {law law' : PMF T.History}
    (same : law.map O.spot = law'.map O.spot) :
    (law.map O.settle).map O.spot = (law'.map O.settle).map O.spot := by
  rw [PMF.map_comp, PMF.map_comp]
  exact map_congr_of_factors O.spot _ same spot_settle

theorem advance_step {x y : T.History} {i : ι} (same : O.spot x = O.spot y)
    (running : ¬ T.terminal x.state) (acts : T.active x.state i) (action : Option (T.Action i)) :
    (O.advance x (T.singletonJoint i action)).map O.spot =
      (O.advance y (T.singletonJoint i action)).map O.spot :=
  map_settle_congr (O.step same running acts action)

theorem advance_chance {x y : T.History} (same : O.spot x = O.spot y) (idle : T.IsChance x.state) :
    (O.advance x T.noop).map O.spot = (O.advance y T.noop).map O.spot :=
  map_settle_congr (O.chance same idle)

/-! If every step matters, then these are the moves of the game. -/

section Complete

variable {ι : Type} [DecidableEq ι] {T : ExecutionProtocol.{0, 0, 0} ι} (M : InformationModel T)

theorem complete_settle (x : T.History) : (complete M).settle x = x := settle_of_not_skips id

end Complete

variable [T.FiniteMovers]

theorem historyReachWeight_settle (profile : (i : ι) → M.BehavioralPolicy i) (x : T.History) :
    M.historyReachWeight profile (O.settle x) = M.historyReachWeight profile x := by
  have passes := passes_settle (O := O) x
  generalize O.settle x = y at passes
  induction passes with
  | refl => rfl
  | tail _ step ih =>
      have idle := (O.forced step.1).1
      rw [← ih, ← M.reach_mul_step profile step.prior.1 step.prior.2,
        M.runBehavioralFrom_one_of_idle profile idle.1 idle.2, step.2, PMF.pure_apply_self, mul_one]

open Classical in
/-- **A move that matters carries the reach weight along.** -/
theorem historyReachWeight_mul_advance (profile : (i : ι) → M.BehavioralPolicy i)
    {x : T.History} (running : ¬ T.terminal x.state) (rests : ¬ O.skips x) (y : T.History) :
    M.historyReachWeight profile x * (M.runBehavioralFrom profile 1 x).map O.settle y =
      if O.Onward x y then M.historyReachWeight profile y else 0 := by
  rw [PMF.map_apply]
  have extends' {next : T.History} (member : M.runBehavioralFrom profile 1 x next ≠ 0) :
      next ≠ T.initHistory ∧ next.prior = x :=
    M.prior_of_mem_runBehavioralFrom_one profile running ((PMF.mem_support_iff _ _).mpr member)
  split_ifs with onward
  · obtain ⟨next, moved⟩ := onward
    rw [tsum_eq_single next fun other different => ?_, ite_eq_left moved.2.2.symm,
      M.reach_mul_step profile moved.1 moved.2.1, ← historyReachWeight_settle (O := O),
      moved.2.2]
    refine ite_eq_right_iff.mpr fun same => by_contra fun member => different ?_
    exact onward_injective rests rests
      ⟨(extends' member).1, (extends' member).2, same.symm⟩ moved
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun next => ?_)
    refine ite_eq_right_iff.mpr fun same => by_contra fun member => onward ?_
    exact ⟨next, (extends' member).1, (extends' member).2, same.symm⟩

end GameTheory.Protocol.InformationModel.Outline
