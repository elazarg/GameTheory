module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.FiniteHorizon
public import GameTheory.Protocol.SingleStep

@[expose] public section

/-! # What still matters of a history

Some of the data in a history may not matter any more, for example the private data of a
player that is out of the game. An outline
(`GameTheory.Protocol.InformationModel.Outline`) leaves them out: histories with the same
outline look the same to the player that moves, and go on in the same way
(`GameTheory.Protocol.InformationModel.Outline.runBehavioralFrom`).

An outline may also leave out steps in which nobody decides anything and only one thing can
happen, for example the moves that a player would make if it were not out of the game.
`GameTheory.Protocol.InformationModel.Outline.settle` is the history after these steps.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T : ExecutionProtocol ι}

/-- **What matters of a history.** -/
structure Outline (M : InformationModel T) where
  /-- Summary values for histories that agree on the relevant data. -/
  Spot : Type
  /-- Summary of a source history. -/
  spot : T.History → Spot
  length : ∀ {x y}, spot x = spot y → x.trace.length = y.trace.length
  terminal : ∀ {x y}, spot x = spot y → T.terminal x.state → T.terminal y.state
  active : ∀ {x y i}, spot x = spot y → T.active x.state i → T.active y.state i
  /-- The player that moves knows only things that matter. -/
  info : ∀ {x y i}, spot x = spot y → T.active x.state i →
    M.infoOf i x.trace = M.infoOf i y.trace
  /-- What an action leads to depends only on things that matter. -/
  step : ∀ {x y i}, spot x = spot y → ¬ T.terminal x.state → T.active x.state i →
    ∀ action, (x.follow (T.singletonJoint i action)).map spot =
      (y.follow (T.singletonJoint i action)).map spot
  chance : ∀ {x y}, spot x = spot y → T.IsChance x.state →
    (x.follow T.noop).map spot = (y.follow T.noop).map spot
  /-- The next step does not matter: nobody decides anything, and only one thing can happen. -/
  skips : T.History → Prop
  forced : ∀ {x}, skips x → T.IsChance x.state ∧ ∃ y, x.follow T.noop = PMF.pure y
  skips_congr : ∀ {x y}, spot x = spot y → skips x → skips y

namespace Outline

variable {M : InformationModel T}

/-- Everything matters, and every step does. -/
def complete {ι : Type} [DecidableEq ι] {T : ExecutionProtocol.{0, 0, 0} ι}
    (M : InformationModel T) : Outline M where
  Spot := T.History
  spot := id
  length := by rintro _ _ rfl; rfl
  terminal := by rintro _ _ rfl; exact id
  active := by rintro _ _ _ rfl; exact id
  info := by rintro _ _ _ rfl _; rfl
  step := by rintro _ _ _ rfl _ _ _; rfl
  chance := by rintro _ _ rfl _; rfl
  skips _ := False
  forced := False.elim
  skips_congr _ := False.elim

variable (O : Outline M)

theorem isChance {x y : T.History} (same : O.spot x = O.spot y) (idle : T.IsChance x.state) :
    T.IsChance y.state :=
  ⟨mt (O.terminal same.symm) idle.1, fun i => mt (O.active same.symm) (idle.2 i)⟩

/-- A choice at one history is a choice at the other. -/
theorem bind_follow {x y : T.History} {i : ι} (same : O.spot x = O.spot y)
    (running : ¬ T.terminal x.state) (acts : T.active x.state i) (policy : M.BehavioralPolicy i) :
    ((policy (M.infoOf i x.trace)).bind fun choice =>
        (x.follow (T.singletonJoint i choice.1)).map O.spot) =
      (policy (M.infoOf i y.trace)).bind fun choice =>
        (y.follow (T.singletonJoint i choice.1)).map O.spot := by
  simp only [O.step same running acts]
  rw [O.info same acts]

variable [T.FiniteMovers] (alone : ∀ {state i j}, T.active state i → T.active state j → i = j)
include alone

theorem runBehavioralFrom_one (profile : (i : ι) → M.BehavioralPolicy i) {x y : T.History}
    (same : O.spot x = O.spot y) : (M.runBehavioralFrom profile 1 x).map O.spot =
      (M.runBehavioralFrom profile 1 y).map O.spot := by
  by_cases over : T.terminal x.state
  · rw [M.runBehavioralFrom_of_terminal profile 1 over,
      M.runBehavioralFrom_of_terminal profile 1 (O.terminal same over), PMF.pure_map, PMF.pure_map,
      same]
  by_cases idle : ∀ i, ¬ T.active x.state i
  · have still := O.isChance same ⟨over, idle⟩
    rw [M.runBehavioralFrom_one_of_idle profile over idle,
      M.runBehavioralFrom_one_of_idle profile still.1 still.2, O.chance same ⟨over, idle⟩]
  · obtain ⟨i, acts⟩ := not_forall_not.mp idle
    rw [M.runBehavioralFrom_one_of_active profile over fun _ other => alone other acts,
      M.runBehavioralFrom_one_of_active profile (mt (O.terminal same.symm) over)
        fun _ other => alone other (O.active same acts), PMF.map_bind, PMF.map_bind]
    exact O.bind_follow same over acts (profile i)

open Classical in
/-- **Histories with the same outline go on in the same way.** -/
theorem runBehavioralFrom (profile : (i : ι) → M.BehavioralPolicy i) (n : ℕ) {x y : T.History}
    (same : O.spot x = O.spot y) : (M.runBehavioralFrom profile n x).map O.spot =
      (M.runBehavioralFrom profile n y).map O.spot := by
  induction n generalizing x y with
  | zero => exact (PMF.pure_map _ _).trans ((congrArg _ same).trans (PMF.pure_map _ _).symm)
  | succ n ih =>
      let onward (s : O.Spot) : PMF O.Spot := if found : ∃ x, O.spot x = s then
        (M.runBehavioralFrom profile n found.choose).map O.spot else PMF.pure s
      have later (x : T.History) : (M.runBehavioralFrom profile n x).map O.spot =
          onward (O.spot x) := by
        have found : ∃ y, O.spot y = O.spot x := ⟨x, rfl⟩
        simp only [onward]
        rw [dite_eq_left found]
        exact ih found.choose_spec.symm
      have split (x : T.History) : (M.runBehavioralFrom profile (n + 1) x).map O.spot =
          ((M.runBehavioralFrom profile 1 x).map O.spot).bind onward := by
        rw [Nat.add_comm, M.runBehavioralFrom_add, PMF.map_bind, PMF.bind_map]
        exact congrArg _ (funext later)
      rw [split, split, O.runBehavioralFrom_one alone profile same]

theorem runBehavioralTerminalFrom [Finite T.History] (ends : T.WellFoundedHistories)
    (profile : (i : ι) → M.BehavioralPolicy i) {x y : T.History} (same : O.spot x = O.spot y) :
    (M.runBehavioralTerminalFrom ends profile x).map O.spot =
      (M.runBehavioralTerminalFrom ends profile y).map O.spot := by
  obtain ⟨bound, _, bounded⟩ := T.exists_pos_boundedHorizon
  rw [M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded,
    M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded]
  exact O.runBehavioralFrom alone profile bound same

end Outline

end GameTheory.Protocol.InformationModel
