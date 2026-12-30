module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Values
public import GameTheory.Math.Probability.ExpectationAtoms

@[expose] public section

/-! # The results of a delivered game

If nothing is late, and the players send at their first chance, then play stays regular
(`GameTheory.Protocol.InformationModel.Delivery.Laws.placed_of_mem`), and everything that can be
read from the final history of the program has the law that it has in the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_map`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}
  {profile : (i : ι) → N.BehavioralPolicy i} {program : (i : ι) → M.BehavioralPolicy i}
  {lottery lottery' : D.Key → PMF (Option D.Way)} {profile' : (i : ι) → N.BehavioralPolicy i}

/-- **Where nobody else can be late, a player does not use its lottery for later chances.** -/
theorem Laws.carry_congr (laws : D.Laws) {who : Option ι} {h : E.History} {x : T.History}
    {d : D.Record}
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    (prompt' : ∀ key way, D.prompt key = some way → lottery' key = PMF.pure (some way))
    (placed : D.place h = some (x, d)) (settled : D.Settled program who x d) {i : ι}
    (other : some i ≠ who) (active : E.active h.state i) :
    D.carry program lottery i (N.infoOf i h.trace) =
      D.carry program lottery' i (N.infoOf i h.trace) := by
  classical
  cases turn : D.turn d with
  | none => rw [carry_of_not_own (laws.not_own placed turn),
      carry_of_not_own (laws.not_own placed turn)]
  | some j =>
      have acts : D.Acting j h x d := ⟨placed, turn⟩
      obtain rfl := laws.alone' active (laws.acting acts).2.1
      rw [carry_of_own acts.own, carry_of_own acts.own, laws.key_eq acts]
      refine congrArg _ ?_
      cases first : D.prompt (D.keyOf d) with
      | some way =>
          have start := (laws.before_eq acts).trans (laws.first acts first)
          rw [decide_of_first prompt first start, decide_of_first prompt' first start]
      | none =>
          rcases settled with punctual | mine | silent
          · cases punctual.symm.trans (laws.overdue acts first)
          · exact (other ((laws.overdue acts first).symm.trans mine)).elim
          · have omitted := (laws.omits_of_silent acts silent.1).2.mp silent
            rw [← laws.view_eq acts] at omitted
            rw [decide_of_late (laws.rest_eq_zero prompt acts first) omitted,
              decide_of_late (laws.rest_eq_zero prompt' acts first) omitted]

/-- One step is the same if whoever is asked does the same. -/
theorem Laws.step_congr (laws : D.Laws) {h : E.History} (running : ¬ E.terminal h.state)
    (agree : ∀ i, E.active h.state i →
      profile i (N.infoOf i h.trace) = profile' i (N.infoOf i h.trace)) :
    N.runBehavioralFrom profile 1 h = N.runBehavioralFrom profile' 1 h := by
  by_cases idle : ∃ i, E.active h.state i
  · obtain ⟨i, active⟩ := idle
    rw [laws.step_of_active profile running active, laws.step_of_active profile' running active,
      agree i active]
  · rw [N.runBehavioralFrom_one_of_idle profile running (not_exists.mp idle),
      N.runBehavioralFrom_one_of_idle profile' running (not_exists.mp idle)]

/-- **Punctual play stays regular**: everything that it reaches stands at a history of the
program, and what is late there is omitted. -/
theorem Laws.placed_of_mem (laws : D.Laws) (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.Settled program none x d) {n : ℕ} {later : E.History}
    (member : later ∈ (N.runBehavioralFrom profile n h).support) :
    ∃ y r, D.place later = some (y, r) ∧ D.Settled program none y r := by
  induction n generalizing later with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp member
      exact ⟨x, d, placed, punctual⟩
  | succ n ih =>
      rw [N.runBehavioralFrom_add, PMF.mem_support_bind_iff] at member
      obtain ⟨before, reached, member⟩ := member
      obtain ⟨y, r, here, settled⟩ := ih reached
      by_cases over : E.terminal before.state
      · rw [N.runBehavioralFrom_of_terminal _ _ over, PMF.mem_support_pure_iff] at member
        subst later
        exact ⟨y, r, here, settled⟩
      have moved : D.place later ∈ (D.move program lottery y r).support := by
        rw [← laws.step plays here over, PMF.mem_support_map_iff]
        exact ⟨later, member, rfl⟩
      generalize D.place later = place at moved ⊢
      cases place with
      | some place =>
          exact ⟨place.1, place.2, rfl, laws.settled_step prompt here over settled moved⟩
      | none =>
          obtain ⟨possible, none'⟩ := laws.fails_of_settled here over settled moved
          obtain ⟨⟨_, late⟩, _⟩ := laws.fails possible
          cases none'.symm.trans late

/-- **If everyone follows the rules, then what they would do after a missed chance makes no
difference**, and neither does what they would do where there are no rules. -/
theorem Laws.runBehavioralFrom_congr (laws : D.Laws) (plays : D.Plays profile program lottery)
    (plays' : D.Plays profile' program lottery')
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    (prompt' : ∀ key way, D.prompt key = some way → lottery' key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.Settled program none x d) (n : ℕ) :
    N.runBehavioralFrom profile n h = N.runBehavioralFrom profile' n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [N.runBehavioralFrom_add, N.runBehavioralFrom_add profile', ← ih]
      refine bind_congr_on_support _ fun before reached => ?_
      obtain ⟨y, r, here, settled⟩ := laws.placed_of_mem plays prompt placed punctual reached
      by_cases over : E.terminal before.state
      · rw [N.runBehavioralFrom_of_terminal _ _ over, N.runBehavioralFrom_of_terminal _ _ over]
      refine laws.step_congr over fun i active => ?_
      rw [plays i _ (.of_active here over active), plays' i _ (.of_active here over active),
        laws.carry_congr prompt prompt' here settled nofun active]

variable [Finite E.History]

/-- Punctual play ends in regular histories. -/
theorem Laws.terminal_placed (laws : D.Laws) (ends : E.WellFoundedHistories)
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {final : E.History}
    (member : final ∈ (N.runBehavioralTerminalFrom ends profile h).support) :
    ∃ y r, D.place final = some (y, r) := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  rw [N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded] at member
  obtain ⟨y, r, here, _⟩ := laws.placed_of_mem plays prompt placed (.inl punctual) member
  exact ⟨y, r, here⟩

/-- **What is read at the end of punctual play has the program's law**, if it can be read
from the history of the program. -/
theorem Laws.terminal_map [Finite T.History] (laws : D.Laws) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {α : Type*} {read : E.History → α} {read' : T.History → α}
    (agree : ∀ {final y r}, D.place final = some (y, r) → E.terminal final.state →
      read final = read' y) :
    (N.runBehavioralTerminalFrom ends' profile h).map read =
      (M.runBehavioralTerminalFrom ends program x).map read' := by
  classical
  obtain ⟨arrival, _, onTime, values⟩ := laws.exists_arrival ends' ends plays prompt
  ext a
  have reads : D.Reads none (fun y => if a = read' y then 1 else 0)
      (fun h => if a = read h then 1 else 0) 0 :=
    { pays := fun placed over => by rw [agree placed over]
      drops := fun possible none' => by
        obtain ⟨⟨_, late⟩, _⟩ := laws.drops possible
        cases none'.symm.trans late
      fails := fun _ possible none' => by
        obtain ⟨⟨_, late⟩, _⟩ := laws.fails possible
        cases none'.symm.trans late }
  have same := values reads h x d placed (.inl punctual)
  have loud : ¬ D.Silent program x d := fun silent => by
    obtain ⟨_, _, late, _⟩ := silent.exists_omission
    cases punctual.symm.trans late
  rw [worth_of_not_silent loud, onTime d punctual, zero_add, one_mul, sub_zero, programValue,
    ← toReal_map_apply, ← toReal_map_apply] at same
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp same

end GameTheory.Protocol.InformationModel.Delivery
