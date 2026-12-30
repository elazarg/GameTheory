module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Equilibrium

@[expose] public section

/-! # Clients with holes

A client plays the strategy of the program in the delivered game. Its rules apply where the game
asks a player to act and nobody has broken them
(`GameTheory.Protocol.InformationModel.Delivery.Asked`). They say everything but two things, which
are parameters of the client (`GameTheory.Protocol.InformationModel.Delivery.client`):

* `late` says when and how to send after a missed chance. It reads the key, so it cannot read the
  private values that the player is not about to send.
* `unplanned` says what to do at the inputs for which there are no rules. It reads the input.

The profiles that follow the rules are exactly the clients
(`GameTheory.Protocol.InformationModel.Delivery.plays_iff_client`), and an assessment that follows
an assessment of the program is a client of its strategy
(`GameTheory.Protocol.InformationModel.Delivery.Follows.eq_client`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T : ExecutionProtocol ι} {E : ExecutionProtocol ι}
  {M : InformationModel T} {N : InformationModel E} (D : Delivery M N)

/-- When and how to send: at once at a first chance, and as `late` says after a missed one. -/
def timing (late : D.Key → PMF (Option D.Way)) (key : D.Key) : PMF (Option D.Way) :=
  (D.prompt key).elim (late key) fun way => PMF.pure (some way)

/-- Never send after a missed chance. -/
def giveUp (_ : D.Key) : PMF (Option D.Way) := PMF.pure none

open Classical in
/-- **The client of a strategy of the program.** Where the rules apply, it draws whether to send
now, and then sends the choice of the strategy. -/
def client (strategy : (i : ι) → M.BehavioralPolicy i) (late : D.Key → PMF (Option D.Way))
    (unplanned : (i : ι) → N.BehavioralPolicy i) (i : ι) : N.BehavioralPolicy i := fun info =>
  if D.Asked i info then D.carry strategy (D.timing late) i info else unplanned i info

variable {D} {strategy other : (i : ι) → M.BehavioralPolicy i} {late : D.Key → PMF (Option D.Way)}
  {unplanned : (i : ι) → N.BehavioralPolicy i} {i : ι} {info : N.InfoState i}

theorem timing_of_first {key : D.Key} {way : D.Way} (first : D.prompt key = some way) :
    D.timing late key = PMF.pure (some way) := by rw [timing, first, Option.elim_some]

theorem timing_of_later {key : D.Key} (later : D.prompt key = none) :
    D.timing late key = late key := by rw [timing, later, Option.elim_none]

theorem client_of_asked (asked : D.Asked i info) :
    D.client strategy late unplanned i info = D.carry strategy (D.timing late) i info :=
  ite_eq_left asked

theorem client_of_not_asked (outside : ¬ D.Asked i info) :
    D.client strategy late unplanned i info = unplanned i info :=
  ite_eq_right outside

/-- **A client needs only the strategy of its own player.** -/
theorem client_congr {unplanned' : (i : ι) → N.BehavioralPolicy i} (same : strategy i = other i)
    (elsewhere : unplanned i = unplanned' i) :
    D.client strategy late unplanned i = D.client other late unplanned' i := by
  funext info
  simp only [client, carry, decide, same, elsewhere]

/-- Clients follow the rules. -/
theorem client_plays : D.Plays (D.client strategy late unplanned) strategy (D.timing late) :=
  fun _ _ => client_of_asked

/-- **The profiles that follow the rules are the clients.** What such a profile does elsewhere
fills the hole. -/
theorem plays_iff_client {profile : (i : ι) → N.BehavioralPolicy i} :
    D.Plays profile strategy (D.timing late) ↔ profile = D.client strategy late profile := by
  refine ⟨fun plays => ?_, fun same => ?_⟩
  · funext i info
    by_cases asked : D.Asked i info
    · exact (plays i info asked).trans (client_of_asked asked).symm
    · exact (client_of_not_asked asked).symm
  · rw [same]
    exact client_plays

open Classical in
/-- At a first chance a client sends the choice of the strategy, or omits it. -/
theorem client_of_first (asked : D.Asked i info) (own : D.Own i info) {way : D.Way}
    (first : D.prompt (D.key i info) = some way) (start : D.before (D.key i info) = []) :
    D.client strategy late unplanned i info = (strategy i (D.view i info)).map fun choice =>
      if D.omission i (D.view i info) = some choice then D.silence i info
      else D.play i info way choice := by
  rw [client_of_asked asked, carry_of_own own,
    decide_of_first (fun _ _ => timing_of_first) first start, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun choice => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- After a missed chance a client that has given up keeps silent. -/
theorem client_giveUp_of_later (asked : D.Asked i info) (later : D.prompt (D.key i info) = none) :
    D.client strategy D.giveUp unplanned i info = PMF.pure (D.silence i info) := by
  rw [client_of_asked asked]
  by_cases own : D.Own i info
  · rw [carry_of_own own, decide, timing_of_later later]
    simp only [decision, giveUp, PMF.pure_bind, Option.elim_none, mix_self, PMF.pure_map]
    rfl
  · exact carry_of_not_own own

/-- **What the equilibrium construction builds is a client** of the strategy of the program. -/
theorem Follows.eq_client [T.FiniteMovers] [E.FiniteMovers] {laws : D.Laws}
    {source : M.BehavioralAssessment} {target : N.BehavioralAssessment}
    {lottery : D.Key → PMF (Option D.Way)} {hidden : D.Key → PMF D.Record}
    (follows : D.Follows laws source target lottery hidden) :
    target.strategy = D.client source.strategy lottery target.strategy := by
  have same : D.timing lottery = lottery := by
    funext key
    cases prompt : D.prompt key with
    | none => exact timing_of_later prompt
    | some way => exact (timing_of_first prompt).trans (follows.prompt key way prompt).symm
  apply plays_iff_client.mp
  rw [same]
  exact follows.plays

end GameTheory.Protocol.InformationModel.Delivery
