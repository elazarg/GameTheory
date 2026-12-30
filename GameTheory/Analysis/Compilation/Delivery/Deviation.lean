module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Client
public import GameTheory.Analysis.Compilation.Delivery.Results
public import GameTheory.Core.UtilityComparison
public import GameTheory.Protocol.Strategic

@[expose] public section

/-! # One player deviates from the clients

If only one player deviates, then its payoff does not depend on how the others fill the holes of
their clients (`GameTheory.Protocol.InformationModel.Delivery.Laws.deviation_value`). The others
send at their first chance, or they omit their choice and stay silent, so they never use what they
would do after a missed chance. They come to an input without rules only after the deviating player
has failed, and then its payoff is fixed.

So the clients of a strategy are a Nash equilibrium for every filling, or for none
(`GameTheory.Protocol.InformationModel.Delivery.Laws.isεNash_client_iff`). If they are, then the
strategy is a Nash equilibrium of the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.isεNash_of_client`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι}
  {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

/-- Everyone but one player follows the rules. -/
def OthersPlay (D : Delivery M N) (who : ι) (profile : (i : ι) → N.BehavioralPolicy i)
    (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF (Option D.Way)) : Prop :=
  ∀ i, i ≠ who → ∀ info, D.Asked i info → profile i info = D.carry program lottery i info

variable [T.FiniteMovers] [E.FiniteMovers] {program : (i : ι) → M.BehavioralPolicy i}
  {lottery lottery' : D.Key → PMF (Option D.Way)}
  {source : ι → T.History → ℝ} {target : ι → E.History → ℝ} {floor : ι → ℝ} {who : ι}
  {h : E.History} {x : T.History} {d : D.Record}

/-- **If one player deviates, either it has lost, or only it can be late.** -/
theorem Laws.settled_of_deviation (laws : D.Laws) (stakes : D.Stakes source target floor)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {profile : (i : ι) → N.BehavioralPolicy i} (others : D.OthersPlay who profile program lottery)
    (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    (settled : D.Settled program (some who) x d) :
    Lost (target who) (floor who) h ∨ ∀ later ∈ (N.runBehavioralFrom profile 1 h).support,
      Lost (target who) (floor who) later ∨
        ∃ y r, D.place later = some (y, r) ∧ D.Settled program (some who) y r := by
  classical
  by_cases loud : E.active h.state who ∧ D.turn d = none ∧
      ∃ choice, choice ≠ D.silence who (N.infoOf who h.trace)
  · obtain ⟨active, idle, choice, loud⟩ := loud
    exact .inl (stakes.idles placed running active idle choice loud rfl)
  refine .inr fun later member => ?_
  obtain ⟨moved, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile running member
  by_cases mine : D.turn d = some who
  · have acts : D.Acting who h x d := ⟨placed, mine⟩
    obtain ⟨_, active, going, active'⟩ := laws.acting acts
    rw [laws.step_of_active profile running active, PMF.mem_support_bind_iff] at member
    obtain ⟨choice, _, reached⟩ := member
    by_cases stray : D.Stray who (N.infoOf who h.trace) choice
    · exact .inl (stakes.forfeits placed moved prior
        (laws.strays placed running active choice stray later reached) (.inl mine))
    right
    have arrived : D.place later ∈
        ((h.follow (E.singletonJoint who choice.1)).map D.place).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨later, reached, rfl⟩
    by_cases quiet : choice = D.silence who (N.infoOf who h.trace)
    · rw [quiet, laws.silent acts, PMF.mem_support_pure_iff] at arrived
      exact ⟨x, _, arrived, .inr (.inl (laws.silent_kept_iff (program := program) acts).1)⟩
    · simp only [Stray, not_and, not_forall, not_not] at stray
      obtain ⟨_, way, carried, offered, rfl⟩ := stray quiet
      rw [laws.plays acts way carried offered] at arrived
      obtain ⟨y, onward, same⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
      refine ⟨y, _, same.symm, ?_⟩
      have moves : ∀ {info : M.InfoState who} (_ : info = M.infoOf who x.trace)
          (carried : M.Choice who info),
          y ∈ (D.advance x (T.singletonJoint who carried.1)).support → D.Onward x y := by
        rintro _ rfl carried
        exact laws.onward going active' carried
      have onward := moves (laws.view_eq acts) carried onward
      cases late : D.late (D.sent d way y) with
      | none => exact .inl late
      | some k =>
          refine .inr (.inl (late.trans ?_))
          rcases laws.punctual (laws.possible_act acts (some way)) ⟨onward, rfl⟩ late with
            before | turn
          · exact congrArg some (laws.waits before mine)
          · exact turn.symm.trans mine
  · have plays : ∀ i, E.active h.state i →
        profile i (N.infoOf i h.trace) = D.carry program lottery i (N.infoOf i h.trace) := by
      intro i active
      by_cases same : i = who
      · subst same
        have idle : D.turn d = none := by
          cases turn : D.turn d with
          | none => rfl
          | some j => exact (mine (turn.trans (congrArg some
              (laws.alone' (laws.acting ⟨placed, turn⟩).2.1 active)))).elim
        have only : ∀ choice, choice = D.silence i (N.infoOf i h.trace) := fun choice =>
          not_not.mp fun different => loud ⟨active, idle, choice, different⟩
        rw [carry_of_not_own (laws.not_own placed idle), ← PMF.map_id (profile i _),
          show (id : N.Choice i (N.infoOf i h.trace) → _) =
            Function.const _ (D.silence i (N.infoOf i h.trace)) from funext only, PMF.map_const]
      · exact others i same _ (.of_active placed running active)
    have reached : D.place later ∈ (D.move program lottery x d).support := by
      rw [← laws.step_of_carry placed running plays, PMF.mem_support_map_iff]
      exact ⟨later, member, rfl⟩
    generalize found : D.place later = place at reached ⊢
    cases place with
    | none =>
        exact .inl (stakes.forfeits placed moved prior found
          (.inr (laws.fails_of_settled placed running settled reached)))
    | some place =>
        exact .inr ⟨place.1, place.2, rfl,
          laws.settled_step prompt placed running settled reached⟩

variable [Finite E.History]

/-- **The payoff of a deviating player does not depend on how the others fill their holes.** -/
theorem Laws.deviation_value (laws : D.Laws) (stakes : D.Stakes source target floor)
    (ends : E.WellFoundedHistories)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    (prompt' : ∀ key way, D.prompt key = some way → lottery' key = PMF.pure (some way))
    {profile profile' : (i : ι) → N.BehavioralPolicy i}
    (others : D.OthersPlay who profile program lottery)
    (others' : D.OthersPlay who profile' program lottery') (same : profile who = profile' who)
    (placed : D.place h = some (x, d)) (settled : D.Settled program (some who) x d) :
    expect (N.runBehavioralTerminalFrom ends profile h) (target who) =
      expect (N.runBehavioralTerminalFrom ends profile' h) (target who) := by
  classical
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n h x d, bound ≤ h.trace.length + n → D.place h = some (x, d) →
      D.Settled program (some who) x d →
      expect (N.runBehavioralTerminalFrom ends profile h) (target who) =
        expect (N.runBehavioralTerminalFrom ends profile' h) (target who) from
    claim bound h x d (Nat.le_add_left _ _) placed settled
  have finished {h : E.History} (over : E.terminal h.state) :
      expect (N.runBehavioralTerminalFrom ends profile h) (target who) =
        expect (N.runBehavioralTerminalFrom ends profile' h) (target who) := by
    rw [show N.runBehavioralTerminalFrom ends profile h = PMF.pure h from
      E.randomizedBackwardLaw_of_terminal over, show N.runBehavioralTerminalFrom ends profile' h =
        PMF.pure h from E.randomizedBackwardLaw_of_terminal over]
  intro n
  induction n with
  | zero => exact fun h x d long _ _ => finished (bounded _ h.trace long)
  | succ n ih =>
      intro h x d long placed settled
      by_cases over : E.terminal h.state
      · exact finished over
      rcases laws.settled_of_deviation stakes prompt others placed over settled with lost | next
      · rw [lost.value ends profile, lost.value ends profile']
      have agree : ∀ i, E.active h.state i →
          profile i (N.infoOf i h.trace) = profile' i (N.infoOf i h.trace) := by
        intro i active
        by_cases mine : i = who
        · rw [mine, same]
        · rw [others i mine _ (.of_active placed over active),
            others' i mine _ (.of_active placed over active),
            laws.carry_congr prompt prompt' placed settled (mt Option.some.inj mine) active]
      have step := laws.step_congr over agree
      rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile 1 h,
        N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile' 1 h, ← step,
        expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _),
        expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
      refine expect_congr_on_support fun later member => ?_
      rcases next later member with lost | ⟨y, r, found, settled⟩
      · rw [lost.value ends profile, lost.value ends profile']
      · obtain ⟨later', prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile over member
        have lengths := History.trace_length_of_prior later' prior
        exact ih later y r (by omega) found settled

omit [Finite E.History] in
/-- **If everyone runs a client of the same strategy, then the holes make no difference.** The
distribution of histories is the same at every length. -/
theorem Laws.runBehavioral_client (laws : D.Laws) (late late' : D.Key → PMF (Option D.Way))
    (unplanned unplanned' : (i : ι) → N.BehavioralPolicy i) (n : ℕ) :
    N.runBehavioral (D.client program late unplanned) n =
      N.runBehavioral (D.client program late' unplanned') n := by
  obtain ⟨d, placed, punctual, _⟩ := laws.start
  exact laws.runBehavioralFrom_congr client_plays client_plays
    (fun _ _ first => timing_of_first first) (fun _ _ first => timing_of_first first) placed
    (.inl punctual) n

/-- **Clients are worth what the program is worth**, however they fill their holes. -/
theorem Laws.client_value [Finite T.History] (laws : D.Laws)
    (stakes : D.Stakes source target floor) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) (late : D.Key → PMF (Option D.Way))
    (unplanned : (i : ι) → N.BehavioralPolicy i) (i : ι) :
    expect (N.runBehavioralTerminalFrom ends' (D.client program late unplanned) E.initHistory)
        (target i) = programValue M ends program (source i) T.initHistory := by
  obtain ⟨d, placed, punctual, fresh, _⟩ := laws.start
  obtain ⟨arrival, _, onTime, values⟩ := laws.exists_arrival ends' ends client_plays
    (program := program) (lottery := D.timing late) (fun _ _ first => timing_of_first first)
    (profile := D.client program late unplanned)
  rw [values (stakes.reads i) _ _ _ placed (.inl punctual),
    Delivery.worth_of_not_silent (not_silent_of_nil fresh), onTime d punctual]
  ring

/-- **The clients of a strategy are a Nash equilibrium for every filling of their holes, or for
none.** -/
theorem Laws.isεNash_client_iff [Finite T.History] (laws : D.Laws)
    (stakes : D.Stakes source target floor) (ends : T.WellFoundedHistories) {fuel : ℕ}
    (bounded : E.BoundedHorizon fuel) (late late' : D.Key → PMF (Option D.Way))
    (unplanned unplanned' : (i : ι) → N.BehavioralPolicy i) (ε : ℝ) :
    IsεNash (N.toBehavioralGameForm fuel) (fun final i => target i final) ε
        (D.client program late unplanned) ↔
      IsεNash (N.toBehavioralGameForm fuel) (fun final i => target i final) ε
        (D.client program late' unplanned') := by
  have ends' := bounded.wellFoundedHistories
  obtain ⟨d, placed, punctual, _⟩ := laws.start
  have whole (profile : (i : ι) → N.BehavioralPolicy i) :
      (N.toBehavioralGameForm fuel).play profile =
        N.runBehavioralTerminalFrom ends' profile E.initHistory :=
    (N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends' bounded _ _).symm
  have others (late : D.Key → PMF (Option D.Way)) (unplanned : (i : ι) → N.BehavioralPolicy i)
      (who : ι) (deviation : N.BehavioralPolicy who) :
      D.OthersPlay who
        (Profile.update (sig := N.behavioralSignature) (D.client program late unplanned)
          who deviation) program (D.timing late) := fun i other info asked => by
    rw [Profile.update_of_ne _ _ other]
    exact client_of_asked asked
  have deviating (who : ι) (deviation : N.BehavioralPolicy who) :=
    laws.deviation_value stakes ends' (fun _ _ first => timing_of_first first)
      (fun _ _ first => timing_of_first first) (others late unplanned who deviation)
      (others late' unplanned' who deviation)
      (by rw [Profile.update_same, Profile.update_same]) placed (.inl punctual)
  have : Finite (N.toBehavioralGameForm fuel).sig.Outcome := ‹Finite E.History›
  rw [isεNash_iff_expect_le_of_finite, isεNash_iff_expect_le_of_finite]
  refine forall₂_congr fun who deviation => ?_
  rw [whole, whole, whole, whole, laws.client_value stakes ends ends',
    laws.client_value stakes ends ends']
  exact iff_of_eq (congrArg (· ≤ _) (deviating who deviation))

/-- **If clients are a Nash equilibrium, then so is their strategy**, because the client of another
strategy is a deviation. -/
theorem Laws.isεNash_of_client [Finite T.History] (laws : D.Laws)
    (stakes : D.Stakes source target floor) {fuel fuel' : ℕ} (bounded : T.BoundedHorizon fuel)
    (bounded' : E.BoundedHorizon fuel') {late : D.Key → PMF (Option D.Way)}
    {unplanned : (i : ι) → N.BehavioralPolicy i} {ε : ℝ}
    (equilibrium : IsεNash (N.toBehavioralGameForm fuel') (fun final i => target i final) ε
      (D.client program late unplanned)) :
    IsεNash (M.toBehavioralGameForm fuel) (fun final i => source i final) ε program := by
  have ends := bounded.wellFoundedHistories
  have ends' := bounded'.wellFoundedHistories
  have : Finite (N.toBehavioralGameForm fuel').sig.Outcome := ‹Finite E.History›
  have : Finite (M.toBehavioralGameForm fuel).sig.Outcome := ‹Finite T.History›
  have value (strategy : (i : ι) → M.BehavioralPolicy i) (i : ι) :
      expect ((N.toBehavioralGameForm fuel').play (D.client strategy late unplanned)) (target i) =
        expect ((M.toBehavioralGameForm fuel).play strategy) (source i) := by
    have worth := laws.client_value stakes ends ends' (program := strategy) late unplanned i
    rwa [programValue, M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded,
      N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends' bounded'] at worth
  rw [isεNash_iff_expect_le_of_finite] at equilibrium ⊢
  intro who deviation
  let changed := Profile.update (sig := M.behavioralSignature) program who deviation
  have updated : Profile.update (sig := N.behavioralSignature) (D.client program late unplanned)
      who (D.client changed late unplanned who) = D.client changed late unplanned := by
    funext i
    by_cases same : i = who
    · subst same
      exact Profile.update_same ..
    · rw [Profile.update_of_ne _ _ same]
      exact client_congr (Profile.update_of_ne (sig := M.behavioralSignature)
        program deviation same).symm rfl
  have compared := equilibrium who (D.client changed late unplanned who)
  rw [value] at compared
  exact (value _ who).symm.trans_le ((congrArg (fun profile => expect
    ((N.toBehavioralGameForm fuel').play profile) (target who)) updated).symm.trans_le compared)

end GameTheory.Protocol.InformationModel.Delivery
