module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Beliefs
public import GameTheory.Analysis.Protocol.SequentialRationality
public import GameTheory.Math.Probability.Convergence
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Small mistakes in a delivered game

A player who trembles makes a stray choice with a small probability, and otherwise
acts by its lottery and carries its choice
(`GameTheory.Protocol.InformationModel.Delivery.tremble`). All regular play keeps its
probability up to a factor near one
(`GameTheory.Protocol.InformationModel.Delivery.Laws.le_placeLaw`,
`GameTheory.Protocol.InformationModel.Delivery.Laws.placeLaw_le`), and a history that a
player at its turn cannot tell from a regular one is as unlikely as one tremble
(`GameTheory.Protocol.InformationModel.Delivery.Laws.reach_le_of_irregular`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability Filter
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

open Classical in
/-- Make a stray choice with the given probability, if there is any. -/
def tremble (D : Delivery M N) (weight : ℝ) (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    (i : ι) (info : N.InfoState i) (law : PMF (N.Choice i info)) : PMF (N.Choice i info) :=
  if usable : ∃ stray : PMF (N.Choice i info), ∀ choice,
      choice ∈ stray.support ↔ D.Stray i info choice then
    mix weight nonnegative small usable.choose law
  else law

/-- A trembling player makes a stray choice with at most the given probability. -/
theorem exists_tremble_eq (weight : ℝ) (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    (i : ι) (info : N.InfoState i) (law : PMF (N.Choice i info)) :
    ∃ (chance : ℝ) (from' : 0 ≤ chance) (upTo : chance ≤ 1) (stray : PMF (N.Choice i info)),
      chance ≤ weight ∧ (chance ≠ 0 → ∀ choice ∈ stray.support, D.Stray i info choice) ∧
        D.tremble weight nonnegative small i info law = mix chance from' upTo stray law := by
  unfold tremble
  split_ifs with usable
  · exact ⟨weight, nonnegative, small, _, le_rfl,
      fun _ choice member => (usable.choose_spec choice).mp member, rfl⟩
  · exact ⟨0, le_rfl, zero_le_one, law, nonnegative, fun zero => (zero rfl).elim,
      (mix_zero _ _).symm⟩

theorem tremble_fullSupport {weight : ℝ} (positive : 0 < weight) (small : weight < 1)
    {i : ι} {info : N.InfoState i} [Finite (N.Choice i info)] {law : PMF (N.Choice i info)}
    (carried : ∀ choice, ¬ D.Stray i info choice → choice ∈ law.support) :
    FullSupport (D.tremble weight positive.le small.le i info law) := by
  intro choice
  unfold tremble
  by_cases stray : D.Stray i info choice
  · have usable : ∃ stray : PMF (N.Choice i info), ∀ choice,
        choice ∈ stray.support ↔ D.Stray i info choice := by
      let _ : Fintype {choice // D.Stray i info choice} := Fintype.ofFinite _
      let _ : Nonempty {choice // D.Stray i info choice} := ⟨⟨choice, stray⟩⟩
      refine ⟨(uniformLaw {choice // D.Stray i info choice}).map Subtype.val, fun other => ?_⟩
      rw [PMF.mem_support_map_iff]
      constructor
      · rintro ⟨chosen, _, rfl⟩
        exact chosen.2
      · exact fun chosen => ⟨⟨other, chosen⟩, mem_support_uniformLaw _, rfl⟩
    rw [dite_eq_left usable, PMF.mem_support_iff, mix_apply]
    exact (add_pos_of_pos_of_nonneg (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr positive).ne'
      ((PMF.mem_support_iff _ _).mp ((usable.choose_spec choice).mpr stray))) zero_le).ne'
  · have member := (PMF.mem_support_iff _ _).mp (carried choice stray)
    split_ifs with usable
    · rw [PMF.mem_support_iff, mix_apply]
      exact fun zero => mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne' member
        (add_eq_zero.mp zero).2
    · exact carried choice stray

/-- Trembling after a lottery is a lottery over trembling laws. -/
theorem bind_tremble {α : Type*} (weight : ℝ) (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    (i : ι) (info : N.InfoState i) (lottery : PMF α) (law : α → PMF (N.Choice i info)) :
    (lottery.bind fun option => D.tremble weight nonnegative small i info (law option)) =
      D.tremble weight nonnegative small i info (lottery.bind law) := by
  unfold tremble
  split_ifs with usable
  · calc _ = lottery.bind fun option => (law option).bind fun choice =>
          mix weight nonnegative small usable.choose (PMF.pure choice) := by
          simp only [bind_mix_pure]
      _ = _ := by rw [← PMF.bind_bind, bind_mix_pure]
  · rfl

/-- A trembling law depends continuously on the law. -/
theorem tremble_continuous {weight : ℝ} (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    {i : ι} {info : N.InfoState i} {laws : ℕ → PMF (N.Choice i info)}
    {law : PMF (N.Choice i info)} (converges : PMFConvergesPointwise laws law) :
    PMFConvergesPointwise (fun n => D.tremble weight nonnegative small i info (laws n))
      (D.tremble weight nonnegative small i info law) := by
  unfold tremble
  split_ifs with usable
  · exact converges.mix_right nonnegative small _
  · exact converges

/-- Vanishing trembles do not matter in the limit. -/
theorem tremble_converges {weight : ℕ → ℝ} (nonnegative : ∀ n, 0 ≤ weight n)
    (small : ∀ n, weight n ≤ 1) (vanishes : Tendsto weight atTop (nhds 0))
    {i : ι} {info : N.InfoState i} {laws : ℕ → PMF (N.Choice i info)}
    {law : PMF (N.Choice i info)} (converges : PMFConvergesPointwise laws law) :
    PMFConvergesPointwise
      (fun n => D.tremble (weight n) (nonnegative n) (small n) i info (laws n)) law := by
  unfold tremble
  split_ifs with usable
  · have joined := converges.bind (targetKernel := PMF.pure) fun choice =>
      pmfConvergesPointwise_mix_zero weight nonnegative small vanishes usable.choose
        (PMF.pure choice)
    simpa only [bind_mix_pure, PMF.bind_pure] using joined
  · exact converges

variable [T.FiniteMovers] [E.FiniteMovers]

/-- The profile follows the program and the lotteries up to trembles. -/
def Trembles (D : Delivery M N) (weight : ℝ) (nonnegative : 0 ≤ weight) (small : weight ≤ 1)
    (profile : (i : ι) → N.BehavioralPolicy i) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) : Prop :=
  ∀ i info, D.Asked i info → profile i info =
    D.tremble weight nonnegative small i info (D.carry program lottery i info)

omit [T.FiniteMovers] [E.FiniteMovers] in
/-- A sequence of laws that keeps a share of every step of the chain keeps a share of the
chain. -/
theorem le_of_chain_step {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)}
    {law : ℕ → PMF (Option (T.History × D.Record))} {factor : ℝ≥0∞}
    (start : law 0 = PMF.pure (D.place E.initHistory))
    (step : ∀ n place, factor * (law n).bind (D.chain program lottery) (some place) ≤
      law (n + 1) (some place)) (n : ℕ) (place : T.History × D.Record) :
    factor ^ n * D.chainLaw program lottery n (some place) ≤ law n (some place) := by
  induction n generalizing place with
  | zero =>
      rw [pow_zero, one_mul, start]
      exact le_rfl
  | succ n ih =>
      calc _ = factor * ∑' before, factor ^ n * D.chainLaw program lottery n before *
              D.chain program lottery before (some place) := by
            rw [chainLaw_succ, PMF.bind_apply, pow_succ', mul_assoc, ← ENNReal.tsum_mul_left]
            simp only [mul_assoc]
        _ ≤ factor * ∑' before, law n before * D.chain program lottery before (some place) := by
            refine mul_le_mul_right (tsum_le_tsum fun before => ?_) _
            cases before with
            | none => simp [chain]
            | some before => exact mul_le_mul_left (ih before) _
        _ ≤ _ := by
            rw [← PMF.bind_apply]
            exact step n place

omit [T.FiniteMovers] in
/-- A lower bound on every step is a lower bound on play. -/
theorem le_placeLaw_of_step {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    {factor : ℝ≥0∞}
    (step : ∀ h place, factor * D.chain program lottery (D.place h) (some place) ≤
      (N.runBehavioralFrom profile 1 h).map D.place (some place)) (n : ℕ)
    (place : T.History × D.Record) :
    factor ^ n * D.chainLaw program lottery n (some place) ≤
      D.placeLaw profile n (some place) := by
  refine le_of_chain_step (law := D.placeLaw profile) ?_ (fun n place => ?_) n place
  · rw [placeLaw, InformationModel.runBehavioral,
      show N.runBehavioralFrom profile 0 E.initHistory = PMF.pure E.initHistory from rfl,
      PMF.pure_map]
  · calc _ = ∑' h, N.runBehavioral profile n h *
            (factor * D.chain program lottery (D.place h) (some place)) := by
          rw [placeLaw, PMF.bind_map, PMF.bind_apply, ← ENNReal.tsum_mul_left]
          simp only [Function.comp_apply, mul_left_comm]
      _ ≤ ∑' h, N.runBehavioral profile n h *
            (N.runBehavioralFrom profile 1 h).map D.place (some place) :=
          tsum_le_tsum fun h => mul_le_mul_right (step h place) _
      _ = _ := by
          rw [← PMF.bind_apply, placeLaw, InformationModel.runBehavioral,
            InformationModel.runBehavioral, N.runBehavioralFrom_add, PMF.map_bind]

omit [T.FiniteMovers] in
/-- An upper bound on every step is an upper bound on play. -/
theorem placeLaw_le_of_step {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (step : ∀ h place, (N.runBehavioralFrom profile 1 h).map D.place (some place) ≤
      D.chain program lottery (D.place h) (some place)) (n : ℕ)
    (place : T.History × D.Record) :
    D.placeLaw profile n (some place) ≤ D.chainLaw program lottery n (some place) := by
  induction n generalizing place with
  | zero =>
      rw [placeLaw, InformationModel.runBehavioral,
        show N.runBehavioralFrom profile 0 E.initHistory = PMF.pure E.initHistory from rfl,
        PMF.pure_map]
      exact le_rfl
  | succ n ih =>
      calc _ = ∑' h, N.runBehavioral profile n h *
              (N.runBehavioralFrom profile 1 h).map D.place (some place) := by
            rw [← PMF.bind_apply, placeLaw, InformationModel.runBehavioral,
              InformationModel.runBehavioral, N.runBehavioralFrom_add, PMF.map_bind]
        _ ≤ ∑' h, N.runBehavioral profile n h *
              D.chain program lottery (D.place h) (some place) :=
            tsum_le_tsum fun h => mul_le_mul_right (step h place) _
        _ = ∑' before, D.placeLaw profile n before *
              D.chain program lottery before (some place) := by
            rw [← PMF.bind_apply (p := D.placeLaw profile n), placeLaw, PMF.bind_map,
              PMF.bind_apply]
            rfl
        _ ≤ _ := by
            rw [chainLaw_succ, PMF.bind_apply]
            refine tsum_le_tsum fun before => ?_
            cases before with
            | none => simp [chain]
            | some before => exact mul_le_mul_left (ih before) _

/-- One step of trembling play, seen at the regular places. -/
theorem Laws.exists_step_factor (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight ≤ 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small profile program lottery) (h : E.History) :
    ∃ factor : ℝ≥0∞, ENNReal.ofReal (1 - weight) ≤ factor ∧ factor ≤ 1 ∧ ∀ place,
      (N.runBehavioralFrom profile 1 h).map D.place (some place) =
        factor * D.chain program lottery (D.place h) (some place) := by
  have le_one : ENNReal.ofReal (1 - weight) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (by linarith)
  cases placed : D.place h with
  | none =>
      refine ⟨1, le_one, le_rfl, fun place => ?_⟩
      rw [laws.step_of_irregular profile placed, one_mul]
      rfl
  | some before =>
      obtain ⟨x, d⟩ := before
      by_cases ended : D.Over d
      · refine ⟨1, le_one, le_rfl, fun place => ?_⟩
        rw [laws.step_of_over profile placed ended, one_mul, chain, ite_eq_left ended]
      · have running : ¬ E.terminal h.state := fun terminal => ended ⟨h, x, placed, terminal⟩
        by_cases asked : ∃ i, E.active h.state i
        swap
        · refine ⟨1, le_one, le_rfl, fun place => ?_⟩
          rw [laws.step_of_carry (program := program) (lottery := lottery) placed running
            fun i active => (asked ⟨i, active⟩).elim, one_mul, chain, ite_eq_right ended]
        obtain ⟨i, active⟩ := asked
        have regular := laws.step_of_carry (profile := D.carry program lottery) placed running
          fun _ _ => rfl
        rw [laws.step_of_active _ running active, PMF.map_bind] at regular
        obtain ⟨chance, from', upTo, stray, atMost, strays, same⟩ :=
          exists_tremble_eq (D := D) weight nonnegative small i (N.infoOf i h.trace)
            (D.carry program lottery i (N.infoOf i h.trace))
        refine ⟨ENNReal.ofReal (1 - chance), ENNReal.ofReal_le_ofReal (by linarith),
          ENNReal.ofReal_le_one.mpr (by linarith), fun place => ?_⟩
        rw [laws.step_of_active profile running active,
          trembles i _ (.of_active placed running active), same, PMF.map_bind, mix_bind,
          regular, mix_apply, chain, ite_eq_right ended]
        by_cases never : chance = 0
        · rw [never, ENNReal.ofReal_zero, zero_mul, zero_add]
        · rw [show (stray.bind fun choice => (h.follow
              (E.singletonJoint i choice.1)).map D.place) (some place) = 0 from ?_, mul_zero,
            zero_add]
          rw [← not_ne_iff, ← PMF.mem_support_iff, PMF.mem_support_bind_iff]
          rintro ⟨choice, chosen, reached⟩
          obtain ⟨later, member, found⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          rw [laws.strays placed running active choice (strays never choice chosen) later
            member] at found
          cases found

/-- Trembles take at most a factor near one from the probability of regular play. -/
theorem Laws.le_placeLaw (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight ≤ 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small profile program lottery) (n : ℕ)
    (place : T.History × D.Record) :
    ENNReal.ofReal (1 - weight) ^ n * D.chainLaw program lottery n (some place) ≤
      D.placeLaw profile n (some place) :=
  le_placeLaw_of_step (fun h place => by
    obtain ⟨factor, above, _, step⟩ := laws.exists_step_factor trembles h
    rw [step]
    exact mul_le_mul_left above _) n place

/-- If every step of regular play keeps a share of a step with other lotteries, then trembling play
keeps a share of play with these lotteries. -/
theorem Laws.le_placeLaw_of_share (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight ≤ 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery other : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small profile program lottery) {share : ℝ≥0∞}
    (atMost : share ≤ 1)
    (shares : ∀ {i h x d}, D.Acting i h x d → ∀ decided,
      share * D.decide program other (D.keyOf d) i (M.infoOf i x.trace) decided ≤
        D.decide program lottery (D.keyOf d) i (M.infoOf i x.trace) decided) (n : ℕ)
    (place : T.History × D.Record) :
    (ENNReal.ofReal (1 - weight) * share) ^ n * D.chainLaw program other n (some place) ≤
      D.placeLaw profile n (some place) := by
  refine le_placeLaw_of_step (fun h place => ?_) n place
  obtain ⟨factor, above, _, step⟩ := laws.exists_step_factor trembles h
  rw [step, mul_assoc]
  refine mul_le_mul' above ?_
  cases placed : D.place h with
  | none => exact mul_le_of_le_one_left' atMost
  | some before =>
      obtain ⟨x, d⟩ := before
      rw [chain, chain]
      split_ifs with ended
      · exact mul_le_of_le_one_left' atMost
      cases turn : D.turn d with
      | none =>
          rw [move_of_idle turn, move_of_idle turn]
          exact mul_le_of_le_one_left' atMost
      | some i =>
          rw [move_of_turn turn, move_of_turn turn, PMF.bind_apply, PMF.bind_apply,
            ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun decided => ?_
          rw [← mul_assoc]
          exact mul_le_mul_left (shares ⟨placed, turn⟩ decided) _

/-- Trembles do not make regular play more likely. -/
theorem Laws.placeLaw_le (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight ≤ 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small profile program lottery) (n : ℕ)
    (place : T.History × D.Record) :
    D.placeLaw profile n (some place) ≤ D.chainLaw program lottery n (some place) :=
  placeLaw_le_of_step (fun h place => by
    obtain ⟨factor, _, below, step⟩ := laws.exists_step_factor trembles h
    rw [step]
    exact mul_le_of_le_one_left' below) n place

/-- An irregular history comes from a stray choice or from a failure. -/
private theorem first_irregular (laws : D.Laws) (h : E.History) (irregular : D.place h = none) :
    ∃ n first x d, first ≠ E.initHistory ∧ D.place first = none ∧
      D.place first.prior = some (x, d) ∧ E.ReachesWithin n first h := by
  obtain ⟨state, trace⟩ := h
  induction trace with
  | start =>
      obtain ⟨_, placed, _⟩ := laws.start
      exact absurd (irregular.symm.trans placed) (by simp)
  | extend prior joint legal realized ih =>
      cases before : D.place ⟨_, prior⟩ with
      | some place =>
          exact ⟨0, _, place.1, place.2,
            History.extend_ne_initHistory ⟨_, prior⟩ legal realized, irregular, before, .refl _ _⟩
      | none =>
          obtain ⟨n, first, x, d, later, none', placed, reaches⟩ := ih before
          exact ⟨n + 1, first, x, d, later, none', placed,
            reaches.trans (.step joint legal realized (.refl 0 _))⟩

omit [DecidableEq ι] in
/-- Reach weights decrease along play. -/
theorem historyReachWeight_le_of_reachesWithin (N : InformationModel E)
    (profile : (i : ι) → N.BehavioralPolicy i) {n : ℕ} {first last : E.History}
    (reaches : E.ReachesWithin n first last) :
    N.historyReachWeight profile last ≤ N.historyReachWeight profile first := by
  induction reaches with
  | refl => exact le_rfl
  | @step _ start _ _ legal _ realized _ ih =>
      refine ih.trans ?_
      rw [← reach_mul_step N profile (start.extend_ne_initHistory legal realized) rfl]
      exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)

/-- An irregular history that looks like a turn is as unlikely as one tremble. -/
theorem Laws.reach_le_of_irregular (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight ≤ 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small profile program lottery) {h : E.History}
    (irregular : D.place h = none) {i : ι} (own : D.Own i (N.infoOf i h.trace)) :
    N.historyReachWeight profile h ≤ ENNReal.ofReal weight := by
  obtain ⟨n, first, x, d, later, stray', placed, reaches⟩ := first_irregular laws h irregular
  refine (historyReachWeight_le_of_reachesWithin N profile reaches).trans ?_
  have running : ¬ E.terminal first.prior.state := by
    obtain ⟨_, trace⟩ := first
    cases trace with
    | start => exact (later rfl).elim
    | extend prior joint legal realized => exact legal.1
  have never {profile : (i : ι) → N.BehavioralPolicy i} (plays : ∀ i, E.active first.prior.state i →
      profile i (N.infoOf i first.prior.trace) = D.carry program lottery i _) :
      N.runBehavioralFrom profile 1 first.prior first = 0 := by
    rw [← not_ne_iff, ← PMF.mem_support_iff]
    exact fun member => laws.visible placed (laws.fails_of_step placed running plays member stray')
      rfl stray' reaches own
  rw [← reach_mul_step N profile later rfl]
  refine (mul_le_of_le_one_left' (PMF.coe_le_one _ _)).trans ?_
  by_cases asked : ∃ j, E.active first.prior.state j
  swap
  · rw [never fun j active => (asked ⟨j, active⟩).elim]
    exact zero_le
  obtain ⟨j, active⟩ := asked
  obtain ⟨chance, from', upTo, stray, atMost, _, same⟩ :=
    exists_tremble_eq (D := D) weight nonnegative small j (N.infoOf j first.prior.trace)
      (D.carry program lottery j (N.infoOf j first.prior.trace))
  have regular := never (profile := D.carry program lottery) fun _ _ => rfl
  rw [laws.step_of_active _ running active] at regular
  rw [laws.step_of_active profile running active, trembles j _ (.of_active placed running active),
    same, mix_bind, mix_apply, regular, mul_zero, add_zero]
  exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans (ENNReal.ofReal_le_ofReal atMost)

end GameTheory.Protocol.InformationModel.Delivery
