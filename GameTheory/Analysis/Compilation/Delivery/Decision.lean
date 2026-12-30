module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Convergence
public import GameTheory.Math.Probability.ExpectationMixture
public import GameTheory.Math.Probability.FiberSums
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Sending now or keeping silent

A player chooses an action, or omits it. An action is sent at one of several chances, which
the player picks by lotteries, and an omission is never sent. So a player that has sent nothing
yet may be late, or it may have omitted its action
(`GameTheory.Protocol.InformationModel.Delivery.unsent`).

If the player chooses again at every chance, it has to take into account how likely each of the
two is by now (`GameTheory.Protocol.InformationModel.Delivery.decision`). Then sending late says
nothing about the action that sending on time does not say
(`GameTheory.Protocol.InformationModel.Delivery.unsent_mul_decision_some`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open Math.Probability Filter
open scoped ENNReal

/-- The probability that nothing was sent, if a share `rest` of what is to be sent is still
unsent, and the action is omitted with probability `omitted`. -/
def unsent (rest omitted : ℝ≥0∞) : ℝ≥0∞ := rest + (1 - rest) * omitted

/-- The probability of deciding about the action now, if nothing was sent before. Otherwise the
player keeps silent. -/
def ready (rest omitted : ℝ≥0∞) : ℝ :=
  if omitted = 0 then 1 else (rest / unsent rest omitted).toReal

variable {rest omitted : ℝ≥0∞}

@[simp] theorem unsent_one : unsent 1 omitted = 1 := by simp [unsent]

theorem rest_le_unsent : rest ≤ unsent rest omitted := le_add_of_nonneg_right zero_le

theorem omitted_le_unsent (small : rest ≤ 1) (proper : omitted ≤ 1) :
    omitted ≤ unsent rest omitted := by
  calc omitted = (rest + (1 - rest)) * omitted := by rw [add_tsub_cancel_of_le small, one_mul]
    _ = rest * omitted + (1 - rest) * omitted := add_mul _ _ _
    _ ≤ _ := add_le_add_left (mul_le_of_le_one_right' proper) _

theorem unsent_le_one (small : rest ≤ 1) (proper : omitted ≤ 1) : unsent rest omitted ≤ 1 :=
  (add_le_add_right (mul_le_of_le_one_right' proper) _).trans_eq (add_tsub_cancel_of_le small)

theorem unsent_ne_top (small : rest ≤ 1) (proper : omitted ≤ 1) : unsent rest omitted ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (unsent_le_one small proper)

theorem ready_mem : 0 ≤ ready rest omitted ∧ ready rest omitted ≤ 1 := by
  unfold ready
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.div_le_of_le_mul
      (by rw [one_mul]; exact rest_le_unsent))

theorem unsent_mul_ready (small : rest ≤ 1) (proper : omitted ≤ 1) :
    unsent rest omitted * ENNReal.ofReal (ready rest omitted) = rest := by
  unfold ready
  split_ifs with never
  · simp [unsent, never]
  · have nonzero : unsent rest omitted ≠ 0 :=
      ((pos_iff_ne_zero.mpr never).trans_le (omitted_le_unsent small proper)).ne'
    have finite := unsent_ne_top small proper
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top small)
      nonzero), ENNReal.mul_div_cancel nonzero finite]

variable {Way α : Type*}

/-- The probability of the omission. -/
def omits (omission : Option α) (law : PMF α) : ℝ≥0∞ := omission.elim 0 law

theorem omits_le_one (omission : Option α) (law : PMF α) : omits omission law ≤ 1 := by
  cases omission with
  | none => exact zero_le_one
  | some choice => exact PMF.coe_le_one _ _

open Classical in
/-- **What a player does that has sent nothing yet**: `none` if it keeps silent. -/
def decision (rest : ℝ≥0∞) (lottery : PMF (Option Way)) (omission : Option α) (law : PMF α) :
    PMF (Option (Way × α)) :=
  mix (ready rest (omits omission law)) ready_mem.1 ready_mem.2
    (lottery.bind fun way => way.elim (PMF.pure none) fun way =>
      law.map fun choice => if omission = some choice then none else some (way, choice))
    (PMF.pure none)

variable {lottery : PMF (Option Way)} {omission : Option α} {law : PMF α}

open Classical in
private theorem act_some (way : Way) (choice : α) :
    (lottery.bind fun way => way.elim (PMF.pure none) fun way =>
      law.map fun choice => if omission = some choice then none else some (way, choice))
        (some (way, choice)) =
      if omission = some choice then 0 else lottery (some way) * law choice := by
  rw [PMF.bind_apply, tsum_option]
  simp only [Option.elim_none, PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add,
    Option.elim_some]
  rw [tsum_eq_single way fun other different => ?_, PMF.map_apply]
  · rw [tsum_eq_single choice fun other different => ?_]
    · by_cases same : omission = some choice <;> simp [same]
    · by_cases same : omission = some other <;> simp [same, Ne.symm different]
  · rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro other'
    by_cases same : omission = some other' <;> simp [same, Ne.symm different]

open Classical in
/-- Sending says the same about the action at every chance. -/
theorem unsent_mul_decision_some (small : rest ≤ 1) (way : Way) (choice : α) :
    unsent rest (omits omission law) * decision rest lottery omission law (some (way, choice)) =
      if omission = some choice then 0 else rest * (lottery (some way) * law choice) := by
  rw [decision, mix_apply, act_some]
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
  rw [← mul_assoc, unsent_mul_ready small (omits_le_one _ _)]
  split_ifs <;> simp

/-- Silence leaves the player with one chance less. -/
theorem unsent_mul_decision_none (small : rest ≤ 1) :
    unsent rest (omits omission law) * decision rest lottery omission law none =
      unsent (rest * lottery none) (omits omission law) := by
  classical
  set decided := decision rest lottery omission law with isDecision
  set p := omits omission law with isOmitted
  have proper : p ≤ 1 := omits_le_one _ _
  let q : ℝ≥0∞ := ∑' choice, if omission = some choice then 0 else law choice
  let s : ℝ≥0∞ := ∑' way, lottery (some way)
  have acts : p + q = 1 := by
    rw [← PMF.tsum_coe law, isOmitted]
    cases omission with
    | none => simp [omits, q]
    | some omission =>
        rw [tsum_eq_add_tsum_ite omission]
        simp only [omits, Option.elim_some, q, Option.some.injEq, eq_comm]
  have ways : lottery none + s = 1 := (tsum_option _).symm.trans lottery.tsum_coe
  have left : rest + (1 - rest) = 1 := add_tsub_cancel_of_le small
  have less : rest * lottery none ≤ 1 := mul_le_one small (PMF.coe_le_one _ _)
  have total : unsent rest p * decided none + rest * s * q = unsent rest p := by
    have sum := (tsum_option _).symm.trans decided.tsum_coe
    calc _ = unsent rest p * decided none +
          ∑' place, unsent rest p * decided (some place) := by
          refine congrArg _ ?_
          rw [tsum_prod', mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun way => ?_
          rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun choice => ?_
          rw [isDecision, isOmitted, unsent_mul_decision_some small]
          split_ifs <;> simp
      _ = _ := by rw [ENNReal.tsum_mul_left, ← mul_add, sum, mul_one]
  have others : 1 - rest * lottery none = (1 - rest) + rest * s := by
    refine ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top less) ?_
    calc (1 : ℝ≥0∞) = rest * (lottery none + s) + (1 - rest) := by rw [ways, mul_one, left]
      _ = _ := by ring
  have finite : rest * s * q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mul_le_one (mul_le_one small ((le_add_of_nonneg_left zero_le).trans_eq ways))
      ((le_add_of_nonneg_left zero_le).trans_eq acts))
  refine (ENNReal.add_left_inj finite).mp (total.trans ?_)
  rw [unsent, unsent, others]
  calc rest + (1 - rest) * p = rest * (lottery none + s * (p + q)) + (1 - rest) * p := by
        rw [acts, mul_one, ways, mul_one]
    _ = _ := by ring

/-- What can be decided. -/
theorem mem_decision {way : Way} {choice : α}
    (member : some (way, choice) ∈ (decision rest lottery omission law).support) :
    omission ≠ some choice ∧ some way ∈ lottery.support ∧ choice ∈ law.support := by
  classical
  rw [PMF.mem_support_iff, decision, mix_apply, act_some] at member
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero] at member
  have nonzero := right_ne_zero_of_mul member
  refine ⟨fun same => nonzero (ite_eq_left same), ?_⟩
  rw [ite_eq_right fun same => nonzero (ite_eq_left same)] at nonzero
  exact ⟨(PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul nonzero),
    (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul nonzero)⟩

/-- **Whenever a player speaks, it says what the program says.** If an omission reads like silence,
then what can be read from a decision is a draw whether to speak now, and then the program's
law. -/
theorem decision_map {β : Type*} {nothing : β} {read : Option (Way × α) → β} {said : α → β}
    (silent : read none = nothing) (omitted : ∀ choice, omission = some choice →
      said choice = nothing)
    (speaks : ∀ way choice, omission ≠ some choice → read (some (way, choice)) = said choice) :
    (decision rest lottery omission law).map read =
      (mix (ready rest (omits omission law)) ready_mem.1 ready_mem.2 (lottery.map Option.isSome)
        (PMF.pure false)).bind fun now => if now then law.map said else PMF.pure nothing := by
  classical
  rw [decision, mix_map, mix_bind, PMF.pure_map, PMF.pure_bind, silent, PMF.map_bind, PMF.bind_map]
  refine congrArg (fun acts => mix _ _ _ (lottery.bind acts) _) (funext fun way => ?_)
  cases way with
  | none => exact (PMF.pure_map _ _).trans (congrArg PMF.pure silent)
  | some way =>
      refine (PMF.map_comp _ _ _).trans (congrArg (PMF.map · law) (funext fun choice => ?_))
      by_cases gone : omission = some choice
      · exact (congrArg read (ite_eq_left gone)).trans (silent.trans (omitted choice gone).symm)
      · exact (congrArg read (ite_eq_right gone)).trans (speaks way choice gone)

/-- A player that does not omit its action sends it by its lottery. -/
theorem decision_of_never (never : omits omission law = 0) :
    decision rest lottery omission law = lottery.bind fun way => way.elim (PMF.pure none)
      fun way => law.map fun choice => some (way, choice) := by
  classical
  have sure : ready rest (omits omission law) = 1 := ite_eq_left never
  simp only [decision, sure, mix_one]
  refine congrArg _ (funext fun way => ?_)
  cases way with
  | none => rfl
  | some way =>
      refine map_congr_on_support _ fun choice member => ite_eq_right fun offered => ?_
      rw [offered] at never
      exact (PMF.mem_support_iff _ _).mp member never

/-- If nothing is left to send, then a player that might have omitted its action has omitted
it. -/
theorem decision_of_late (omitted : omits omission law ≠ 0) :
    decision 0 lottery omission law = PMF.pure none := by
  have sure : ready 0 (omits omission law) = 0 := by simp [ready, omitted]
  simp only [decision, sure, mix_zero]

/-- At least what is sent now, if anything was left to send. -/
theorem le_decision_none (small : rest ≤ 1) :
    rest * lottery none ≤ decision rest lottery omission law none :=
  calc _ ≤ unsent (rest * lottery none) (omits omission law) := rest_le_unsent
    _ = unsent rest (omits omission law) * decision rest lottery omission law none :=
        (unsent_mul_decision_none small).symm
    _ ≤ _ := mul_le_of_le_one_left' (unsent_le_one small (omits_le_one _ _))

open Classical in
theorem le_decision_some (small : rest ≤ 1) (way : Way) (choice : α) :
    (if omission = some choice then 0 else rest * (lottery (some way) * law choice)) ≤
      decision rest lottery omission law (some (way, choice)) := by
  rw [← unsent_mul_decision_some small]
  exact mul_le_of_le_one_left' (unsent_le_one small (omits_le_one _ _))

open Classical in
theorem decision_some_le (way : Way) (choice : α) :
    decision rest lottery omission law (some (way, choice)) ≤
      if omission = some choice then 0 else lottery (some way) * law choice := by
  rw [decision, mix_apply, act_some]
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ready_mem.2)

/-- Drawing the lottery first changes nothing. -/
theorem decision_bind {β : Type*} (first : PMF β) (lotteries : β → PMF (Option Way)) :
    decision rest (first.bind lotteries) omission law =
      first.bind fun b => decision rest (lotteries b) omission law := by
  ext place
  simp only [decision, PMF.bind_bind, mix_apply, PMF.bind_apply _ (fun b => mix _ _ _ _ _)]
  simp only [mul_add, mul_left_comm (first _)]
  rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rfl

section Limits

variable {rests : ℕ → ℝ≥0∞} {omitting : ℕ → ℝ≥0∞}

/-- A player that never omits its choice sends it, if the approach omits it rarely enough. -/
theorem ready_tends_one (small : ∀ n, rests n ≤ 1) (positive : ∀ n, rests n ≠ 0)
    (rare : Tendsto (fun n => omitting n / rests n) atTop (nhds 0)) :
    Tendsto (fun n => ready (rests n) (omitting n)) atTop (nhds 1) := by
  have finite (n : ℕ) : rests n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (small n)
  have below (n : ℕ) :
      1 - omitting n / rests n ≤ ENNReal.ofReal (ready (rests n) (omitting n)) := by
    refine tsub_le_iff_right.mpr ?_
    by_cases never : omitting n = 0
    · rw [ready, ite_eq_left never, ENNReal.ofReal_one]
      exact le_add_of_nonneg_right zero_le
    rw [ready, ite_eq_right never]
    have nonzero : unsent (rests n) (omitting n) ≠ 0 :=
      ((pos_iff_ne_zero.mpr (positive n)).trans_le rest_le_unsent).ne'
    by_cases top : unsent (rests n) (omitting n) = ⊤
    · have : omitting n = ⊤ := by
        by_contra other
        refine (ENNReal.add_ne_top.mpr ⟨finite n, ENNReal.mul_ne_top ?_ other⟩) top
        exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      rw [this, ENNReal.top_div_of_ne_top (finite n)]
      simp
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (finite n) nonzero)]
    calc (1 : ℝ≥0∞) = unsent (rests n) (omitting n) / unsent (rests n) (omitting n) :=
          (ENNReal.div_self nonzero top).symm
      _ ≤ (rests n + omitting n) / unsent (rests n) (omitting n) :=
          ENNReal.div_le_div_right (add_le_add le_rfl (mul_le_of_le_one_left' tsub_le_self)) _
      _ = rests n / unsent (rests n) (omitting n) + omitting n / unsent (rests n) (omitting n) :=
          ENNReal.add_div
      _ ≤ _ := add_le_add le_rfl (ENNReal.div_le_div_left rest_le_unsent _)
  have limit : Tendsto (fun n => ENNReal.ofReal (ready (rests n) (omitting n))) atTop
      (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds below
      fun n => ENNReal.ofReal_le_one.mpr ready_mem.2
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) rare
      (Or.inl ENNReal.one_ne_top)
  have real := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp limit
  simpa only [Function.comp_def, ENNReal.toReal_ofReal ready_mem.1, ENNReal.toReal_one] using real

/-- If little is left to send, then a player that might omit its choice is silent because it
omits it. -/
theorem ready_tends_zero {omitted : ℝ≥0∞} (nonzero : omitted ≠ 0) (small : ∀ n, rests n ≤ 1)
    (proper : ∀ n, omitting n ≤ 1) (left : Tendsto rests atTop (nhds 0))
    (converges : Tendsto omitting atTop (nhds omitted)) :
    Tendsto (fun n => ready (rests n) (omitting n)) atTop (nhds 0) := by
  have quotient : Tendsto (fun n => rests n / omitting n) atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.div left (Or.inr nonzero) converges (Or.inr ENNReal.zero_ne_top)
  have bounded : ∀ᶠ n in atTop, ready (rests n) (omitting n) ≤ (rests n / omitting n).toReal := by
    have away : ∀ᶠ n in atTop, omitting n ≠ 0 := converges.eventually_ne nonzero
    refine away.mono fun n away => ?_
    rw [ready, ite_eq_right away]
    exact ENNReal.toReal_mono (ENNReal.div_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (small n)) away)
      (ENNReal.div_le_div_left (omitted_le_unsent (small n) (proper n)) _)
  have real := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp quotient
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds real
    (Eventually.of_forall fun n => ready_mem.1) bounded

/-- For a fixed probability of the omission, the decision depends continuously on what is left. -/
theorem ready_continuous (proper : omitted ≤ 1) (small : rest ≤ 1)
    (converges : Tendsto rests atTop (nhds rest)) :
    Tendsto (fun n => ready (rests n) omitted) atTop (nhds (ready rest omitted)) := by
  by_cases never : omitted = 0
  · simp only [ready, never, ↓reduceIte]
    exact tendsto_const_nhds
  simp only [ready, never, ↓reduceIte]
  have nonzero : unsent rest omitted ≠ 0 :=
    ((pos_iff_ne_zero.mpr never).trans_le (omitted_le_unsent small proper)).ne'
  have finite : rest ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top small
  refine (ENNReal.tendsto_toReal (ENNReal.div_ne_top finite nonzero)).comp ?_
  refine ENNReal.Tendsto.div converges (Or.inr nonzero) ?_ (Or.inr finite)
  exact converges.add (ENNReal.Tendsto.mul_const (ENNReal.Tendsto.sub tendsto_const_nhds
    converges (Or.inl ENNReal.one_ne_top)) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top proper)))

/-- Decisions converge if their parts do. -/
theorem decision_converges {lotteries : ℕ → PMF (Option Way)} {approach : ℕ → PMF α}
    (readies : Tendsto (fun n => ready (rests n) (omits omission (approach n))) atTop
      (nhds (ready rest (omits omission law))))
    (ways : PMFConvergesPointwise lotteries lottery) (laws : PMFConvergesPointwise approach law) :
    PMFConvergesPointwise (fun n => decision (rests n) (lotteries n) omission (approach n))
      (decision rest lottery omission law) := by
  classical
  refine PMFConvergesPointwise.mix (ways.bind fun way => ?_) _ _ readies
  cases way with
  | none => exact pmfConvergesPointwise_const _
  | some way => exact laws.map _

end Limits

end GameTheory.Protocol.InformationModel.Delivery
