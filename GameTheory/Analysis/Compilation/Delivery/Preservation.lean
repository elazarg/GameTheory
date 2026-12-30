module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Equilibrium
public import GameTheory.Analysis.Protocol.Decisions.SequentialFromNash
public import GameTheory.Analysis.Protocol.Decisions.SharedLotteries

@[expose] public section

/-! # Sequential equilibria survive delivery

A sequential equilibrium of a program gives one of the delivered game, in which players
send at their first chance, choose their other ways by lotteries that depend on
their keys, and make the choices of the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability Filter
open scoped ENNReal

/-- A positive number below finitely many positive bounds. -/
private theorem exists_pos_le {α : Type*} [Finite α] [Nonempty α] (bound : α → ℝ≥0∞)
    (positive : ∀ a, bound a ≠ 0) {cap : ℝ} (capPositive : 0 < cap) :
    ∃ weight : ℝ, 0 < weight ∧ weight ≤ cap ∧ ∀ a, ENNReal.ofReal weight ≤ bound a := by
  obtain ⟨least, isLeast⟩ := Finite.exists_min bound
  have finite : min (bound least) 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have nonzero : min (bound least) 1 ≠ 0 := by
    rcases min_choice (bound least) 1 with same | same <;> rw [same]
    · exact positive least
    · exact one_ne_zero
  refine ⟨min cap (min (bound least) 1).toReal,
    lt_min capPositive (ENNReal.toReal_pos nonzero finite), min_le_left _ _, fun a => ?_⟩
  calc _ ≤ ENNReal.ofReal (min (bound least) 1).toReal :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = min (bound least) 1 := ENNReal.ofReal_toReal finite
    _ ≤ _ := (min_le_left _ _).trans (isLeast a)

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

omit [DecidableEq ι] [T.FiniteMovers] [E.FiniteMovers] in
/-- A player who is asked to act has a decision. -/
theorem Asked.isDecisionInfo [DecidableEq ι] {D : Delivery M N} {i : ι} {info : N.InfoState i}
    (asked : D.Asked i info) : N.IsDecisionInfo i info := by
  obtain ⟨h, x, d, _, running, active, rfl⟩ := asked
  obtain ⟨site, same⟩ := N.exists_informationSite_of_active i h running active
  rw [← same]
  exact site.2

omit [T.FiniteMovers] [E.FiniteMovers] in
/-- Fully mixed lotteries and programs make every choice that is not stray. -/
theorem mem_respond_support {rest : ℝ≥0∞} (small : rest ≤ 1) (left : rest ≠ 0) {i : ι}
    {info : N.InfoState i} {lottery : PMF (Option D.Way)}
    (full : FullSupport lottery) {law : PMF (M.Choice i (D.view i info))}
    (mixed : FullSupport law) {choice : N.Choice i info} (regular : ¬ D.Stray i info choice) :
    choice ∈ ((decision rest lottery (D.omission i (D.view i info)) law).map
      (D.respond i info)).support := by
  classical
  refine (PMF.mem_support_map_iff _ _ _).mpr ?_
  by_cases still : choice = D.silence i info
  · refine ⟨none, (PMF.mem_support_iff _ _).mpr fun zero => ?_, still.symm⟩
    have below := le_decision_none (lottery := lottery) (omission := D.omission i (D.view i info))
      (law := law) small
    rw [zero, nonpos_iff_eq_zero] at below
    exact mul_ne_zero left (full none) below
  · obtain ⟨way, carried, offered, same⟩ : ∃ way carried,
        D.omission i (D.view i info) ≠ some carried ∧ D.play i info way carried = choice := by
      by_contra never
      exact regular ⟨still, fun _ way carried other same => never ⟨way, carried, other, same⟩⟩
    refine ⟨some (way, carried), (PMF.mem_support_iff _ _).mpr fun zero => ?_, same⟩
    have below := le_decision_some (lottery := lottery) (omission := D.omission i (D.view i info))
      (law := law) small way carried
    rw [zero, nonpos_iff_eq_zero, ite_eq_right offered] at below
    exact mul_ne_zero left (mul_ne_zero (full _) (mixed carried)) below

omit [E.FiniteMovers] [T.FiniteMovers] in
theorem mem_carry_support {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} (full : ∀ key, FullSupport (lottery key)) {i : ι}
    {info : N.InfoState i} (mixed : D.Own i info → FullSupport (program i (D.view i info)))
    {choice : N.Choice i info} (regular : ¬ D.Stray i info choice) :
    choice ∈ (D.carry program lottery i info).support := by
  by_cases own : D.Own i info
  · rw [carry_of_own own]
    exact mem_respond_support (rest_le_one _ _) (rest_ne_zero (fun key => full key none) _)
      (full _) (mixed own) regular
  · rw [carry_of_not_own own, PMF.mem_support_pure_iff]
    exact eq_silence_of_not_own own regular

/-- With fully mixed play, every regular place is reached. -/
theorem Laws.chainLaw_ne_zero [Finite E.History] (laws : D.Laws)
    {program : (i : ι) → M.BehavioralPolicy i}
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    {lottery : D.Key → PMF (Option D.Way)} (full : ∀ key, FullSupport (lottery key))
    {h : E.History} {place : T.History × D.Record} (placed : D.place h = some place) :
    D.chainLaw program lottery h.trace.length (some place) ≠ 0 := by
  classical
  let _ : Fintype E.History := Fintype.ofFinite _
  have positive : (0 : ℝ) < 1 / 2 := by norm_num
  have small : (1 / 2 : ℝ) < 1 := by norm_num
  let even (i : ι) (info : N.InfoState i) (finite : Finite (N.Choice i info)) :
      PMF (N.Choice i info) :=
    let _ := Fintype.ofFinite (N.Choice i info)
    let _ : Nonempty (N.Choice i info) := (D.carry program lottery i info).support_nonempty.nonempty
    uniformLaw (N.Choice i info)
  let base (i : ι) (info : N.InfoState i) : PMF (N.Choice i info) :=
    if D.Asked i info then D.carry program lottery i info
    else if finite : Finite (N.Choice i info) then even i info finite
    else D.carry program lottery i info
  let profile : (i : ι) → N.BehavioralPolicy i := fun i info =>
    D.tremble (1 / 2) positive.le small.le i info (base i info)
  have trembles : D.Trembles (1 / 2) positive.le small.le profile program lottery :=
    fun i info asked => congrArg (D.tremble (1 / 2) positive.le small.le i info)
      (show base i info = D.carry program lottery i info from ite_eq_left asked)
  have fully : ∀ i (site : N.InformationSite i), FullSupport (profile i site.1) := by
    intro i site
    have finite : Finite (N.Choice i site.1) :=
      N.finite_choice_of_played (N.site_mem_playedInformation site)
    refine tremble_fullSupport positive small fun choice regular => ?_
    by_cases asked : D.Asked i site.1
    · rw [show base i site.1 = D.carry program lottery i site.1 from ite_eq_left asked]
      exact mem_carry_support full (fun own => mixed i ⟨_, laws.isDecisionInfo own⟩) regular
    · rw [show base i site.1 = even i site.1 finite from
        (ite_eq_right asked).trans (dite_eq_left finite)]
      exact @mem_support_uniformLaw _ (_) (_) _
  have reached : h ∈ (N.runBehavioral profile h.trace.length).support :=
    (PMF.mem_support_iff _ _).mpr (N.historyReachWeight_pos_of_fullSupport profile fully h).ne'
  have here : some place ∈ (D.placeLaw profile h.trace.length).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨h, reached, placed⟩
  exact fun zero => here (nonpos_iff_eq_zero.mp
    ((laws.placeLaw_le trembles h.trace.length place).trans_eq zero))

/-- What a player knows at its turn is reached at least as often as any one place. -/
theorem Laws.placeLaw_le_mass (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i) {i : ι}
    {site : N.InformationSite i} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) (here : N.infoOf i h.trace = site.1) :
    D.placeLaw profile h.trace.length (some (x, d)) ≤ N.informationMass profile i site := by
  classical
  have alike (h' : E.History) (placed : D.place h' = some (x, d)) :
      ¬ E.terminal h'.state ∧ N.infoOf i h'.trace = site.1 := by
    have acts' : D.Acting i h' x d := ⟨placed, acts.2⟩
    exact ⟨(laws.acting acts').1, (laws.tells acts acts' rfl rfl).trans here⟩
  have inside : Function.support (fun h' => if some (x, d) = D.place h' then
      N.runBehavioral profile h.trace.length h' else 0) ⊆
      Set.range (Subtype.val : N.InformationHistory i site.1 → E.History) := by
    intro h' nonzero
    refine ⟨⟨h', (alike h' ?_).2⟩, rfl⟩
    by_contra different
    exact nonzero (ite_eq_right (Ne.symm different))
  rw [placeLaw, PMF.map_apply, informationMass]
  refine ((tsum_congr fun h' => by split_ifs <;> rfl).trans
    (Subtype.val_injective.tsum_eq inside).symm).trans_le (tsum_le_tsum fun h' => ?_)
  split_ifs with same
  · by_cases long : h'.1.trace.length = h.trace.length
    · rw [← long]
      exact le_rfl
    · rw [N.runBehavioral_prob_eq_zero_of_length_ne profile _ h'.1 (alike h'.1 same.symm).1 long]
      exact zero_le
  · exact zero_le

omit [T.FiniteMovers] [E.FiniteMovers] in
theorem le_rest {lottery : D.Key → PMF (Option D.Way)} {low : ℝ≥0∞}
    (below : ∀ key, low ≤ lottery key none) (keys : List D.Key) :
    low ^ keys.length ≤ rest lottery keys := by
  induction keys with
  | nil => simp [rest]
  | cons key keys ih =>
      rw [List.length_cons, pow_succ']
      exact mul_le_mul' (below key) ih

omit [T.FiniteMovers] [E.FiniteMovers] in
theorem rest_converges {lotteries : ℕ → D.Key → PMF (Option D.Way)}
    {lottery : D.Key → PMF (Option D.Way)}
    (converges : ∀ key, PMFConvergesPointwise (fun n => lotteries n key) (lottery key))
    (keys : List D.Key) :
    Tendsto (fun n => rest (lotteries n) keys) atTop (nhds (rest lottery keys)) := by
  induction keys with
  | nil => exact tendsto_const_nhds
  | cons key keys ih =>
      exact ENNReal.Tendsto.mul (converges key none) (Or.inr (ne_top_of_le_ne_top
        ENNReal.one_ne_top (rest_le_one _ _))) ih (Or.inr (PMF.apply_ne_top _ _))

omit [T.FiniteMovers] [E.FiniteMovers] in
/-- A player whose lotteries keep a share of others keeps a share of its decisions. -/
theorem share_mul_decide_le {program : (i : ι) → M.BehavioralPolicy i}
    {lottery other : D.Key → PMF (Option D.Way)} {part low : ℝ≥0∞} (small : low ≤ part)
    (below : ∀ key o, part * other key o ≤ lottery key o)
    (silent : ∀ key, low ≤ lottery key none) {bound : ℕ} (atMost : low ≤ 1) {key : D.Key}
    (short : (D.before key).length ≤ bound) (i : ι) (info : M.InfoState i)
    (decided : Option (D.Way × M.Choice i info)) :
    low ^ (bound + 1) * D.decide program other key i info decided ≤
      D.decide program lottery key i info decided := by
  classical
  have left : low ^ bound ≤ rest lottery (D.before key) :=
    (pow_le_pow_of_le_one zero_le atMost short).trans (le_rest silent _)
  have less := rest_le_one lottery (D.before key)
  rcases decided with _ | ⟨way, choice⟩
  · calc _ ≤ low ^ (bound + 1) := mul_le_of_le_one_right' (PMF.coe_le_one _ _)
      _ = low ^ bound * low := pow_succ _ _
      _ ≤ rest lottery (D.before key) * lottery key none := mul_le_mul' left (silent key)
      _ ≤ _ := le_decision_none less
  · refine le_trans ?_ (le_decision_some less way choice)
    refine (mul_le_mul_right (decision_some_le way choice) _).trans ?_
    split_ifs
    · rw [mul_zero]
    · calc _ = low ^ bound * (low * other key (some way) * program i info choice) := by ring
        _ ≤ _ := mul_le_mul' left (mul_le_mul_left
            ((mul_le_mul_left small _).trans (below key _)) _)

variable [Finite ι] [Finite T.History] [Finite E.History] [Finite D.Way]

/-- **Sequential equilibria survive delivery.** -/
theorem Laws.exists_sequentialEquilibrium (laws : D.Laws) {payoff : ι → T.History → ℝ}
    {payoff' : ι → E.History → ℝ} {floor : ι → ℝ} (stakes : D.Stakes payoff payoff' floor)
    (remembers : M.DecisionRecall) (remembers' : N.DecisionRecall)
    (ends : T.WellFoundedHistories) (ends' : E.WellFoundedHistories)
    {source : M.BehavioralAssessment}
    (equilibrium : source.IsSequentialEquilibrium remembers.decisionInformationAntichain ends
      payoff) :
    ∃ (target : N.BehavioralAssessment) (lottery : D.Key → PMF (Option D.Way))
      (hidden : D.Key → PMF D.Record), D.Follows laws source target lottery hidden ∧
      target.IsSequentialEquilibrium remembers'.decisionInformationAntichain ends' payoff' := by
  classical
  let _ : Fintype E.History := Fintype.ofFinite _
  let _ : Fintype D.Way := Fintype.ofFinite _
  obtain ⟨horizon, _, bounded⟩ := E.exists_pos_boundedHorizon
  obtain ⟨longest, short⟩ : ∃ longest, ∀ {h x d}, D.place h = some (x, d) →
      (D.waited d).length ≤ longest := by
    obtain ⟨longest, atMost⟩ := (Set.finite_range fun h : E.History =>
      (D.place h).elim 0 fun place => (D.waited place.2).length).bddAbove
    exact ⟨longest, fun {h x d} placed => by simpa [placed] using atMost ⟨h, rfl⟩⟩
  obtain ⟨⟨given, regular', tends'⟩, optimal⟩ :=
    (source.isSequentialEquilibrium_iff_locallyOptimal M remembers ends payoff).mp equilibrium
  let even : PMF (Option D.Way) := uniformLaw (Option D.Way)
  let part (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have partPositive (n : ℕ) : 0 < part n := by dsimp only [part]; positivity
  have partSmall (n : ℕ) : part n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have partVanishes : Tendsto part atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have partNonzero (n : ℕ) : ENNReal.ofReal (part n) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (partPositive n)).ne'
  have partVanishes' : Tendsto (fun n => ENNReal.ofReal (part n)) atTop (nhds 0) := by
    simpa using ENNReal.tendsto_ofReal partVanishes
  let low (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (part n) * even none
  have lowPart (n : ℕ) : low n ≤ ENNReal.ofReal (part n) :=
    mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  have lowSmall (n : ℕ) : low n ≤ 1 :=
    (lowPart n).trans (ENNReal.ofReal_le_one.mpr (partSmall n))
  have lowNonzero (n : ℕ) : low n ≠ 0 := mul_ne_zero (partNonzero n) (mem_support_uniformLaw none)
  -- Programs whose omissions vanish faster than what is left to send.
  let omitting (program : (i : ι) → M.BehavioralPolicy i) (i : ι) (x : T.History) : ℝ≥0∞ :=
    omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace))
  have omittingTends (i : ι) (x : T.History) (decides : M.IsDecisionInfo i (M.infoOf i x.trace)) :
      Tendsto (fun n => omitting (given n).strategy i x) atTop
        (nhds (omitting source.strategy i x)) := by
    simp only [omitting]
    cases D.omission i (M.infoOf i x.trace) with
    | none => exact tendsto_const_nhds
    | some choice => exact tends'.strategy i ⟨_, decides⟩ choice
  obtain ⟨index', increasing', rarely⟩ : ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ n i x,
      M.IsDecisionInfo i (M.infoOf i x.trace) → omitting source.strategy i x = 0 →
        omitting (given (index n)).strategy i x ≤
          ENNReal.ofReal (part n) * low n ^ longest := by
    refine extraction_forall_of_eventually (P := fun n m => ∀ i x,
      M.IsDecisionInfo i (M.infoOf i x.trace) → omitting source.strategy i x = 0 →
        omitting (given m).strategy i x ≤ ENNReal.ofReal (part n) * low n ^ longest) fun n => ?_
    refine eventually_all.mpr fun i => eventually_all.mpr fun x => ?_
    by_cases holds : M.IsDecisionInfo i (M.infoOf i x.trace) ∧ omitting source.strategy i x = 0
    · have tends := omittingTends i x holds.1
      rw [holds.2] at tends
      exact (tends.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr (mul_ne_zero (partNonzero n)
        (pow_ne_zero longest (lowNonzero n)))))).mono fun _ below _ _ => below.le
    · exact Eventually.of_forall fun _ decides never => (holds ⟨decides, never⟩).elim
  let programs (n : ℕ) := given (index' n)
  have regular (n : ℕ) := regular' (index' n)
  have tends : BehavioralAssessmentConvergesPointwise programs source :=
    ⟨fun i site choice => (tends'.1 i site choice).comp increasing'.tendsto_atTop,
      fun i site h => (tends'.2 i site h).comp increasing'.tendsto_atTop⟩
  let share (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / 2) * low n ^ (longest + 1)
  let bound (n : ℕ) (h : E.History) : ℝ≥0∞ := (D.place h).elim 1 fun place =>
    ENNReal.ofReal (part n) * (share n ^ h.trace.length *
      D.chainLaw (programs n).strategy (fun _ => even) h.trace.length (some place))
  have boundPositive (n : ℕ) (h : E.History) : bound n h ≠ 0 := by
    cases placed : D.place h with
    | none => simp [bound, placed]
    | some place =>
        simp only [bound, placed, Option.elim_some]
        exact mul_ne_zero (partNonzero n) (mul_ne_zero (pow_ne_zero _ (mul_ne_zero
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (pow_ne_zero _ (lowNonzero n))))
            (laws.chainLaw_ne_zero (regular n).1 (fun _ => mem_support_uniformLaw) placed))
  have _ : Nonempty E.History := ⟨E.initHistory⟩
  choose weight positive small below using fun n =>
    exists_pos_le (bound n) (boundPositive n) (cap := min (1 / 2) (part n))
      (lt_min (by norm_num) (partPositive n))
  have half (n : ℕ) : weight n ≤ 1 / 2 := (small n).trans (min_le_left _ _)
  have lessThanOne (n : ℕ) : weight n < 1 := (half n).trans_lt (by norm_num)
  have vanishes : Tendsto weight atTop (nhds 0) :=
    squeeze_zero (fun n => (positive n).le) (fun n => (small n).trans (min_le_right _ _))
      partVanishes
  let first (key : D.Key) (o : Option D.Way) : Option D.Way := (D.prompt key).elim o some
  let ways (n : ℕ) (law : PMF (Option D.Way)) : PMF (Option D.Way) :=
    mix (part n) (partPositive n).le (partSmall n) even law
  -- The lotteries that are used, for the lotteries that are drawn.
  let used (n : ℕ) (lotteries : D.Key → PMF (Option D.Way)) (key : D.Key) :
      PMF (Option D.Way) := ways n ((lotteries key).map (first key))
  have usedBelow (n lotteries key o) :
      ENNReal.ofReal (part n) * even o ≤ used n lotteries key o := by
    simp only [used, ways, mix_apply]
    exact le_add_of_nonneg_right zero_le
  let component (n : ℕ) (lotteries : D.Key → PMF (Option D.Way)) (i : ι)
      (info : N.InfoState i) (o : Option D.Way) : PMF (N.Choice i info) :=
    D.tremble (weight n) (positive n).le (lessThanOne n).le i info (if D.Own i info then
      (decision (rest (used n lotteries) (D.before (D.key i info)))
        (ways n (PMF.pure (first (D.key i info) o))) (D.omission i (D.view i info))
          ((programs n).strategy i (D.view i info))).map (D.respond i info)
      else PMF.pure (D.silence i info))
  let start (key : D.Key) : ℝ≥0∞ := if (D.prompt key).isSome then 1 else 0
  let limitComponent (i : ι) (info : N.InfoState i) (o : Option D.Way) : PMF (N.Choice i info) :=
    if D.Own i info then (decision (start (D.key i info)) (PMF.pure (first (D.key i info) o))
      (D.omission i (D.view i info)) (source.strategy i (D.view i info))).map (D.respond i info)
    else PMF.pure (D.silence i info)
  let shared (i : ι) (info : N.InfoState i) : Option D.Key :=
    if D.Asked i info then some (D.key i info) else none
  have shared_asked {i : ι} {info : N.InfoState i} (asked : D.Asked i info) :
      shared i info = some (D.key i info) := ite_eq_left asked
  have asked_of_shared {i : ι} {info : N.InfoState i} {key : D.Key}
      (same : shared i info = some key) : D.Asked i info ∧ D.key i info = key := by
    by_cases asked : D.Asked i info
    · exact ⟨asked, Option.some.inj ((shared_asked asked).symm.trans same)⟩
    · cases (show shared i info = none from ite_eq_right asked).symm.trans same
  have shortKey {i : ι} {info : N.InfoState i} (own : D.Own i info) :
      (D.before (D.key i info)).length ≤ longest := by
    obtain ⟨h, x, d, acts, rfl⟩ := own
    rw [laws.key_eq acts, laws.before_eq acts]
    exact short acts.1
  have start_eq {i : ι} {info : N.InfoState i} (own : D.Own i info)
      {lottery : D.Key → PMF (Option D.Way)}
      (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way)) :
      rest lottery (D.before (D.key i info)) = start (D.key i info) := by
    obtain ⟨h, x, d, acts, rfl⟩ := own
    rw [laws.key_eq acts]
    cases prompted : D.prompt (D.keyOf d) with
    | none =>
        rw [laws.rest_eq_zero prompt acts prompted]
        simp [start, prompted]
    | some way =>
        rw [laws.before_eq acts, laws.first acts prompted]
        simp [start, prompted, rest]
  have readies (lotteries : ℕ → D.Key → PMF (Option D.Way)) {i : ι} {info : N.InfoState i}
      (own : D.Own i info) : Tendsto (fun n =>
        ready (rest (used n (lotteries n)) (D.before (D.key i info)))
          (omits (D.omission i (D.view i info)) ((programs n).strategy i (D.view i info))))
      atTop (nhds (ready (start (D.key i info))
        (omits (D.omission i (D.view i info)) (source.strategy i (D.view i info))))) := by
    have brief := shortKey own
    have decides := laws.isDecisionInfo own
    obtain ⟨h, x, d, acts, rfl⟩ := own
    rw [laws.key_eq acts] at brief ⊢
    cases prompted : D.prompt (D.keyOf d) with
    | some way =>
        rw [laws.before_eq acts, laws.first acts prompted]
        have one (p : ℝ≥0∞) : ready 1 p = 1 := by simp [ready]
        simp only [start, prompted, Option.isSome_some, ↓reduceIte, one,
          show ∀ lottery : D.Key → PMF (Option D.Way), rest lottery [] = 1 from fun _ => rfl]
        exact tendsto_const_nhds
    | none =>
        simp only [start, prompted, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [laws.view_eq acts] at decides ⊢
        have least (n : ℕ) : low n ^ longest ≤
            rest (used n (lotteries n)) (D.before (D.keyOf d)) :=
          (pow_le_pow_of_le_one zero_le (lowSmall n) brief).trans
            (le_rest (fun key => usedBelow n _ key none) _)
        have nonzero (n : ℕ) : rest (used n (lotteries n)) (D.before (D.keyOf d)) ≠ 0 :=
          ((pos_iff_ne_zero.mpr (pow_ne_zero longest (lowNonzero n))).trans_le (least n)).ne'
        by_cases never : omitting source.strategy i x = 0
        · rw [show omits (D.omission i (M.infoOf i x.trace))
            (source.strategy i (M.infoOf i x.trace)) = 0 from never,
            show ready 0 0 = 1 from ite_eq_left rfl]
          refine ready_tends_one (fun n => rest_le_one _ _) nonzero ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds partVanishes'
            (fun _ => zero_le) fun n => ENNReal.div_le_of_le_mul ?_
          exact (rarely n i x decides never).trans (mul_le_mul_right (least n) _)
        · rw [show ready 0 (omits (D.omission i (M.infoOf i x.trace))
            (source.strategy i (M.infoOf i x.trace))) = 0 by
              rw [ready, ite_eq_right never, ENNReal.zero_div, ENNReal.toReal_zero]]
          refine ready_tends_zero never (fun n => rest_le_one _ _) (fun n => omits_le_one _ _) ?_
            ((omittingTends i x decides).comp increasing'.tendsto_atTop)
          rw [laws.before_eq acts]
          obtain ⟨key, member, begins⟩ := laws.began acts prompted
          obtain ⟨way, begins⟩ := Option.isSome_iff_exists.mp begins
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds partVanishes'
            (fun _ => zero_le) fun n => ?_
          have factor : rest (used n (lotteries n)) (D.waited d) ≤
              used n (lotteries n) key none := by
            obtain ⟨before, after, split⟩ := List.append_of_mem member
            rw [split, rest, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
            exact (mul_le_of_le_one_left' (rest_le_one _ before)).trans
              (mul_le_of_le_one_right' (rest_le_one _ after))
          refine factor.trans ?_
          have constant : first key = Function.const _ (some way) :=
            funext fun other => by simp [first, begins]
          simp only [used, ways, constant, PMF.map_const, mix_apply]
          simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
          exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  obtain ⟨index, lotteries, lottery, sequence, target, increasing, mixed, bayes, converges,
      consistent, _, plays, follows, free, undominated⟩ :=
    N.exists_shared_lottery_completion remembers' D.silence ends' payoff' shared
      component limitComponent
      (fun n lotteries i info some' o => by
        obtain ⟨key, same⟩ := Option.isSome_iff_exists.mp some'
        have _ : Finite (N.Choice i info) := N.finite_choice_of_played
          (N.site_mem_playedInformation ⟨info, (asked_of_shared same).1.isDecisionInfo⟩)
        refine tremble_fullSupport (positive n) (lessThanOne n) fun choice regular' => ?_
        by_cases own : D.Own i info
        swap
        · rw [ite_eq_right own, PMF.mem_support_pure_iff]
          exact eq_silence_of_not_own own regular'
        rw [ite_eq_left own]
        exact mem_respond_support (rest_le_one _ _) (rest_ne_zero (fun key =>
          ((pos_iff_ne_zero.mpr (lowNonzero n)).trans_le (usedBelow n lotteries key none)).ne') _)
          (fun a => mem_support_mix_left _ _ _ (partPositive n) (mem_support_uniformLaw a))
          ((regular n).1 i ⟨_, laws.isDecisionInfo own⟩) regular')
      (fun n i info some' o sequence' target' converges => by
        refine tremble_continuous _ _ ?_
        by_cases own : D.Own i info
        swap
        · simp only [own, ↓reduceIte]
          exact pmfConvergesPointwise_const _
        simp only [own, ↓reduceIte]
        refine (decision_converges ?_ (pmfConvergesPointwise_const _)
          (pmfConvergesPointwise_const _)).map _
        exact ready_continuous (omits_le_one _ _) (rest_le_one _ _) (rest_converges
          (fun key => ((converges key).map _).mix_right _ _ _) _))
      (fun lotteries i info some' o => by
        refine tremble_converges _ _ vanishes ?_
        by_cases own : D.Own i info
        swap
        · simp only [limitComponent, own, ↓reduceIte]
          exact pmfConvergesPointwise_const _
        simp only [limitComponent, own, ↓reduceIte]
        exact (decision_converges (readies lotteries own)
          (pmfConvergesPointwise_mix_zero part (fun n => (partPositive n).le) partSmall
            partVanishes even _)
          (tends.strategy i ⟨_, laws.isDecisionInfo own⟩)).map _)
  let drawn (n : ℕ) (key : D.Key) : PMF (Option D.Way) := used (index n) (lotteries n) key
  have trembles (n : ℕ) : D.Trembles (weight (index n)) (positive (index n)).le
      (lessThanOne (index n)).le (sequence n).strategy (programs (index n)).strategy (drawn n) := by
    intro i info asked
    rw [plays n i ⟨info, asked.isDecisionInfo⟩ _ (shared_asked asked), bind_tremble]
    refine congrArg (D.tremble _ _ _ i info) ?_
    by_cases own : D.Own i info
    swap
    · simp only [own, ↓reduceIte, PMF.bind_const, carry_of_not_own own]
    simp only [own, ↓reduceIte]
    rw [carry_of_own own, decide, ← PMF.map_bind, ← decision_bind]
    refine congrArg (fun law => (decision _ law _ _).map _) ?_
    calc _ = ((lotteries n (D.key i info)).map (first (D.key i info))).bind fun o =>
          ways (index n) (PMF.pure o) := (PMF.bind_map _ _ _).symm
      _ = _ := bind_mix_pure _ _ _ _ _
  have rare (n : ℕ) {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) :
      ENNReal.ofReal (weight (index n)) / N.informationMass (sequence n).strategy i site ≤
        ENNReal.ofReal (part (index n)) := by
    obtain ⟨h, x, d, acts, here⟩ := own
    refine ENNReal.div_le_of_le_mul ((below (index n) h).trans ?_)
    simp only [bound, acts.1, Option.elim_some]
    refine mul_le_mul_right (le_trans ?_ (laws.placeLaw_le_mass _ acts here)) _
    refine le_trans (mul_le_mul_left (pow_le_pow_left₀ zero_le (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (by linarith [half (index n)])) _) _) _)
      (laws.le_placeLaw_of_share (trembles n) (other := fun _ => even)
        (share := low (index n) ^ (longest + 1)) (pow_le_one₀ zero_le (lowSmall _))
        (fun {i h x d} acts decided => ?_) h.trace.length (x, d))
    exact share_mul_decide_le (lowPart _) (usedBelow _ _) (fun key => usedBelow _ _ key none)
      (lowSmall _) (by rw [laws.before_eq acts]; exact short acts.1) i _ decided
  let approach : Approach D remembers.decisionInformationAntichain
      remembers'.decisionInformationAntichain source target :=
    { program := fun n => programs (index n)
      play := sequence
      weight := fun n => weight (index n)
      lotteries := drawn
      nonnegative := fun n => (positive (index n)).le
      small := fun n => lessThanOne (index n)
      vanishes := vanishes.comp increasing.tendsto_atTop
      programMixed := fun n => (regular (index n)).1
      programBayes := fun n => (regular (index n)).2
      programTends := ⟨fun i site choice => (tends.1 i site choice).comp increasing.tendsto_atTop,
        fun i site h => (tends.2 i site h).comp increasing.tendsto_atTop⟩
      playMixed := mixed
      playBayes := bayes
      playTends := converges
      trembles := trembles
      waits := fun n key => ((pos_iff_ne_zero.mpr (lowNonzero (index n))).trans_le
        (usedBelow (index n) (lotteries n) key none)).ne'
      rare := fun i site own => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (partVanishes'.comp increasing.tendsto_atTop) (fun _ => zero_le)
        fun n => rare n site own }
  obtain ⟨hidden, beliefs⟩ := approach.exists_hidden_belief laws bounded
  let final (key : D.Key) : PMF (Option D.Way) := (lottery key).map (first key)
  have prompt : ∀ key way, D.prompt key = some way → final key = PMF.pure (some way) := by
    intro key way prompted
    have constant : first key = Function.const _ (some way) :=
      funext fun other => by simp [first, prompted]
    simp only [final, constant, PMF.map_const]
  have carries : D.Follows laws source target final hidden :=
    { plays := fun i info asked => by
        rw [follows i ⟨info, asked.isDecisionInfo⟩ _ (shared_asked asked)]
        by_cases own : D.Own i info
        swap
        · simp only [limitComponent, own, ↓reduceIte, PMF.bind_const, carry_of_not_own own]
        simp only [limitComponent, own, ↓reduceIte]
        rw [carry_of_own own, decide, start_eq own prompt, ← PMF.map_bind, ← decision_bind]
        rfl
      prompt := prompt
      belief := beliefs }
  refine ⟨target, final, hidden, carries,
    (target.isSequentialEquilibrium_iff_locallyOptimal N remembers' ends' payoff').mpr
      ⟨consistent, fun i site law => target.continuation_value_le_of_pureChoices N remembers' ends'
        site (payoff' i) (fun choice => sub_nonpos.mp ?_) law⟩⟩
  by_cases own : D.Own i site.1
  · refine carries.gain_nonpos stakes remembers remembers' ends ends'
      (fun i site law => sub_nonpos.mpr (optimal i site law))
      (fun key o prompted better i site own same => ?_) own choice
    have component_eq {j : ι} (site : N.InformationSite j) (own : D.Own j site.1)
        (same : D.key j site.1 = key) :
        limitComponent j site.1 o = D.component source.strategy j site.1 o := by
      simp only [limitComponent, own, first, same, prompted, Option.elim_none, start,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Delivery.component]
      split_ifs with never
      · rw [decision_of_never never, PMF.pure_bind]
        cases o with
        | none => exact PMF.pure_map _ _
        | some way => exact PMF.map_comp _ _ _
      · rw [decision_of_late never, PMF.pure_map]
        rfl
    rw [← component_eq site own same]
    refine undominated key o (fun j site' shared' => ?_) i site
      (by rw [← same]; exact shared_asked (laws.asked own))
    obtain ⟨asked, same'⟩ := asked_of_shared shared'
    by_cases own' : D.Own j site'.1
    · rw [component_eq site' own' same']
      exact better j site' own' same'
    · rw [show limitComponent j site'.1 o = target.strategy j site'.1 from
        (ite_eq_right own').trans
          ((carries.plays j site'.1 asked).trans (carry_of_not_own own')).symm,
        target.gain_strategy]
  · by_cases asked : D.Asked i site.1
    · exact carries.gain_nonpos_of_idle stakes ends' asked own choice
    · exact free i site (ite_eq_right asked) choice

end GameTheory.Protocol.InformationModel.Delivery
