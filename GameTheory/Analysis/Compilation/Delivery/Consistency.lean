module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Trembles
public import GameTheory.Math.Probability.JointFactors

@[expose] public section

/-! # Consistent beliefs in a delivered game

Take fully mixed play that follows a program and lotteries over ways up to trembles,
and let the trembles vanish faster than any turn is reached. At a turn, the limit
belief is then a product: the player's belief in the program, and a belief about the
record that all turns with the same key share
(`GameTheory.Protocol.InformationModel.Delivery.Approach.exists_hidden_belief`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability Filter
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

section Visits

variable [E.FiniteMovers]

/-- The expected number of visits to a place before the horizon. -/
def visits (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i) (horizon : ℕ)
    (place : D.Spot × D.Record) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range horizon, (D.placeLaw profile n).map D.sketch (some place)

open Classical in
/-- Visits to a running place add up the reach weights of its histories. -/
theorem tsum_reach_eq_visits (profile : (i : ι) → N.BehavioralPolicy i) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) {place : D.Spot × D.Record}
    (running : ∀ h, D.sketch (D.place h) = some place → ¬ E.terminal h.state) :
    ∑' h, (if some place = D.sketch (D.place h) then N.historyReachWeight profile h else 0) =
      D.visits profile horizon place := by
  simp only [visits, placeLaw, PMF.map_comp]
  simp only [PMF.map_apply, Function.comp_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun h => ?_
  split_ifs with here
  · have going := running h here.symm
    rw [Finset.sum_eq_single h.trace.length]
    · rfl
    · exact fun n _ different =>
        N.runBehavioral_prob_eq_zero_of_length_ne profile n h going (Ne.symm different)
    · intro beyond
      exact (going (bounded _ h.trace (by simpa using beyond))).elim
  · simp

omit [E.FiniteMovers] in
theorem exists_place_of_sketch {h : E.History} {s : D.Spot} {d : D.Record}
    (here : D.sketch (D.place h) = some (s, d)) :
    ∃ x, D.place h = some (x, d) ∧ D.spot x = s := by
  obtain ⟨⟨x, r⟩, placed, same⟩ := Option.map_eq_some_iff.mp here
  cases same
  exact ⟨x, placed, rfl⟩

end Visits

variable [T.FiniteMovers] [E.FiniteMovers]

omit [T.FiniteMovers] [E.FiniteMovers] in
/-- A bound for every place is a bound for what matters of it. -/
theorem map_sketch_mono {law law' : PMF (Option (T.History × D.Record))} {factor : ℝ≥0∞}
    (below : ∀ place, factor * law (some place) ≤ law' (some place)) (place : D.Spot × D.Record) :
    factor * law.map D.sketch (some place) ≤ law'.map D.sketch (some place) := by
  rw [map_sketch_apply, map_sketch_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  by_cases here : x ∈ {x | D.spot x = place.1}
  · rw [Set.indicator_of_mem here, Set.indicator_of_mem here]
    exact below _
  · rw [Set.indicator_of_notMem here, Set.indicator_of_notMem here, mul_zero]

/-- Visits factor, up to the trembles. -/
theorem Laws.exists_visits_weight (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight < 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (trembles : D.Trembles weight nonnegative small.le profile program lottery)
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
    (waits : ∀ key, lottery key none ≠ 0) (horizon : ℕ) :
    ∃ total : D.Record → ℝ≥0∞, ∀ x d, D.Fits x d →
      D.visits profile horizon (D.spot x, d) ≤
        D.reach program (D.spot x) * (total d * D.held program lottery x d) ∧
        ENNReal.ofReal (1 - weight) ^ horizon *
            (D.reach program (D.spot x) * (total d * D.held program lottery x d)) ≤
          D.visits profile horizon (D.spot x, d) := by
  choose part factors using laws.exists_weight mixed waits
  refine ⟨fun d => ∑ n ∈ Finset.range horizon, part n d, fun x d fits => ⟨?_, ?_⟩⟩
  · rw [visits, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← factors n x d fits]
    simpa only [one_mul] using map_sketch_mono (D := D) (factor := 1)
      (fun place => (one_mul _).trans_le (laws.placeLaw_le trembles n place)) (D.spot x, d)
  · rw [visits, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n member => ?_
    rw [← factors n x d fits]
    refine le_trans (mul_le_mul_left ?_ _) (map_sketch_mono (laws.le_placeLaw trembles n) _)
    exact pow_le_pow_of_le_one zero_le (ENNReal.ofReal_le_one.mpr (by linarith))
      (Finset.mem_range.mp member).le

/-- What the player believes about the place. -/
def placeBelief (D : Delivery M N) (assessment : N.BehavioralAssessment) {i : ι}
    (site : N.InformationSite i) : PMF (Option (D.Spot × D.Record)) :=
  (assessment.belief i site).map fun h => D.sketch (D.place h.1)

/-- By Bayes' rule, the belief in a place is its share of the visits. -/
theorem Laws.placeBelief_mul_mass (laws : D.Laws) {assessment : N.BehavioralAssessment}
    {antichain : N.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent N assessment antichain) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) {i : ι} {site : N.InformationSite i}
    (reached : 0 < N.informationMass assessment.strategy i site)
    {h : E.History} {x x' : T.History} {d d' : D.Record} (acts : D.Acting i h x d)
    (here : N.infoOf i h.trace = site.1) (alike : M.infoOf i x'.trace = M.infoOf i x.trace)
    (turn : D.turn d' = some i) (key : D.keyOf d' = D.keyOf d) :
    D.placeBelief assessment site (some (D.spot x', d')) *
        N.informationMass assessment.strategy i site =
      D.visits assessment.strategy horizon (D.spot x', d') := by
  classical
  have finite : N.informationMass assessment.strategy i site ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (N.informationMass_le_one _ i site (antichain i site))
  have running (h' : E.History) (placed : D.sketch (D.place h') = some (D.spot x', d')) :
      ¬ E.terminal h'.state := by
    obtain ⟨y, placed, _⟩ := exists_place_of_sketch placed
    exact (laws.acting ⟨placed, turn⟩).1
  have inside : Function.support (fun h' => if some (D.spot x', d') = D.sketch (D.place h') then
      N.historyReachWeight assessment.strategy h' else 0) ⊆
      Set.range (Subtype.val : N.InformationHistory i site.1 → E.History) := by
    intro h' nonzero
    have placed : D.sketch (D.place h') = some (D.spot x', d') := by
      by_contra different
      exact nonzero (ite_eq_right (Ne.symm different))
    obtain ⟨y, placed, same⟩ := exists_place_of_sketch placed
    have acts' : D.Acting i h' y d' := ⟨placed, turn⟩
    exact ⟨⟨h', (laws.tells acts acts'
      ((D.info same (laws.acting acts').2.2.2).trans alike) key).trans here⟩, rfl⟩
  rw [← tsum_reach_eq_visits assessment.strategy bounded running, placeBelief, PMF.map_apply,
    ← ENNReal.tsum_mul_right, ← Subtype.val_injective.tsum_eq inside]
  refine tsum_congr fun h' => ?_
  split_ifs with same
  · rw [bayes i site reached h', ENNReal.div_mul_cancel reached.ne' finite]
  · rw [zero_mul]

/-- A place the player believes in at a turn is a turn. -/
theorem Laws.acting_of_placeBelief (laws : D.Laws) {assessment : N.BehavioralAssessment} {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1) {s : D.Spot} {d : D.Record}
    (believed : D.placeBelief assessment site (some (s, d)) ≠ 0) :
    ∃ h x, D.Acting i h x d ∧ D.spot x = s ∧ N.infoOf i h.trace = site.1 := by
  obtain ⟨h₀, x₀, d₀, acts, info⟩ := own
  obtain ⟨h, _, placed⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr believed)
  obtain ⟨x, placed, same⟩ := exists_place_of_sketch placed
  exact ⟨h.1, x, ⟨placed, laws.aware acts placed (h.2.trans info.symm)⟩, same, h.2⟩

/-- At a turn the player also has a decision in the program. -/
theorem Laws.isDecisionInfo (laws : D.Laws) {i : ι} {info : N.InfoState i} (own : D.Own i info) :
    M.IsDecisionInfo i (D.view i info) := by
  obtain ⟨h, x, d, acts, rfl⟩ := own
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  obtain ⟨site, same⟩ := M.exists_informationSite_of_active i x going active
  rw [laws.view_eq acts, ← same]
  exact site.2

/-- What the player believes about the program, as far as it matters. -/
def programBelief (D : Delivery M N) (assessment : M.BehavioralAssessment) {i : ι}
    (site : M.InformationSite i) : PMF D.Spot :=
  (assessment.belief i site).map fun x => D.spot x.1

omit [E.FiniteMovers] in
theorem programBelief_mul_mass {assessment : M.BehavioralAssessment}
    {antichain : M.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent M assessment antichain) {i : ι}
    {site : M.InformationSite i} (reached : 0 < M.informationMass assessment.strategy i site)
    {x : T.History} (here : M.infoOf i x.trace = site.1) :
    D.programBelief assessment site (D.spot x) * M.informationMass assessment.strategy i site =
      D.reach assessment.strategy (D.spot x) := by
  classical
  have finite : M.informationMass assessment.strategy i site ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (M.informationMass_le_one _ i site (antichain i site))
  have inside : Function.support ({y | D.spot y = D.spot x}.indicator
      (M.historyReachWeight assessment.strategy)) ⊆
      Set.range (Subtype.val : M.InformationHistory i site.1 → T.History) := by
    intro y nonzero
    have same : D.spot y = D.spot x := Set.mem_of_indicator_ne_zero nonzero
    exact ⟨⟨y, (D.info same.symm (InformationSite.active M site ⟨x, here⟩)).symm.trans here⟩, rfl⟩
  rw [programBelief, PMF.map_apply, ← ENNReal.tsum_mul_right, reach,
    ← Subtype.val_injective.tsum_eq inside]
  refine tsum_congr fun y => ?_
  split_ifs with same
  · rw [bayes i site reached y, ENNReal.div_mul_cancel reached.ne' finite]
    exact (Set.indicator_of_mem (show y.1 ∈ {y | D.spot y = D.spot x} from same.symm) _).symm
  · rw [zero_mul]
    exact (Set.indicator_of_notMem (Ne.symm same) _).symm

omit [T.FiniteMovers] [E.FiniteMovers] in
theorem exists_of_programBelief {assessment : M.BehavioralAssessment} {i : ι}
    {site : M.InformationSite i} {s : D.Spot}
    (believed : D.programBelief assessment site s ≠ 0) :
    ∃ x : T.History, M.infoOf i x.trace = site.1 ∧ D.spot x = s := by
  obtain ⟨h, _, same⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr believed)
  exact ⟨h.1, h.2, same⟩

/-- Trembling play of a program that approaches an assessment of the delivered game. -/
structure Approach (D : Delivery M N) (remembers : M.DecisionInformationAntichain)
    (remembers' : N.DecisionInformationAntichain) (source : M.BehavioralAssessment)
    (limit : N.BehavioralAssessment) where
  /-- Fully mixed Bayesian assessments approaching the source. -/
  program : ℕ → M.BehavioralAssessment
  /-- Bayesian assessments of the corresponding perturbed delivery policies. -/
  play : ℕ → N.BehavioralAssessment
  /-- Probability assigned to the auxiliary perturbation at each stage. -/
  weight : ℕ → ℝ
  /-- Timing distributions used by the perturbed delivery policies. -/
  lotteries : ℕ → D.Key → PMF (Option D.Way)
  nonnegative : ∀ n, 0 ≤ weight n
  small : ∀ n, weight n < 1
  vanishes : Tendsto weight atTop (nhds 0)
  programMixed : ∀ n, (program n).IsFullyMixed
  programBayes : ∀ n, BehavioralAssessment.IsBayesConsistent M (program n) remembers
  programTends : BehavioralAssessmentConvergesPointwise program source
  playMixed : ∀ n, (play n).IsFullyMixed
  playBayes : ∀ n, BehavioralAssessment.IsBayesConsistent N (play n) remembers'
  playTends : BehavioralAssessmentConvergesPointwise play limit
  trembles : ∀ n, D.Trembles (weight n) (nonnegative n) (small n).le (play n).strategy
    (program n).strategy (lotteries n)
  waits : ∀ n key, lotteries n key none ≠ 0
  rare : ∀ i (site : N.InformationSite i), D.Own i site.1 → Tendsto (fun n =>
    ENNReal.ofReal (weight n) / N.informationMass (play n).strategy i site) atTop (nhds 0)

namespace Approach

variable {remembers : M.DecisionInformationAntichain}
  {remembers' : N.DecisionInformationAntichain} {source : M.BehavioralAssessment}
  {limit : N.BehavioralAssessment} (A : Approach D remembers remembers' source limit)
include A

theorem programMass_pos (n : ℕ) {i : ι} (site : M.InformationSite i) :
    0 < M.informationMass (A.program n).strategy i site :=
  M.informationMass_pos_of_fullSupport _ (A.programMixed n) i site

theorem playMass_pos (n : ℕ) {i : ι} (site : N.InformationSite i) :
    0 < N.informationMass (A.play n).strategy i site :=
  N.informationMass_pos_of_fullSupport _ (A.playMixed n) i site

theorem factor_tends (horizon : ℕ) :
    Tendsto (fun n => ENNReal.ofReal (1 - A.weight n) ^ horizon) atTop (nhds 1) := by
  have base : Tendsto (fun n => ENNReal.ofReal (1 - A.weight n)) atTop (nhds 1) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1 : ℝ)).sub A.vanishes)
  simpa using ENNReal.Tendsto.pow (n := horizon) base

/-- At every step of the approach, the beliefs in two places with one record are nearly
proportional to the beliefs in the program. -/
theorem proportional (laws : D.Laws) {horizon : ℕ} (bounded : E.BoundedHorizon horizon) (n : ℕ)
    {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) (s t : D.Spot) (d : D.Record) :
    ENNReal.ofReal (1 - A.weight n) ^ horizon * (D.placeBelief (A.play n) site (some (s, d)) *
        D.programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ t) ≤
      D.placeBelief (A.play n) site (some (t, d)) *
        D.programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ s := by
  by_cases first : D.placeBelief (A.play n) site (some (s, d)) = 0
  · simp [first]
  by_cases second : D.programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ t = 0
  · simp [second]
  obtain ⟨h, x, acts, rfl, here⟩ := laws.acting_of_placeBelief own first
  obtain ⟨y, info', rfl⟩ := exists_of_programBelief second
  have info : M.infoOf i x.trace = D.view i site.1 := by rw [← laws.view_eq acts, here]
  have alike : M.infoOf i y.trace = M.infoOf i x.trace := info'.trans info.symm
  obtain ⟨total, bounds⟩ := laws.exists_visits_weight (small := A.small n)
    (A.trembles n) (A.programMixed n) (A.waits n) horizon
  have upper := (bounds x d (laws.knows acts acts rfl rfl)).1
  have lower := (bounds y d (laws.knows acts acts rfl alike)).2
  rw [laws.held_of_info acts rfl] at upper
  rw [laws.held_of_info acts alike] at lower
  have mass := A.playMass_pos n site
  have mass' := A.programMass_pos n ⟨_, laws.isDecisionInfo own⟩
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site (remembers' i site))
  have finite' := ne_top_of_le_ne_top ENNReal.one_ne_top
    (M.informationMass_le_one (A.program n).strategy i ⟨_, laws.isDecisionInfo own⟩
      (remembers i _))
  have here₁ := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts.2 rfl
  have here₂ := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here alike acts.2 rfl
  have there₁ := programBelief_mul_mass (D := D) (A.programBayes n) mass' info
  have there₂ := programBelief_mul_mass (D := D) (A.programBayes n) mass' info'
  refine (ENNReal.mul_le_mul_iff_left (mul_ne_zero mass.ne' mass'.ne')
    (ENNReal.mul_ne_top finite finite')).mp ?_
  set near := ENNReal.ofReal (1 - A.weight n) ^ horizon
  set reach := D.reach (A.program n).strategy
  set hold := unsent (rest (A.lotteries n) (D.before (D.keyOf d))) _
  calc _ = near * ((D.placeBelief (A.play n) site (some (D.spot x, d)) *
              N.informationMass (A.play n).strategy i site) *
            (D.programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ (D.spot y) *
              M.informationMass (A.program n).strategy i ⟨_, laws.isDecisionInfo own⟩)) := by ring
    _ ≤ near * (reach (D.spot x) * (total d * hold) * reach (D.spot y)) := by
        rw [here₁, there₂]
        exact mul_le_mul_right (mul_le_mul_left upper _) _
    _ = near * (reach (D.spot y) * (total d * hold)) * reach (D.spot x) := by ring
    _ ≤ D.visits (A.play n).strategy horizon (D.spot y, d) * reach (D.spot x) :=
        mul_le_mul_left lower _
    _ = _ := by
        rw [← here₂, ← there₁]
        ring

/-- At every step of the approach, two turns with one key nearly agree on how likely the
records are. -/
theorem exchange (laws : D.Laws) {horizon : ℕ} (bounded : E.BoundedHorizon horizon) (n : ℕ)
    {i : ι} {site site' : N.InformationSite i} (own : D.Own i site.1) (own' : D.Own i site'.1)
    (same : D.key i site.1 = D.key i site'.1) (s s' : D.Spot) (d d' : D.Record) :
    ENNReal.ofReal (1 - A.weight n) ^ horizon * ENNReal.ofReal (1 - A.weight n) ^ horizon *
        (D.placeBelief (A.play n) site (some (s, d)) *
          D.placeBelief (A.play n) site' (some (s', d'))) ≤
      D.placeBelief (A.play n) site' (some (s', d)) *
        D.placeBelief (A.play n) site (some (s, d')) := by
  by_cases first : D.placeBelief (A.play n) site (some (s, d)) = 0
  · simp [first]
  by_cases second : D.placeBelief (A.play n) site' (some (s', d')) = 0
  · simp [second]
  obtain ⟨h, x, acts, rfl, here⟩ := laws.acting_of_placeBelief own first
  obtain ⟨h', x', acts', rfl, here'⟩ := laws.acting_of_placeBelief own' second
  have key : D.keyOf d = D.keyOf d' := by
    rw [← laws.key_eq acts, ← laws.key_eq acts', here, here', same]
  obtain ⟨total, bounds⟩ := laws.exists_visits_weight (small := A.small n)
    (A.trembles n) (A.programMixed n) (A.waits n) horizon
  have mass := A.playMass_pos n site
  have mass' := A.playMass_pos n site'
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site (remembers' i site))
  have finite' := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site' (remembers' i site'))
  have xd := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts.2 rfl
  have xd' := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts'.2 key.symm
  have x'd := laws.placeBelief_mul_mass (A.playBayes n) bounded mass' acts' here' rfl acts.2 key
  have x'd' := laws.placeBelief_mul_mass (A.playBayes n) bounded mass' acts' here' rfl acts'.2 rfl
  let hold (y : T.History) : ℝ≥0∞ := unsent (rest (A.lotteries n) (D.before (D.keyOf d)))
    (omits (D.omission i (M.infoOf i y.trace)) ((A.program n).strategy i (M.infoOf i y.trace)))
  have fits := laws.knows acts acts rfl rfl
  have fits' := laws.knows acts' acts' rfl rfl
  have crossed := laws.knows acts acts' key.symm rfl
  have crossed' := laws.knows acts' acts key rfl
  have keeps : D.held (A.program n).strategy (A.lotteries n) x d = hold x :=
    laws.held_of_info acts rfl
  have keeps' : D.held (A.program n).strategy (A.lotteries n) x' d' = hold x' := by
    rw [laws.held_of_info acts' rfl, ← key]
  have holds : D.held (A.program n).strategy (A.lotteries n) x d' = hold x := by
    by_cases fresh : D.waited d' = []
    · rw [held_of_nil fresh]
      simp only [hold, key, laws.before_eq acts', fresh]
      exact unsent_one.symm
    · obtain ⟨j, late, _, active⟩ := laws.waiting acts'.1 fresh
      obtain rfl := laws.alone active (laws.acting acts').2.2.2
      simp only [hold, held, omitted_of_late late, key, laws.before_eq acts']
  have holds' : D.held (A.program n).strategy (A.lotteries n) x' d = hold x' := by
    by_cases fresh : D.waited d = []
    · rw [held_of_nil fresh]
      simp only [hold, laws.before_eq acts, fresh]
      exact unsent_one.symm
    · obtain ⟨j, late, _, active⟩ := laws.waiting acts.1 fresh
      obtain rfl := laws.alone active (laws.acting acts).2.2.2
      simp only [hold, held, omitted_of_late late, laws.before_eq acts]
  refine (ENNReal.mul_le_mul_iff_left (mul_ne_zero mass.ne' mass'.ne')
    (ENNReal.mul_ne_top finite finite')).mp ?_
  set near := ENNReal.ofReal (1 - A.weight n) ^ horizon
  set reach := D.reach (A.program n).strategy
  calc _ = near * near * (D.visits (A.play n).strategy horizon (D.spot x, d) *
          D.visits (A.play n).strategy horizon (D.spot x', d')) := by
        rw [← xd, ← x'd']
        ring
    _ ≤ near * near * (reach (D.spot x) * (total d * hold x) *
          (reach (D.spot x') * (total d' * hold x'))) := by
        gcongr
        · simpa only [keeps] using (bounds x d fits).1
        · simpa only [keeps'] using (bounds x' d' fits').1
    _ = near * (reach (D.spot x') * (total d * hold x')) *
          (near * (reach (D.spot x) * (total d' * hold x))) := by ring
    _ ≤ D.visits (A.play n).strategy horizon (D.spot x', d) *
          D.visits (A.play n).strategy horizon (D.spot x, d') := by
        gcongr
        · simpa only [holds'] using (bounds x' d crossed').2
        · simpa only [holds] using (bounds x d' crossed).2
    _ = _ := by
        rw [← x'd, ← xd']
        ring

theorem placeBelief_tends {i : ι} (site : N.InformationSite i) :
    PMFConvergesPointwise (fun n => D.placeBelief (A.play n) site) (D.placeBelief limit site) :=
  (A.playTends.belief i site).map _

theorem programBelief_tends {i : ι} (site : M.InformationSite i) :
    PMFConvergesPointwise (fun n => D.programBelief (A.program n) site)
      (D.programBelief source site) :=
  (A.programTends.belief i site).map _

/-- In the limit a player at a turn is sure that play is regular. -/
theorem placeBelief_none [Finite E.History] (laws : D.Laws) {i : ι} {site : N.InformationSite i}
    (own : D.Own i site.1) : D.placeBelief limit site none = 0 := by
  classical
  let _ : Fintype (N.InformationHistory i site.1) := Fintype.ofFinite _
  have bound (n : ℕ) : D.placeBelief (A.play n) site none ≤
      Fintype.card (N.InformationHistory i site.1) * (ENNReal.ofReal (A.weight n) /
        N.informationMass (A.play n).strategy i site) := by
    rw [placeBelief, PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun h _ => ?_
    split_ifs with irregular
    · rw [A.playBayes n i site (A.playMass_pos n site) h]
      exact ENNReal.div_le_div_right
        (laws.reach_le_of_irregular (A.trembles n) (Option.map_eq_none_iff.mp irregular.symm)
          (by rw [h.2]; exact own)) _
    · exact zero_le
  have vanishing := ENNReal.Tendsto.const_mul
    (a := (Fintype.card (N.InformationHistory i site.1) : ℝ≥0∞)) (A.rare i site own)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at vanishing
  exact tendsto_nhds_unique (A.placeBelief_tends site none)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanishing
      (fun _ => zero_le) bound)

/-- **What a player believes at a turn.** The belief is a product of what the player
believes in the program, and of a belief about the record that depends on the key only. -/
theorem exists_hidden_belief [Finite E.History] (laws : D.Laws) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) :
    ∃ hidden : D.Key → PMF D.Record, ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
      D.placeBelief limit site =
        (D.programBelief source ⟨_, laws.isDecisionInfo own⟩).bind fun x =>
          (hidden (D.key i site.1)).map fun d => some (x, d) := by
  classical
  obtain ⟨start, _⟩ := laws.start
  have _ : Nonempty D.Record := ⟨start⟩
  let part {i : ι} (site : N.InformationSite i) : PMF D.Record :=
    (D.placeBelief limit site).map fun place =>
      (place.map Prod.snd).getD (Classical.arbitrary D.Record)
  have product {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) :
      D.placeBelief limit site = (D.programBelief source ⟨_, laws.isDecisionInfo own⟩).bind
        fun x => (part site).map fun d => some (x, d) := by
    refine eq_bind_of_proportional (A.placeBelief_none laws own) fun x y d => ?_
    have half (x y : D.Spot) : D.placeBelief limit site (some (x, d)) *
        D.programBelief source ⟨_, laws.isDecisionInfo own⟩ y ≤
          D.placeBelief limit site (some (y, d)) *
            D.programBelief source ⟨_, laws.isDecisionInfo own⟩ x := by
      have pair (x y : D.Spot) := ENNReal.Tendsto.mul
        (A.placeBelief_tends site (some (x, d))) (Or.inr (PMF.apply_ne_top _ _))
        (A.programBelief_tends ⟨_, laws.isDecisionInfo own⟩ y) (Or.inr (PMF.apply_ne_top _ _))
      have scaled := ENNReal.Tendsto.mul (A.factor_tends horizon) (Or.inl one_ne_zero)
        (pair x y) (Or.inr ENNReal.one_ne_top)
      rw [one_mul] at scaled
      exact le_of_tendsto_of_tendsto' scaled (pair y x)
        fun n => A.proportional laws bounded n own x y d
    exact (half x y).antisymm (half y x)
  have agree {i : ι} (site site' : N.InformationSite i) (own : D.Own i site.1)
      (own' : D.Own i site'.1) (same : D.key i site.1 = D.key i site'.1) :
      part site = part site' := by
    have half {site site' : N.InformationSite i} (own : D.Own i site.1) (own' : D.Own i site'.1)
        (same : D.key i site.1 = D.key i site'.1) (x x' : D.Spot) (d d' : D.Record) :
        D.placeBelief limit site (some (x, d)) * D.placeBelief limit site' (some (x', d')) ≤
          D.placeBelief limit site' (some (x', d)) * D.placeBelief limit site (some (x, d')) := by
      have pair (site site' : N.InformationSite i) (x x' : D.Spot) (d d' : D.Record) :=
        ENNReal.Tendsto.mul
          (A.placeBelief_tends site (some (x, d))) (Or.inr (PMF.apply_ne_top _ _))
          (A.placeBelief_tends site' (some (x', d'))) (Or.inr (PMF.apply_ne_top _ _))
      have squared := ENNReal.Tendsto.mul (A.factor_tends horizon) (Or.inl one_ne_zero)
        (A.factor_tends horizon) (Or.inl one_ne_zero)
      have scaled := ENNReal.Tendsto.mul squared (Or.inl (by simp))
        (pair site site' x x' d d') (Or.inr (by simp))
      rw [one_mul, one_mul] at scaled
      exact le_of_tendsto_of_tendsto' scaled (pair site' site x' x d d')
        fun n => A.exchange laws bounded n own own' same x x' d d'
    have entry {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) (x : D.Spot)
        (d : D.Record) : D.placeBelief limit site (some (x, d)) =
          D.programBelief source ⟨_, laws.isDecisionInfo own⟩ x * part site d := by
      conv_lhs => rw [product site own]
      rw [PMF.bind_apply, tsum_eq_single x fun other different => by
        rw [PMF.map_apply]
        simp [Ne.symm different]]
      rw [PMF.map_apply, tsum_eq_single d fun other different => by simp [Ne.symm different],
        ite_eq_left rfl]
    refine second_eq_of_exchange (law := D.programBelief source ⟨_, laws.isDecisionInfo own⟩)
      (law' := D.programBelief source ⟨_, laws.isDecisionInfo own'⟩) fun x x' d d' => ?_
    rw [← entry site own, ← entry site' own', ← entry site own, ← entry site' own']
    refine (half own own' same x x' d d').antisymm ?_
    calc _ = D.placeBelief limit site (some (x, d')) * D.placeBelief limit site' (some (x', d)) :=
          mul_comm _ _
      _ ≤ _ := half own own' same x x' d' d
      _ = _ := mul_comm _ _
  have shared (key : D.Key) : ∃ law : PMF D.Record, ∀ i (site : N.InformationSite i),
      D.Own i site.1 → D.key i site.1 = key → part site = law := by
    by_cases found : ∃ (i : ι) (site : N.InformationSite i), D.Own i site.1 ∧ D.key i site.1 = key
    · obtain ⟨i, site, ⟨h, x, d, acts, here⟩, named⟩ := found
      refine ⟨part site, fun j site' own' same => ?_⟩
      obtain ⟨h', x', d', acts', here'⟩ := own'
      obtain rfl : j = i := laws.owner acts acts' (by
        rw [← laws.key_eq acts, ← laws.key_eq acts', here, here', same, named])
      exact agree site' site ⟨h', x', d', acts', here'⟩ ⟨h, x, d, acts, here⟩
        (same.trans named.symm)
    · exact ⟨PMF.pure start, fun i site own same => (found ⟨i, site, own, same⟩).elim⟩
  choose hidden agrees using shared
  refine ⟨hidden, fun i site own => ?_⟩
  rw [← agrees _ i site own rfl]
  exact product site own

end Approach

end GameTheory.Protocol.InformationModel.Delivery
