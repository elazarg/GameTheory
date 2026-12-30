module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.LocalChoiceFixedPoint
public import GameTheory.Analysis.Protocol.AssessmentCompactness
public import GameTheory.Analysis.Protocol.BehavioralContinuity
public import GameTheory.Analysis.Protocol.ExtensiveFormPerfection
public import GameTheory.Analysis.Protocol.RestrictionIncentives
public import GameTheory.Analysis.Protocol.SequentialLimits
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Sites that share a lottery

At some decision sites of a game the player only picks one of finitely many ways to
act, and each way is a law over the site's choices. Sites with a common key use
one lottery over the ways, so the lottery reveals nothing but the key. The law of a way
may depend on the lotteries, also on those of other keys, as long as it does so
continuously (`GameTheory.Protocol.InformationModel.LotteryContinuous`). At every other
site the player is free.

Such a game has a consistent assessment in which every free site is optimal and no
other way is better for a key: a way that is at least as good as the shared lottery at
every site of the key is not better at any of them
(`GameTheory.Protocol.InformationModel.exists_shared_lottery_completion`). The
assessment is a limit of fully mixed ones that share lotteries in the same way.
-/

noncomputable section

namespace GameTheory.Protocol

namespace InformationModel

open ExecutionProtocol Math.Probability Filter

variable {ι : Type*} [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  {N : InformationModel E} [∀ i, DecidableEq (N.InfoState i)]

/-- What the player gains at a site by using another law there once. -/
def BehavioralAssessment.gain (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) (law : PMF (N.Choice i site.1)) : ℝ :=
  (assessment.continuationContext ends site (payoff i)).value
      ((assessment.strategy i).withLaw site.1 law) -
    (assessment.continuationContext ends site (payoff i)).value (assessment.strategy i)

/-- Gains are continuous in the assessment and in the law. -/
theorem BehavioralAssessmentConvergesPointwise.gain [Finite E.History]
    {sequence : ℕ → N.BehavioralAssessment} {limit : N.BehavioralAssessment}
    (converges : BehavioralAssessmentConvergesPointwise sequence limit)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) {laws : ℕ → PMF (N.Choice i site.1)}
    {law : PMF (N.Choice i site.1)} (lawsConverge : PMFConvergesPointwise laws law) :
    Tendsto (fun n => (sequence n).gain ends payoff site (laws n)) atTop
      (nhds (limit.gain ends payoff site law)) := by
  let _ : Fintype E.History := Fintype.ofFinite _
  let total : ℝ := ∑ history : E.History, |payoff i history|
  have bounded (history : E.History) : |payoff i history| ≤ total :=
    Finset.single_le_sum (fun other _ => abs_nonneg (payoff i other)) (Finset.mem_univ history)
  have value (replacement : ℕ → N.BehavioralPolicy i) (target : N.BehavioralPolicy i)
      (replaced : ∀ decision : N.InformationSite i,
        PMFConvergesPointwise (fun n => replacement n decision.1) (target decision.1)) :=
    N.continuationContext_value_tendsto_of_bounded_terminal ends
      (fun j decision => converges.strategy j decision) i site (converges.belief i site)
      replaced (payoff i) total ((abs_nonneg _).trans (bounded E.initHistory))
      (fun final _ => bounded final)
  refine (value _ _ fun decision => ?_).sub (value _ _ (converges.strategy i))
  by_cases same : decision = site
  · subst decision
    simpa only [BehavioralPolicy.withLaw_self] using lawsConverge
  · have different : decision.1 ≠ site.1 := fun equal => same (Subtype.ext equal)
    simpa only [BehavioralPolicy.withLaw_of_ne _ _ _ different] using
      converges.strategy i decision

/-- Drawing a law first is a lottery over its gains. -/
theorem BehavioralAssessment.gain_bind [Finite E.History] (remembers : N.DecisionRecall)
    (assessment : N.BehavioralAssessment) (ends : E.WellFoundedHistories)
    (payoff : ι → E.History → ℝ) {i : ι} (site : N.InformationSite i) {α : Type*} [Finite α]
    (lottery : PMF α) (law : α → PMF (N.Choice i site.1)) :
    assessment.gain ends payoff site (lottery.bind law) =
      expect lottery fun option => assessment.gain ends payoff site (law option) := by
  have _ : Finite (N.Choice i site.1) :=
    let _ := Fintype.ofFinite E.History
    N.finite_choice_of_played (N.site_mem_playedInformation site)
  have linear (law : PMF (N.Choice i site.1)) :=
    assessment.continuationContext_withLaw_eq_expect remembers.actsOnceWhereItMatters ends site
      (assessment.strategy i) law (payoff i)
  have finite (value : α → ℝ) : PayoffIntegrable lottery value := payoffIntegrable_of_finite _ _
  simp only [gain]
  rw [expect_sub (finite _) (finite _), expect_constant]
  refine congrArg (· - _) ?_
  rw [linear, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  simp only [linear]

/-- A player gains nothing by what it does anyway. -/
theorem BehavioralAssessment.gain_strategy (assessment : N.BehavioralAssessment)
    (ends : E.WellFoundedHistories) (payoff : ι → E.History → ℝ) {i : ι}
    (site : N.InformationSite i) :
    assessment.gain ends payoff site (assessment.strategy i site.1) = 0 := by
  rw [gain, BehavioralPolicy.withLaw_eq_self, sub_self]

/-- Nearby lotteries give nearby laws. -/
def LotteryContinuous {Key Way α : Type*} (law : (Key → PMF Way) → PMF α) : Prop :=
  ∀ (sequence : ℕ → Key → PMF Way) (target : Key → PMF Way),
    (∀ key, PMFConvergesPointwise (fun n => sequence n key) (target key)) →
      PMFConvergesPointwise (fun n => law (sequence n)) (law target)

section Completion

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  (N : InformationModel E) [Finite E.History] [∀ i, DecidableEq (N.InfoState i)]

/-- **Completion with shared lotteries.** `shared` gives the key of a site, or `none`
if the player is free there. `component n` are fully supported laws of the ways, which may
depend on the lotteries and converge pointwise. -/
theorem exists_shared_lottery_completion (remembers : N.DecisionRecall)
    (fallback : (i : ι) → N.Policy i) (ends : E.WellFoundedHistories)
    (payoff : ι → E.History → ℝ) {Key Way : Type*} [Finite Way] [Nonempty Way]
    (shared : ∀ i, N.InfoState i → Option Key)
    (component : ℕ → (Key → PMF Way) → ∀ i info, Way → PMF (N.Choice i info))
    (limitComponent : ∀ i info, Way → PMF (N.Choice i info))
    (full : ∀ n lotteries i info, (shared i info).isSome → ∀ way,
      FullSupport (component n lotteries i info way))
    (continuous : ∀ n i info, (shared i info).isSome → ∀ way,
      LotteryContinuous fun lotteries => component n lotteries i info way)
    (tends : ∀ (lotteries : ℕ → Key → PMF Way) i info, (shared i info).isSome → ∀ way,
      PMFConvergesPointwise (fun n => component n (lotteries n) i info way)
        (limitComponent i info way)) :
    ∃ (index : ℕ → ℕ) (lotteries : ℕ → Key → PMF Way) (lottery : Key → PMF Way)
      (sequence : ℕ → N.BehavioralAssessment) (limit : N.BehavioralAssessment),
      StrictMono index ∧ (∀ n, (sequence n).IsFullyMixed) ∧
      (∀ n, BehavioralAssessment.IsBayesConsistent N (sequence n)
        remembers.decisionInformationAntichain) ∧
      BehavioralAssessmentConvergesPointwise sequence limit ∧
      limit.IsSequentiallyConsistent remembers.decisionInformationAntichain ∧
      (∀ key, PMFConvergesPointwise (fun n => lotteries n key) (lottery key)) ∧
      (∀ n i (site : N.InformationSite i) key, shared i site.1 = some key →
        (sequence n).strategy i site.1 =
          (lotteries n key).bind (component (index n) (lotteries n) i site.1)) ∧
      (∀ i (site : N.InformationSite i) key, shared i site.1 = some key →
        limit.strategy i site.1 = (lottery key).bind (limitComponent i site.1)) ∧
      (∀ i (site : N.InformationSite i), shared i site.1 = none → ∀ choice,
        limit.gain ends payoff site (PMF.pure choice) ≤ 0) ∧
      ∀ key way,
        (∀ i (site : N.InformationSite i), shared i site.1 = some key →
          0 ≤ limit.gain ends payoff site (limitComponent i site.1 way)) →
        ∀ i (site : N.InformationSite i), shared i site.1 = some key →
          limit.gain ends payoff site (limitComponent i site.1 way) ≤ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite _
  let _ : Fintype E.History := Fintype.ofFinite _
  let antichain := remembers.decisionInformationAntichain
  let Agent := N.InformationAgent N.playedInformation
  let _ (agent : Agent) : Finite (N.Choice agent.1 agent.2.1) :=
    N.finite_choice_of_played agent.2.2
  let _ (agent : Agent) : Fintype (N.Choice agent.1 agent.2.1) := Fintype.ofFinite _
  have inhabited (agent : Agent) : Nonempty (N.Choice agent.1 agent.2.1) :=
    N.nonempty_choice_of_played agent.2.2
  have finiteChoice (i : ι) (site : N.InformationSite i) : Finite (N.Choice i site.1) :=
    N.finite_choice_of_played (N.site_mem_playedInformation site)
  let Part := (Σ agent : Agent, N.Choice agent.1 agent.2.1) ⊕ Way
  let _ : Fintype Part := Fintype.ofFinite _
  let _ : Nonempty Part := ⟨.inr (Classical.arbitrary _)⟩
  let group (agent : Agent) : Agent ⊕ Key := (shared agent.1 agent.2.1).elim (.inl agent) .inr
  let Block := Set.range group
  let _ : Fintype Block := Fintype.ofFinite _
  let base : Profile (N.informationAgentSignature N.playedInformation) :=
    fun agent => Classical.choice (inhabited agent)
  let choiceOf (agent : Agent) : Part → N.Choice agent.1 agent.2.1
    | .inl chosen => Profile.update base chosen.1 chosen.2 agent
    | .inr _ => base agent
  let wayOf : Part → Way
    | .inl _ => Classical.arbitrary _
    | .inr way => way
  let lotteryOf (laws : Block → PMF Part) (key : Key) : PMF Way :=
    if used : .inr key ∈ Set.range group then (laws ⟨.inr key, used⟩).map wayOf
    else PMF.pure (Classical.arbitrary _)
  let weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < weight n := by dsimp only [weight]; positivity
  have small (n : ℕ) : weight n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have vanishes : Tendsto weight atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let law (n : ℕ) (laws : Block → PMF Part) (agent : Agent) (part : Part) :
      PMF (N.Choice agent.1 agent.2.1) :=
    if (shared agent.1 agent.2.1).isSome then
      component n (lotteryOf laws) agent.1 agent.2.1 (wayOf part)
    else mix (weight n) (positive n).le (small n) (uniformLaw _) (PMF.pure (choiceOf agent part))
  let limitLaw (agent : Agent) (part : Part) : PMF (N.Choice agent.1 agent.2.1) :=
    if (shared agent.1 agent.2.1).isSome then limitComponent agent.1 agent.2.1 (wayOf part) else
      PMF.pure (choiceOf agent part)
  have lawFull (n : ℕ) (laws : Block → PMF Part) (agent : Agent) (part : Part) :
      FullSupport (law n laws agent part) := by
    dsimp only [law]
    split_ifs with keyed
    · exact full n _ _ _ keyed _
    · exact fun a => mem_support_mix_left _ _ _ (positive n) (mem_support_uniformLaw a)
  have lawTends (laws : ℕ → Block → PMF Part) (agent : Agent) (part : Part) :
      PMFConvergesPointwise (fun n => law n (laws n) agent part) (limitLaw agent part) := by
    dsimp only [law, limitLaw]
    split_ifs with keyed
    · exact tends _ _ _ keyed _
    · exact pmfConvergesPointwise_mix_zero weight _ small vanishes _ _
  let own (agent : Agent) : Block := ⟨group agent, agent, rfl⟩
  let profile (n : ℕ) (laws : Block → PMF Part) : (i : ι) → N.BehavioralPolicy i :=
    N.agentBehavior N.playedInformation fallback fun agent =>
      (laws (own agent)).bind (law n laws agent)
  have at' (n : ℕ) (laws : Block → PMF Part) (agent : Agent) :
      profile n laws agent.1 agent.2.1 = (laws (own agent)).bind (law n laws agent) :=
    N.agentBehavior_at N.playedInformation fallback _ agent
  have profileFull (n : ℕ) (laws : Block → PMF Part) (i : ι) (site : N.InformationSite i)
      (choice : N.Choice i site.1) : choice ∈ (profile n laws i site.1).support := by
    rw [at' n laws (N.agentAt site)]
    obtain ⟨part, member⟩ := (laws (own (N.agentAt site))).support_nonempty
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨part, member,
      lawFull n laws (N.agentAt site) part choice⟩
  let assess (n : ℕ) (laws : Block → PMF Part) : N.BehavioralAssessment :=
    N.bayesAssessment (profile n laws) (profileFull n laws) antichain
  -- the assessments depend continuously on the lotteries
  let Domain := Set.pi Set.univ fun _ : Block => simplexWeights Part
  let lawsOf (x : Domain) (block : Block) : PMF Part :=
    PMF.ofSimplex (x.property block (Set.mem_univ block))
  have lawsTend {points : ℕ → Domain} {point : Domain} (near : Tendsto points atTop (nhds point))
      (block : Block) : PMFConvergesPointwise (fun m => lawsOf (points m) block)
        (lawsOf point block) := by
    refine pmfConvergesPointwise_iff_toReal.mpr fun part => ?_
    have value (x : Domain) : (lawsOf x block part).toReal = x.1 block part :=
      congrFun (PMF.ofSimplex_toReal (x.property block (Set.mem_univ block))) part
    simp only [value]
    exact (((continuous_apply part).comp ((continuous_apply block).comp
      continuous_subtypeVal)).tendsto point).comp near
  have lawNear (n : ℕ) {points : ℕ → Domain} {point : Domain}
      (near : Tendsto points atTop (nhds point)) (agent : Agent) (part : Part) :
      PMFConvergesPointwise (fun m => law n (lawsOf (points m)) agent part)
        (law n (lawsOf point) agent part) := by
    dsimp only [law]
    split_ifs with keyed
    · refine continuous n _ _ keyed _ _ _ fun key => ?_
      dsimp only [lotteryOf]
      split_ifs with used
      · exact (lawsTend near _).map _
      · exact pmfConvergesPointwise_const _
    · exact pmfConvergesPointwise_const _
  have profileNear (n : ℕ) {points : ℕ → Domain} {point : Domain}
      (near : Tendsto points atTop (nhds point)) (i : ι) (info : N.InfoState i) :
      PMFConvergesPointwise (fun m => profile n (lawsOf (points m)) i info)
        (profile n (lawsOf point) i info) := by
    by_cases played : info ∈ N.playedInformation i
    · simp only [at' n _ ⟨i, info, played⟩]
      exact (lawsTend near _).bind fun part => lawNear n near _ part
    · simp only [profile, agentBehavior, played, ↓reduceDIte]
      exact pmfConvergesPointwise_const _
  have assessNear (n : ℕ) {points : ℕ → Domain} {point : Domain}
      (near : Tendsto points atTop (nhds point)) : BehavioralAssessmentConvergesPointwise
        (fun m => assess n (lawsOf (points m))) (assess n (lawsOf point)) := by
    refine ⟨fun i site => profileNear n near i site.1, fun i site =>
      pmfConvergesPointwise_iff_toReal.mpr fun h => ?_⟩
    exact ((N.continuous_bayesBelief_prob (.of_finite_history) (fun x => profile n (lawsOf x))
      (fun i info choice => continuous_iff_seqContinuous.mpr fun _ _ near' =>
        (profileNear n near' i info).toReal choice) i site (antichain i site)
      (fun x => N.informationMass_pos_of_fullSupport _ (profileFull n (lawsOf x)) i site)
      h).tendsto point).comp near
  let score (n : ℕ) (laws : Block → PMF Part) (block : Block) (part : Part) : ℝ :=
    ∑ agent ∈ Finset.univ.filter fun agent => own agent = block,
      if decision : N.IsDecisionInfo agent.1 agent.2.1 then
        (assess n laws).gain ends payoff ⟨agent.2.1, decision⟩ (law n laws agent part) else 0
  choose points best using fun n =>
    exists_localChoice_fixedPoint (fun x : Domain => score n (lawsOf x)) fun block part =>
      continuous_iff_seqContinuous.mpr fun _ _ near => tendsto_finsetSum _ fun agent _ => by
        by_cases decision : N.IsDecisionInfo agent.1 agent.2.1
        · simp only [decision, ↓reduceDIte]
          exact (assessNear n near).gain ends payoff ⟨agent.2.1, decision⟩ (lawNear n near _ _)
        · simp only [decision, ↓reduceDIte]
          exact tendsto_const_nhds
  let weights (n : ℕ) : Block → PMF Part := lawsOf (points n)
  have optimal (n : ℕ) (block : Block) (part : Part) : score n (weights n) block part ≤ 0 := by
    refine le_trans (le_of_eq (expect_pure _ _).symm) ((best n block (PMF.pure part)).trans
      (le_of_eq ?_))
    change expect (weights n block) (score n (weights n) block) = 0
    simp only [score, Finset.sum_filter]
    rw [expect_sum _ _ fun _ => payoffIntegrable_of_finite _ _]
    refine Finset.sum_eq_zero fun agent _ => ?_
    by_cases mine : own agent = block
    swap
    · simp only [mine, ↓reduceIte]
      exact expect_constant _ _
    subst mine
    simp only [↓reduceIte]
    by_cases decision : N.IsDecisionInfo agent.1 agent.2.1
    · simp only [decision, ↓reduceDIte]
      refine ((assess n (weights n)).gain_bind remembers ends payoff ⟨agent.2.1, decision⟩
        (weights n (own agent)) (law n (weights n) agent)).symm.trans ?_
      exact (congrArg _ (at' n (weights n) agent).symm).trans
        ((assess n (weights n)).gain_strategy ends payoff ⟨agent.2.1, decision⟩)
    · simp only [decision, ↓reduceDIte]
      exact expect_constant _ _
  let sequence (n : ℕ) : N.BehavioralAssessment := assess n (weights n)
  obtain ⟨limit, index, increasing, converges⟩ :=
    N.exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight sequence
      (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  have mixed (n : ℕ) : (sequence n).IsFullyMixed := profileFull n (weights n)
  have bayes (n : ℕ) : BehavioralAssessment.IsBayesConsistent N (sequence n) antichain :=
    N.bayesAssessment_isBayesConsistent _ _ _
  have consistent := converges.isSequentiallyConsistent antichain (fun n => mixed (index n))
    fun n => bayes (index n)
  obtain ⟨limitWeights, inner, innerIncreasing, weightsConverge⟩ :=
    exists_subseq_pmfConvergesPointwise_pi fun n => weights (index n)
  have groupOf {agent : Agent} {key : Key} (keyed : shared agent.1 agent.2.1 = some key) :
      group agent = .inr key := by simp only [group, keyed, Option.elim_some]
  have mixture {agent : Agent} {key : Key} (keyed : shared agent.1 agent.2.1 = some key)
      (laws : Block → PMF Part) (kernel : ∀ i info, Way → PMF (N.Choice i info)) :
      (laws (own agent)).bind (fun part => kernel agent.1 agent.2.1 (wayOf part)) =
        (lotteryOf laws key).bind (kernel agent.1 agent.2.1) := by
    have used : .inr key ∈ Set.range group := ⟨agent, groupOf keyed⟩
    have same : own agent = ⟨.inr key, used⟩ := Subtype.ext (groupOf keyed)
    simp only [lotteryOf, used, ↓reduceDIte, PMF.bind_map, same]
    rfl
  have converges' := fun (i : ι) (site : N.InformationSite i) =>
    (converges.strategy i site).subseq innerIncreasing
  have limitAt (i : ι) (site : N.InformationSite i) : limit.strategy i site.1 =
      (limitWeights (own (N.agentAt site))).bind (limitLaw (N.agentAt site)) := by
    refine (converges' i site).unique ?_
    have joined := (weightsConverge (own (N.agentAt site))).bind
      (kernel := fun n => law (index (inner n)) (weights (index (inner n))) (N.agentAt site))
      fun part => (lawTends weights (N.agentAt site) part).subseq (increasing.comp innerIncreasing)
    rw [← funext fun n => at' (index (inner n)) (weights (index (inner n))) (N.agentAt site)]
      at joined
    exact joined
  have total (block : Block) (part : Part) :
      ∑ agent ∈ Finset.univ.filter (fun agent : Agent => own agent = block),
        (if decision : N.IsDecisionInfo agent.1 agent.2.1 then
          limit.gain ends payoff ⟨agent.2.1, decision⟩ (limitLaw agent part) else 0) ≤ 0 := by
    refine le_of_tendsto' (x := atTop) ?_ fun n => optimal (index n) block part
    refine tendsto_finsetSum _ fun agent _ => ?_
    by_cases decision : N.IsDecisionInfo agent.1 agent.2.1
    · simp only [decision, ↓reduceDIte]
      exact converges.gain ends payoff ⟨agent.2.1, decision⟩
        ((lawTends weights agent part).subseq increasing)
    · simp only [decision, ↓reduceDIte]
      exact tendsto_const_nhds
  refine ⟨index ∘ inner, fun n => lotteryOf (weights (index (inner n))), lotteryOf limitWeights,
    fun n => sequence (index (inner n)), limit, increasing.comp innerIncreasing,
    fun n => mixed _, fun n => bayes _,
    ⟨converges', fun i site => (converges.belief i site).subseq innerIncreasing⟩, consistent,
    fun key => ?_, fun n i site key keyed => ?_, fun i site key keyed => ?_,
    fun i site unkeyed choice => ?_, fun key way better i site keyed => ?_⟩
  · dsimp only [lotteryOf]
    split_ifs with used
    · exact (weightsConverge _).map _
    · exact pmfConvergesPointwise_const _
  · refine (at' _ _ (N.agentAt site)).trans
      (Eq.trans ?_ (mixture (agent := N.agentAt site) keyed _ _))
    exact congrArg _ (funext fun part =>
      ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩))
  · refine (limitAt i site).trans (Eq.trans ?_ (mixture (agent := N.agentAt site) keyed _ _))
    exact congrArg _ (funext fun part =>
      ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩))
  · have sum := total ⟨group (N.agentAt site), N.agentAt site, rfl⟩ (.inl ⟨N.agentAt site, choice⟩)
    have own (agent : Agent) (same : (⟨group agent, agent, rfl⟩ : Set.range group) =
        ⟨group (N.agentAt site), N.agentAt site, rfl⟩) : agent = N.agentAt site := by
      have same := congrArg Subtype.val same
      have mine : group (N.agentAt site) = .inl (N.agentAt site) := by
        exact congrArg (fun found : Option Key => found.elim (Sum.inl (N.agentAt site)) .inr)
          unkeyed
      replace same : group agent = .inl (N.agentAt site) := same.trans mine
      dsimp only [group] at same
      cases found : shared agent.1 agent.2.1 with
      | none =>
          rw [found] at same
          exact Sum.inl.inj same
      | some key =>
          rw [found] at same
          cases same
    rw [show (Finset.univ.filter fun agent : Agent => (⟨group agent, agent, rfl⟩ :
        Set.range group) = ⟨group (N.agentAt site), N.agentAt site, rfl⟩) = {N.agentAt site} from
      Finset.ext fun agent => by
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun inside => own agent inside.2, by rintro rfl; exact ⟨Finset.mem_univ _, rfl⟩⟩,
      Finset.sum_singleton] at sum
    have decision : N.IsDecisionInfo (N.agentAt site).1 (N.agentAt site).2.1 := site.2
    rw [dite_eq_left decision] at sum
    have chosen : limitLaw (N.agentAt site) (.inl ⟨N.agentAt site, choice⟩) = PMF.pure choice := by
      dsimp only [limitLaw]
      rw [ite_eq_right (Option.not_isSome_iff_eq_none.mpr unkeyed)]
      simp only [choiceOf, Profile.update_same]
    rw [chosen] at sum
    exact sum
  · have used : .inr key ∈ Set.range group :=
      ⟨N.agentAt site, groupOf (agent := N.agentAt site) keyed⟩
    have sum := total ⟨.inr key, used⟩ (.inr way)
    have member (agent : Agent) (inside : agent ∈ Finset.univ.filter fun agent : Agent =>
        (⟨group agent, agent, rfl⟩ : Set.range group) = ⟨.inr key, used⟩) :
        shared agent.1 agent.2.1 = some key := by
      have same : group agent = .inr key := congrArg Subtype.val (Finset.mem_filter.mp inside).2
      dsimp only [group] at same
      cases found : shared agent.1 agent.2.1 with
      | none =>
          rw [found] at same
          cases same
      | some other =>
          rw [found] at same
          exact congrArg some (Sum.inr.inj same)
    have single := (Finset.single_le_sum (fun agent inside => ?_) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (N.agentAt site),
        Subtype.ext (groupOf (agent := N.agentAt site) keyed)⟩)).trans sum
    · have decision : N.IsDecisionInfo (N.agentAt site).1 (N.agentAt site).2.1 := site.2
      rw [dite_eq_left decision] at single
      have chosen : limitLaw (N.agentAt site) (.inr way) = limitComponent i site.1 way :=
        ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed⟩)
      rw [chosen] at single
      exact single
    · split_ifs with decision
      · have keyed' := member agent inside
        have chosen : limitLaw agent (.inr way) = limitComponent agent.1 agent.2.1 way :=
          ite_eq_left (Option.isSome_iff_exists.mpr ⟨key, keyed'⟩)
        rw [chosen]
        exact better agent.1 ⟨agent.2.1, decision⟩ keyed'
      · exact le_rfl

end Completion

end InformationModel

end GameTheory.Protocol
