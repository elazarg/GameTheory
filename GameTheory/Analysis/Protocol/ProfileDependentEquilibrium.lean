module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.EquilibriumPayoffLimit
public import GameTheory.Analysis.Protocol.RestrictionIncentives

@[expose] public section

/-! # Sequential equilibrium with terminal rewards evaluated at the incumbent profile -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open Filter GameTheory.Math.Probability
open scoped Topology

variable {ι : Type*} {E : ExecutionProtocol ι} (M : InformationModel E)
  [Finite ι] [DecidableEq ι] [Finite E.History]

/-- Product of the action simplices at actual decision sites. -/
abbrev DecisionSimplex :=
  ↥(Set.pi Set.univ fun c : (i : ι) × M.InformationSite i => simplexWeights (M.Choice c.1 c.2.1))

private theorem perturbed_optimum
    (memory : M.DecisionRecall) (fallback : ∀ i, M.Policy i)
    (reward : Profile M.behavioralSignature → ι → E.History → ℝ)
    (continuousReward : ∀ (p : M.DecisionSimplex → Profile M.behavioralSignature),
      (∀ i info a, Continuous fun x => (p x i info a).toReal) →
      ∀ i h, Continuous fun x => reward (p x) i h)
    (ε : ℝ) (pos : 0 < ε) (upper : ε ≤ 1) (ends : E.WellFoundedHistories) :
    ∃ a : M.BehavioralAssessment, a.IsFullyMixed ∧
      BehavioralAssessment.IsBayesConsistent M a memory.decisionInformationAntichain ∧
      ∀ i (site : M.InformationSite i) (alt : M.BehavioralPolicy i),
        (∀ later : M.InformationSite i,
          alt later.1 ∈ M.uniformTrembleLaws ε pos.le upper i later.1) →
        (a.continuationContext ends site (reward a.strategy i)).value alt ≤
          (a.continuationContext ends site (reward a.strategy i)).value (a.strategy i) := by
  classical
  let _ := Fintype.ofFinite ι
  let Coord := (i : ι) × M.InformationSite i
  let Action (c : Coord) := M.Choice c.1 c.2.1
  let _ : Fintype Coord := Fintype.ofFinite _
  let _ : ∀ c : Coord, Fintype (Action c) := fun _ => Fintype.ofFinite _
  let coin (i : ι) (s : M.InformationSite i) := @uniformLaw (M.Choice i s.1) (Fintype.ofFinite _) _
  let res (x : M.DecisionSimplex) (i : ι) (s : M.InformationSite i) : PMF (M.Choice i s.1) :=
    @PMF.ofSimplex _ (Fintype.ofFinite _) _ (x.property ⟨i, s⟩ (Set.mem_univ _))
  let p (x : M.DecisionSimplex) (i : ι) : M.BehavioralPolicy i := fun info =>
    if hs : M.IsDecisionInfo i info then mix ε pos.le upper (coin i ⟨info, hs⟩) (res x i ⟨info, hs⟩)
    else PMF.pure (fallback i info)
  have atSite (x) (i) (s : M.InformationSite i) :
      p x i s.1 = mix ε pos.le upper (coin i s) (res x i s) := dite_eq_left s.2
  have full (x i) (s : M.InformationSite i) (a) : a ∈ (p x i s.1).support := by
    rw [atSite]
    exact mem_support_mix_left _ _ _ pos (@mem_support_uniformLaw _ (Fintype.ofFinite _) _ a)
  let assessment x := M.bayesAssessment (p x) (full x) memory.decisionInformationAntichain
  have hp (i info a) : Continuous fun x => (p x i info a).toReal := by
    by_cases hs : M.IsDecisionInfo i info
    · obtain ⟨s, rfl⟩ : ∃ s : M.InformationSite i, s.1 = info := ⟨⟨info, hs⟩, rfl⟩
      simp only [atSite, mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul]
      have coord (x : M.DecisionSimplex) : (res x i s a).toReal = x.val ⟨i, s⟩ a :=
        congrFun (@PMF.ofSimplex_toReal _ (Fintype.ofFinite _) _ _) a
      simp only [coord]
      exact continuous_const.add (continuous_const.mul ((continuous_apply a).comp
        ((continuous_apply (⟨i, s⟩ : Coord)).comp continuous_subtypeVal)))
    · simp only [p, dite_eq_right hs]
      exact continuous_const
  let score (x : M.DecisionSimplex) (c : Coord) (a : Action c) :=
    ((assessment x).continuationContext ends c.2 (reward (p x) c.1)).value
      ((p x c.1).commit c.2.1 a)
  have hscore (c : Coord) (a : Action c) : Continuous fun x => score x c a := by
    obtain ⟨n, _, bounded⟩ := E.exists_pos_boundedHorizon
    let _ := Fintype.ofFinite E.History
    let _ := Fintype.ofFinite (M.InformationHistory c.1 c.2.1)
    simp only [score, BehavioralAssessment.continuationContext_eq_truncated_of_bounded _ _ bounded,
      Context.value, BehavioralAssessment.truncatedContinuationContext]
    apply continuous_pmf_expect
    · intro h
      apply continuous_pmf_bind_mass
      · exact M.continuous_bayesBelief_prob ExecutionProtocol.FiniteTransitions.of_finite_history
          p hp c.1 c.2 (memory.decisionInformationAntichain c.1 c.2)
          (fun x => M.informationMass_pos_of_fullSupport (p x) (full x) c.1 c.2)
      · intro past target
        apply M.continuous_runBehavioralFrom_prob
          ExecutionProtocol.FiniteTransitions.of_finite_history
        apply M.continuous_update_prob _ hp
        intro info act
        by_cases same : info = c.2.1
        · subst info
          simp only [BehavioralPolicy.commit_self]
          exact continuous_const
        · simpa only [BehavioralPolicy.commit_of_ne _ _ _ same] using hp c.1 info act
    · exact continuousReward p hp c.1
  obtain ⟨x, best⟩ := exists_localChoice_fixedPoint score hscore
  have bayes := M.bayesAssessment_isBayesConsistent (p x) (full x)
    memory.decisionInformationAntichain
  refine ⟨assessment x, full x, bayes, ?_⟩
  intro player decision replacement feasible
  refine BehavioralAssessment.continuation_value_le_of_locallyOptimal M memory
    (assessment x) (full x) bayes
    (fun i info law => ∀ [Finite (M.Choice i info)] [Nonempty (M.Choice i info)],
      law ∈ M.uniformTrembleLaws ε pos.le upper i info)
    (reward (p x)) ends ?_ player decision replacement (fun s => feasible s)
  intro i site law allowed
  obtain ⟨alt, rfl⟩ := allowed
  let value := score x ⟨i, site⟩
  let ctx := (assessment x).continuationContext ends site (reward (p x) i)
  have lin (lottery : PMF (M.Choice i site.1)) :
      ctx.value ((p x i).withLaw site.1 lottery) = expect lottery value :=
    (assessment x).continuationContext_withLaw_eq_expect memory.actsOnceWhereItMatters ends
      site (p x i) lottery _
  have baseline := lin (p x i site.1)
  rw [BehavioralPolicy.withLaw_eq_self] at baseline
  change ctx.value ((p x i).withLaw site.1 _) ≤ ctx.value (p x i)
  rw [lin, baseline, atSite]
  rw [expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..),
    expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (best ⟨i, site⟩ alt) (sub_nonneg.mpr upper))

/-- The incumbent and every alternative face the same terminal reward table. The table may
depend continuously on the incumbent. Off-path beliefs and rationality use that same table. -/
theorem exists_equilibrium_at_profile_reward
    (memory : M.DecisionRecall) (fallback : ∀ i, M.Policy i) (ends : E.WellFoundedHistories)
    (reward : Profile M.behavioralSignature → ι → E.History → ℝ)
    (continuousReward : ∀ (p : M.DecisionSimplex → Profile M.behavioralSignature),
      (∀ i info a, Continuous fun x => (p x i info a).toReal) →
      ∀ i h, Continuous fun x => reward (p x) i h)
    (rewardLimit : ∀ {p : ℕ → Profile M.behavioralSignature}
      {target : Profile M.behavioralSignature},
      (∀ i (s : M.InformationSite i), PMFConvergesPointwise (fun n => p n i s.1) (target i s.1)) →
      ∀ i h, Tendsto (fun n => reward (p n) i h) atTop (𝓝 (reward target i h))) :
    ∃ a : M.BehavioralAssessment, a.IsSequentialEquilibrium memory.decisionInformationAntichain
      ends (reward a.strategy) := by
  classical
  let weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have pos (n) : 0 < weight n := by dsimp [weight]; positivity
  have upper (n) : weight n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have vanish : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose seq full bayes best using fun n => perturbed_optimum M memory fallback reward
    continuousReward (weight n) (pos n) (upper n) ends
  obtain ⟨target, ns, grows, conv⟩ :=
    M.exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight
      seq (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  refine ⟨target, ?_, conv.isSequentiallyConsistent _ (fun n => full (ns n))
    (fun n => bayes (ns n))⟩
  intro i site
  apply (Context.isLocallyOptimal_iff_of_integrable (payoffIntegrable_of_finite ..)
    (fun _ _ => payoffIntegrable_of_finite ..)).2
  intro alt _
  let mixed (n : ℕ) (s : M.InformationSite i) := mix (weight (ns n)) (pos _).le (upper _)
    (@uniformLaw (M.Choice i s.1) (Fintype.ofFinite _) _) (alt s.1)
  let repair (n : ℕ) : M.BehavioralPolicy i := fun info =>
    if hs : M.IsDecisionInfo i info then mixed n ⟨info, hs⟩ else alt info
  have atSite (n) (s : M.InformationSite i) : repair n s.1 = mixed n s := dite_eq_left s.2
  have runLimit {p : ℕ → M.BehavioralPolicy i} {q : M.BehavioralPolicy i}
      (hp : ∀ s : M.InformationSite i, PMFConvergesPointwise (fun n => p n s.1) (q s.1)) :
      Tendsto (fun n => ((seq (ns n)).continuationContext ends site
        (reward (seq (ns n)).strategy i)).value (p n)) atTop
        (𝓝 ((target.continuationContext ends site (reward target.strategy i)).value q)) := by
    simp only [BehavioralAssessment.continuationContext_value]
    apply PMFConvergesPointwise.expect_varying_finite _ (rewardLimit conv.1 i)
    apply (conv.2 i site).bind
    intro h
    exact M.runBehavioralTerminalFrom_convergesPointwise ends
      (M.update_convergesPointwise_on_sites conv.1 i hp) h.1
  have hrepair (s : M.InformationSite i) :
      PMFConvergesPointwise (fun n => repair n s.1) (alt s.1) := by
    simp only [atSite]
    exact pmfConvergesPointwise_mix_zero _ _ _ (vanish.comp grows.tendsto_atTop) _ _
  exact le_of_tendsto_of_tendsto (runLimit hrepair) (runLimit (conv.1 i)) (Eventually.of_forall
    fun n => best (ns n) i site (repair n) (fun s => ⟨alt s.1, atSite n s⟩))

end GameTheory.Protocol.InformationModel
