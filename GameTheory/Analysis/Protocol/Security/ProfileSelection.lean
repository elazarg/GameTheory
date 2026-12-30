module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.ProfileDependentEquilibrium
public import GameTheory.Analysis.Protocol.Security.OutcomeSelection
public import GameTheory.Analysis.Protocol.InformationLocalization

@[expose] public section

/-! # Realizing the joint history law of security strategies in sequential equilibrium -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open Filter GameTheory.Math.Probability
open scoped Topology

variable {E : ExecutionProtocol Bool} (M : InformationModel E) [Finite E.History]

omit [Finite E.History] in
private theorem terminal_mass {n : ℕ} (bounded : E.BoundedHorizon n)
    (p : Profile M.behavioralSignature) (h : E.History) (done : E.terminal h.state) :
    M.runBehavioral p n h = M.historyReachWeight p h := by
  let ends := bounded.wellFoundedHistories
  have cone : {k : E.History | E.HistoryReaches h k} = {h} := by
    ext k
    constructor
    · rintro ⟨steps, reaches⟩
      exact reaches.eq_of_terminal done
    · rintro rfl
      exact ExecutionProtocol.HistoryReaches.refl E _
  have prob := M.coneMass_eq_historyReachWeight ends p h
  change (M.runBehavioralTerminalFrom ends p E.initHistory).toOuterMeasure _ = _ at prob
  simpa only [cone, PMF.toOuterMeasure_apply_singleton,
    M.runBehavioralTerminalFrom_initHistory ends _ bounded] using prob

/-- If either unilateral replacement leaves the distribution of complete histories unchanged,
replacing both players leaves it unchanged as well. This uses the recorded actions in a history. -/
theorem run_eq_of_unilateral_law_eq {n : ℕ} (bounded : E.BoundedHorizon n)
    (p r : Profile M.behavioralSignature)
    (same : ∀ i, M.runBehavioral (Profile.update (sig := M.behavioralSignature) p i (r i)) n =
      M.runBehavioral p n) : M.runBehavioral p n = M.runBehavioral r n := by
  classical
  let _ := Fintype.ofFinite E.History
  let mass (s : Profile M.behavioralSignature) (h : E.History) := (M.runBehavioral s n h).toReal
  let swap (i : Bool) := Profile.update (sig := M.behavioralSignature) p i (r i)
  have unchanged (i h) : mass (swap i) h = mass p h := by simp only [mass, swap, same]
  have below (h : E.History) : mass p h ≤ mass r h := by
    by_cases positive : 0 < mass p h
    · have reached : h ∈ (M.runBehavioral p n).support :=
        (PMF.mem_support_iff ..).2 (fun zero => by simp [mass, zero] at positive)
      have done := M.runBehavioralFrom_terminal_of_bound p bounded E.initHistory h reached
      let own (s : Profile M.behavioralSignature) := M.ownPlayReachProbability (s false)
        (M.ownPlay false h.trace)
      let rest (s : Profile M.behavioralSignature) :=
        M.counterfactualReachProbability s false h.trace
      have factors (s : Profile M.behavioralSignature) : mass s h = own s * rest s := by
        dsimp only [mass]
        rw [terminal_mass M bounded _ _ done,
          M.historyReachProbability_eq_player_mul_counterfactual s false h.trace,
          M.playerReachProbability_eq_ownPlayReachProbability]
      have fixed0 : rest (swap false) = rest p :=
        M.counterfactualReachProbability_eq_of_eq_off
          (fun j hj => Profile.update_of_ne _ _ hj) h.trace
      have fixed1 : rest (swap true) = rest r := by
        apply M.counterfactualReachProbability_eq_of_eq_off
        intro j different
        cases j <;> simp_all [swap, Profile.update_same]
      have own0 : own (swap false) = own r := by simp [own, swap, Profile.update_same]
      have own1 : own (swap true) = own p := by simp [own, swap, Profile.update_of_ne]
      have cross : mass p h * mass r h = mass (swap true) h * mass (swap false) h := by
        rw [factors, factors, factors, factors, own0, own1, fixed0, fixed1]
        ring
      rw [unchanged, unchanged] at cross
      exact (mul_left_cancel₀ positive.ne' cross).symm.le
    · exact (le_of_not_gt positive).trans ENNReal.toReal_nonneg
  have total (s) : ∑ h, mass s h = 1 := by
    simpa only [mass, tsum_fintype] using pmf_weight_tsum_one (M.runBehavioral s n)
  have vanishes : ∑ h, (mass r h - mass p h) = 0 := by
    rw [Finset.sum_sub_distrib, total, total, sub_self]
  have atoms := (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => sub_nonneg.mpr (below h))).1 vanishes
  apply PMF.ext
  intro h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (sub_eq_zero.mp (atoms h (Finset.mem_univ h))).symm

private theorem score_difference {α : Type*} [Fintype α] (law other : PMF α) :
    let gap := fun h => (law h).toReal - (other h).toReal
    expect law gap - expect other gap = ∑ h, (gap h)^2 := by
  intro gap
  rw [expect_eq_sum, expect_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  dsimp [gap]
  ring

/-- If each player's specified strategy independently secures its share of a common surplus
ceiling, some sequential equilibrium realizes their complete joint history law. -/
theorem exists_sequentialEquilibrium_with_security_law
    (memory : M.DecisionRecall) (fallback : ∀ i, M.Policy i)
    {n : ℕ} (bounded : E.BoundedHorizon n)
    (u : E.History → Bool → ℝ) (v : Bool → ℝ) (r : Profile M.behavioralSignature)
    (ceiling : ∀ h, u h false + u h true ≤ v false + v true)
    (secure : ∀ p i, v i ≤ expect (M.runBehavioral
      (Profile.update (sig := M.behavioralSignature) p i (r i)) n) (u · i)) :
    ∃ a : M.BehavioralAssessment, a.IsSequentialEquilibrium memory.decisionInformationAntichain
      bounded.wellFoundedHistories (fun i h => u h i) ∧
      M.runBehavioral a.strategy n = M.runBehavioral r n := by
  classical
  let _ := Fintype.ofFinite E.History
  let ends := bounded.wellFoundedHistories
  let law (p : Profile M.behavioralSignature) := M.runBehavioral p n
  let swap (p : Profile M.behavioralSignature) (i : Bool) :=
    Profile.update (sig := M.behavioralSignature) p i (r i)
  let gap (p : Profile M.behavioralSignature) (i : Bool) (h : E.History) :=
    (law p h).toReal - (law (swap p i) h).toReal
  let weight (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have positive (k) : 0 < weight k := by dsimp [weight]; positivity
  have vanishes : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let reward (k : ℕ) (p : Profile M.behavioralSignature) (i : Bool) (h : E.History) :=
    u h i - weight k * gap p i h
  have continuousReward (k) (p : M.DecisionSimplex → Profile M.behavioralSignature)
      (hp : ∀ i info a, Continuous fun x => (p x i info a).toReal) (i h) :
      Continuous fun x => reward k (p x) i h := by
    apply continuous_const.sub (continuous_const.mul _)
    apply Continuous.sub
    · exact M.continuous_runBehavioralFrom_prob
        ExecutionProtocol.FiniteTransitions.of_finite_history
        p hp n E.initHistory h
    · exact M.continuous_runBehavioralFrom_prob
        ExecutionProtocol.FiniteTransitions.of_finite_history
        _ (M.continuous_update_prob p hp i (fun _ => r i) (fun _ _ => continuous_const))
        n E.initHistory h
  have lawLimit {p : ℕ → Profile M.behavioralSignature} {t : Profile M.behavioralSignature}
      (hp : ∀ i (s : M.InformationSite i), PMFConvergesPointwise (fun k => p k i s.1) (t i s.1)) :
      PMFConvergesPointwise (fun k => law (p k)) (law t) := by
    have limits := M.runBehavioralTerminalFrom_convergesPointwise ends hp E.initHistory
    simpa only [M.runBehavioralTerminalFrom_initHistory ends _ bounded] using limits
  have rewardLimit (k) {p : ℕ → Profile M.behavioralSignature} {t : Profile M.behavioralSignature}
      (hp : ∀ i (s : M.InformationSite i), PMFConvergesPointwise (fun j => p j i s.1) (t i s.1))
      (i h) : Tendsto (fun j => reward k (p j) i h) atTop (𝓝 (reward k t i h)) := by
    have changed := lawLimit (M.update_convergesPointwise_on_sites hp i
      (alternative := fun _ => r i) (fun _ => pmfConvergesPointwise_const _))
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (((lawLimit hp).toReal h).sub (changed.toReal h)))
  choose seq eqm using fun k => M.exists_equilibrium_at_profile_reward memory fallback ends
    (reward k) (continuousReward k) (fun hp => rewardLimit k hp)
  have selected (k) : law (seq k).strategy = law r := by
    let p := (seq k).strategy
    let game := M.toBehavioralGameForm n
    have : Finite game.sig.Outcome := inferInstanceAs (Finite E.History)
    let perturbed := fun h i => reward k p i h
    have truncated := ((seq k).isSequentialEquilibrium_iff_truncated_of_bounded _
      memory.decisionInformationAntichain ends bounded (reward k p)).mp (eqm k)
    have nash := (((seq k).isSequentialEquilibriumFor_iff_nash_and_unreached M memory
      bounded perturbed).mp truncated).2.1
    have root := (isεNash_iff_expect_le_of_finite (form := game) perturbed).1
      ((isNash_iff_isεNash_zero game perturbed).mp nash)
    let sq (i : Bool) := ∑ h, (gap p i h)^2
    have lower (i) : v i + weight k * sq i ≤ expect (law p) (u · i) := by
      have bound := root i (r i)
      change expect (law (swap p i)) (fun h => u h i - weight k * gap p i h) ≤
        expect (law p) (fun h => u h i - weight k * gap p i h) + 0 at bound
      simp only [expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..),
        expect_const_mul, add_zero] at bound
      have distance : expect (law p) (gap p i) - expect (law (swap p i)) (gap p i) = sq i :=
        score_difference (law p) (law (swap p i))
      rw [← distance]
      have guarantee : v i ≤ expect (law (swap p i)) (u · i) := secure p i
      linarith
    have cap := expect_le_const (law p) (fun h => u h false + u h true)
      (payoffIntegrable_of_finite ..) _ (fun h _ => ceiling h)
    rw [expect_add (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)] at cap
    have nonneg (i) : 0 ≤ weight k * sq i :=
      mul_nonneg (positive k).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have zero (i) : sq i = 0 := by
      have prod : weight k * sq i = 0 := by
        cases i <;> linarith [lower false, lower true, nonneg false, nonneg true]
      exact (mul_eq_zero.mp prod).resolve_left (positive k).ne'
    apply M.run_eq_of_unilateral_law_eq bounded
    intro i
    apply PMF.ext
    intro h
    have square := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (gap p i j))).1 (zero i) h (Finset.mem_univ _)
    have eq : gap p i h = 0 := by nlinarith
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (sub_eq_zero.mp eq).symm
  obtain ⟨target, ns, grows, conv⟩ :=
    M.exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight
      seq (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  refine ⟨target, conv.equilibrium_payoff_limit M memory.decisionInformationAntichain ends
    (fun i h => u h i) (fun k => reward (ns k) (seq (ns k)).strategy) (fun k => weight (ns k))
    (vanishes.comp grows.tendsto_atTop) ?_ (fun k => eqm (ns k)), ?_⟩
  · intro k i h
    let p := (seq (ns k)).strategy
    have close : |gap p i h| ≤ 1 := abs_le.mpr ⟨by
      dsimp [gap]
      linarith [pmf_toReal_apply_le_one (law (swap p i)) h,
        ENNReal.toReal_nonneg (a := law p h)], by
      dsimp [gap]
      linarith [pmf_toReal_apply_le_one (law p) h,
        ENNReal.toReal_nonneg (a := law (swap p i) h)]⟩
    change |u h i - weight (ns k) * gap p i h - u h i| ≤ _
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (positive _)]
    exact mul_le_of_le_one_right (positive _).le close
  · apply PMF.ext
    intro h
    have limit := lawLimit conv.1 h
    simp only [selected] at limit
    exact tendsto_nhds_unique limit tendsto_const_nhds

end GameTheory.Protocol.InformationModel
