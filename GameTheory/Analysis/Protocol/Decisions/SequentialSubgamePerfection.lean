module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.BehavioralContinuation
public import GameTheory.Analysis.Protocol.Beliefs.CrossSiteBeliefs
public import GameTheory.Core.UtilityComparison
public import GameTheory.Analysis.Protocol.InformationLocalization

@[expose] public section

/-! # A sequential equilibrium is subgame perfect

A subgame starts at a history that every player can tell from the histories outside
(`GameTheory.Protocol.InformationModel.IsSubgameRoot`). Play may never get there. The strategies of
a sequential equilibrium are still optimal from there
(`GameTheory.Protocol.InformationModel.BehavioralAssessment.isBehavioralSubgamePerfect`).

A deviation changes the play of a subgame only from the first decision of the player in it on. All
histories of such an information set lie in the subgame, and consistent beliefs are in proportion
to the probabilities with which play from the root of the subgame gets to them, even if the root
itself has probability zero. So the gain of the deviation is a sum of the gains at these
information sets, and none of them is positive.

A finished history may in general have the information state of a decision. Then the beliefs could
all lie on finished histories, and nothing would be known about the subgame. The theorem excludes
this (`GameTheory.Protocol.InformationModel.InformationSite.AllNonterminal`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory GameTheory.Math.Probability ExecutionProtocol
open scoped ENNReal

/-- If weights are in proportion to a law, then a gain that is not positive on average under the
law is not positive under the weights either. -/
private theorem weighted_gain_nonpos {α : Type*} [Fintype α] (law : PMF α) (weight gain : α → ℝ)
    (nonneg : ∀ a, 0 ≤ weight a)
    (odds : ∀ a b, (law b).toReal * weight a = (law a).toReal * weight b)
    (average : expect law gain ≤ 0) : ∑ a, weight a * gain a ≤ 0 := by
  have unit : ∑ a, (law a).toReal = 1 := by
    have := expect_constant law 1
    simpa only [expect_eq_sum, mul_one] using this
  calc ∑ b, weight b * gain b
      = ∑ b, (∑ a, (law a).toReal) * (weight b * gain b) := by simp only [unit, one_mul]
    _ = ∑ b, ∑ a, weight a * ((law b).toReal * gain b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, ← odds a b]
        ring
    _ = (∑ a, weight a) * expect law gain := by
        rw [expect_eq_sum, Finset.sum_mul_sum, Finset.sum_comm]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun a _ => nonneg a) average

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- The first decisions of a player in the part of the game that starts at `root`. -/
private def IsFirstDecision (root : E.History) (who : ι) (h : E.History) : Prop :=
  E.HistoryReaches root h ∧ ¬ E.terminal h.state ∧ E.active h.state who ∧
    ∀ g, E.HistoryReaches root g → ¬ E.terminal g.state → E.active g.state who →
      E.HistoryReaches g h → g = h

variable {root : E.History} {who : ι}

private theorem firstDecision_antichain (first second : E.History)
    (one : IsFirstDecision root who first) (two : IsFirstDecision root who second)
    (reach : E.HistoryReaches first second) : first = second :=
  two.2.2.2 first one.1 one.2.1 one.2.2.1 reach

private theorem exists_firstDecision (h : E.History) (inside : E.HistoryReaches root h)
    (live : ¬ E.terminal h.state) (acting : E.active h.state who) :
    ∃ g, IsFirstDecision root who g ∧ E.HistoryReaches g h := by
  induction depth : h.trace.length using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases first : IsFirstDecision root who h
    · exact ⟨h, first, .refl E h⟩
    · have earlier : ∃ g, E.HistoryReaches root g ∧ ¬ E.terminal g.state ∧
          E.active g.state who ∧ E.HistoryReaches g h ∧ g ≠ h := by
        by_contra none
        push Not at none
        exact first ⟨inside, live, acting, none⟩
      obtain ⟨g, inside', live', acting', ⟨fuel, reach⟩, different⟩ := earlier
      have shorter : g.trace.length < n := by
        rw [← depth]
        refine lt_of_le_of_ne reach.trace_length_le fun same => different ?_
        exact (reach.eq_of_trace_length_eq same).symm
      obtain ⟨f, isFirst, more, start⟩ := ih _ shorter g inside' live' acting' rfl
      exact ⟨f, isFirst, more + fuel, start.trans reach⟩

variable {M}

/-- The information of a player tells whether this is its first decision in the subgame. -/
private theorem firstDecision_of_info (subgame : M.IsSubgameRoot root)
    (remembers : M.DecisionRecall) {site : M.InformationSite who} (live : site.AllNonterminal)
    (h k : M.InformationHistory who site.1) (first : IsFirstDecision root who h.1) :
    IsFirstDecision root who k.1 := by
  have same : M.infoOf who h.1.trace = M.infoOf who k.1.trace := h.2.trans k.2.symm
  refine ⟨subgame who h.1 k.1 first.1 first.2.1 first.2.2.1 (live k) (site.active M k) same,
    live k, site.active M k, fun g insideG liveG actingG reach => ?_⟩
  obtain ⟨fuel, path⟩ := id reach
  cases path with
  | refl => rfl
  | step joint isLegal realized rest =>
      obtain ⟨chosen, played⟩ := (E.legalOption_of_legal isLegal who).exists_eq_some_of_active
        (joint who) actingG
      have entry : (M.infoOf who g.trace, chosen) ∈
          M.ownPlay who (g.extend isLegal realized).trace := by
        simp only [ExecutionProtocol.History.extend, InfoSignals.ownPlay_extend, played,
          List.mem_cons, true_or]
      have later := (M.ownPlay_isSuffix_of_reachesWithin who rest).subset entry
      rw [← remembers who site h k] at later
      obtain ⟨f, info, actingF, liveF, reachF⟩ :=
        M.exists_decision_ancestor_of_mem_ownPlay who h.1.trace later
      have insideF := subgame who g f insideG liveG actingG liveF actingF info.symm
      have isFirst := first.2.2.2 f insideF liveF actingF reachF
      exact M.siteHistory_antichain (remembers.decisionInformationAntichain who site) g k.1
        (info.symm.trans (by rw [isFirst]; exact h.2)) k.2 reach

variable [E.FiniteMovers]

/-- The probability that play from `root` passes through a history below it. -/
private theorem coneMass_eq_run (certificate : E.WellFoundedHistories)
    (profile : ∀ i, M.BehavioralPolicy i) (h : E.History) (below : E.HistoryReaches root h) :
    E.coneMass certificate (M.randomizedChooser profile) h root =
      M.runBehavioralFrom profile (h.trace.length - root.trace.length) root h := by
  classical
  let n := h.trace.length - root.trace.length
  have deep : root.trace.length ≤ h.trace.length := below.elim fun _ path => path.trace_length_le
  rw [ExecutionProtocol.coneMass, E.randomizedBackwardLaw_eq_bind_runRandomizedFor certificate _ n,
    PMF.toOuterMeasure_bind_apply]
  refine (tsum_eq_single h fun prior different => ?_).trans ?_
  · by_cases reached : prior ∈ (M.runBehavioralFrom profile n root).support
    · refine mul_eq_zero_of_right _ ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)
      refine Set.disjoint_left.2 fun final after cone => different ?_
      obtain ⟨fuel, path⟩ := E.randomizedBackwardLaw_support_reaches prior final after
      obtain ⟨coneFuel, conePath⟩ := cone
      have upper := (M.runBehavioralFrom_reachesWithin profile n root prior
        reached).trace_length_le_add
      have lower : h.trace.length ≤ prior.trace.length := by
        rcases E.runRandomizedFor_terminal_or_length (M.randomizedChooser profile) n root prior
            reached with ended | long
        · have same : final = prior := path.eq_of_terminal ended
          subst same
          exact conePath.trace_length_le
        · omega
      exact ExecutionProtocol.ReachesWithin.eq_start_of_same_length path conePath (by omega)
    · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).mpr reached) _
  · have sure : (E.randomizedBackwardLaw certificate (M.randomizedChooser profile)
        h).toOuterMeasure {final | E.HistoryReaches h final} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (E.randomizedBackwardLaw_support_reaches h)
    rw [sure, mul_one]
    rfl

variable [DecidableEq ι]

/-- A deviation changes the play of a subgame from the first decisions on. -/
private theorem subgame_decomposition (certificate : E.WellFoundedHistories)
    (profile : ∀ i, M.BehavioralPolicy i) (deviation : M.BehavioralPolicy who)
    (final : E.History) :
    let changed := Profile.update (sig := M.behavioralSignature) profile who deviation
    M.runBehavioralTerminalFrom certificate changed root final +
        ∑' h : {h // IsFirstDecision root who h},
          E.coneMass certificate (M.randomizedChooser profile) h root *
            M.runBehavioralTerminalFrom certificate profile h final =
      M.runBehavioralTerminalFrom certificate profile root final +
        ∑' h : {h // IsFirstDecision root who h},
          E.coneMass certificate (M.randomizedChooser profile) h root *
            M.runBehavioralTerminalFrom certificate changed h final := by
  classical
  intro changed
  let combined : E.RandomizedChooser := fun later live =>
    if E.HistoryReaches root later then M.randomizedChooser changed later live
    else M.randomizedChooser profile later live
  have inside : E.randomizedBackwardLaw certificate combined root =
      E.randomizedBackwardLaw certificate (M.randomizedChooser changed) root :=
    E.randomizedBackwardLaw_congr_of_reaches root fun later below live =>
      ite_eq_left (c := E.HistoryReaches root later) below
  have start : IsFirstDecision root who root ∨
      ∀ h, IsFirstDecision root who h → ¬ E.HistoryReaches h root := by
    by_cases first : IsFirstDecision root who root
    · exact .inl first
    · refine .inr fun h isFirst ⟨fuel, back⟩ => first ?_
      obtain ⟨more, forth⟩ := isFirst.1
      have same : h = root := forth.eq_of_trace_length_eq
        (forth.trace_length_le.antisymm back.trace_length_le)
      subst h
      exact isFirst
  have law := E.randomizedBackwardLaw_add_coneMass certificate
    (base := M.randomizedChooser profile) (inside := M.randomizedChooser changed)
    (combined := combined) (IsFirstDecision root who) firstDecision_antichain
    (fun later ⟨h, first, below⟩ live => ite_eq_left (c := E.HistoryReaches root later)
      (by obtain ⟨m, one⟩ := first.1; obtain ⟨n, two⟩ := below; exact ⟨m + n, one.trans two⟩))
    (fun later away live => by
      by_cases below : E.HistoryReaches root later
      · refine (ite_eq_left (c := E.HistoryReaches root later) below).trans ?_
        refine M.behavioralJoint_congr later.trace live fun player => ?_
        by_cases deviator : player = who
        · subst deviator
          have passive : ¬ E.active later.state player := fun acting => by
            obtain ⟨h, first, reach⟩ := exists_firstDecision later below live acting
            exact away h first reach
          have := M.subsingleton_choice_of_not_active later.trace passive
          have only (law : PMF (M.Choice player (M.infoOf player later.trace))) :=
            eq_pure_of_subsingleton law law.support_nonempty.some
          rw [only (changed player _), only (profile player _)]
          exact congrArg PMF.pure (Subsingleton.elim _ _)
        · simp only [changed, Profile.update_of_ne _ _ deviator]
      · exact ite_eq_right (c := E.HistoryReaches root later) below) root start final
  rw [inside] at law
  exact law

/-- The gain of a deviation in a subgame is the sum of its gains at the first decisions. -/
private theorem subgame_gain [Fintype E.History] (certificate : E.WellFoundedHistories)
    (profile : ∀ i, M.BehavioralPolicy i) (deviation : M.BehavioralPolicy who)
    (payoff : E.History → ℝ) [DecidablePred (IsFirstDecision root who)] :
    let changed := Profile.update (sig := M.behavioralSignature) profile who deviation
    let value := fun policies h =>
      expect (M.runBehavioralTerminalFrom certificate policies h) payoff
    value changed root - value profile root =
      ∑ h with IsFirstDecision root who h,
        (E.coneMass certificate (M.randomizedChooser profile) h root).toReal *
          (value changed h - value profile h) := by
  intro changed value
  let mass (h : E.History) := E.coneMass certificate (M.randomizedChooser profile) h root
  have finite (h) : mass h ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    change (E.randomizedBackwardLaw certificate _ root).toOuterMeasure _ ≤ 1
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun final => Set.indicator_le_self _ _ final).trans (PMF.tsum_coe _).le
  have pointwise (final : E.History) :
      (M.runBehavioralTerminalFrom certificate changed root final).toReal +
          ∑ h with IsFirstDecision root who h, (mass h).toReal *
            (M.runBehavioralTerminalFrom certificate profile h final).toReal =
        (M.runBehavioralTerminalFrom certificate profile root final).toReal +
          ∑ h with IsFirstDecision root who h, (mass h).toReal *
            (M.runBehavioralTerminalFrom certificate changed h final).toReal := by
    have law := subgame_decomposition (root := root) certificate profile deviation final
    have restrict (f : E.History → ℝ≥0∞) : ∑' h : {h // IsFirstDecision root who h}, f h =
        ∑ h with IsFirstDecision root who h, f h := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype _ (fun h => by simp) f).symm
    dsimp only at law
    rw [restrict (fun h => mass h * M.runBehavioralTerminalFrom certificate profile h final),
      restrict (fun h => mass h * M.runBehavioralTerminalFrom certificate changed h final)] at law
    have product (p : ∀ i, M.BehavioralPolicy i) (h : E.History) :
        mass h * M.runBehavioralTerminalFrom certificate p h final ≠ ⊤ :=
      ENNReal.mul_ne_top (finite h) (PMF.apply_ne_top _ _)
    have real := congrArg ENNReal.toReal law
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun h _ => product _ h),
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun h _ => product _ h),
      ENNReal.toReal_sum fun h _ => product _ h, ENNReal.toReal_sum fun h _ => product _ h,
      Finset.sum_congr rfl fun h _ => ENNReal.toReal_mul,
      Finset.sum_congr rfl fun h _ => ENNReal.toReal_mul] at real
  have average (p : ∀ i, M.BehavioralPolicy i) :
      ∑ h with IsFirstDecision root who h, (mass h).toReal * value p h =
        ∑ final, (∑ h with IsFirstDecision root who h, (mass h).toReal *
          (M.runBehavioralTerminalFrom certificate p h final).toReal) * payoff final := by
    simp only [value, expect_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [mul_sub, Finset.sum_sub_distrib]
  change _ = ∑ h with IsFirstDecision root who h, (mass h).toReal * value changed h -
    ∑ h with IsFirstDecision root who h, (mass h).toReal * value profile h
  rw [average, average, sub_eq_sub_iff_add_eq_add]
  simp only [value, expect_eq_sum, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun final _ => ?_
  rw [pointwise final, add_comm]

variable [Finite E.History]

/-- No deviation gains anything on average over the beliefs at an information set. -/
private theorem believed_gain_nonpos (a : M.BehavioralAssessment)
    (certificate : E.WellFoundedHistories) (payoff : ι → E.History → ℝ)
    (rational : a.IsSequentiallyRational certificate payoff) (site : M.InformationSite who)
    (deviation : M.BehavioralPolicy who) :
    expect (a.belief who site) (fun h =>
      expect (M.runBehavioralTerminalFrom certificate
          (Profile.update (sig := M.behavioralSignature) a.strategy who deviation) h.1)
          (payoff who) -
        expect (M.runBehavioralTerminalFrom certificate a.strategy h.1) (payoff who)) ≤ 0 := by
  have optimal := (Context.isLocallyOptimal_iff_of_integrable
    (payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)).mp
      (rational who site) deviation (Set.mem_univ _)
  rw [BehavioralAssessment.continuationContext_value,
    BehavioralAssessment.continuationContext_value, Profile.update_eq_self,
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _),
    expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)] at optimal
  rw [expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)]
  exact sub_nonpos.mpr optimal

/-- **A sequential equilibrium is optimal in every subgame.** The root of the subgame may have
probability zero. -/
theorem BehavioralAssessment.deviation_from_subgame_le (a : M.BehavioralAssessment)
    (remembers : M.DecisionRecall) (certificate : E.WellFoundedHistories)
    (payoff : ι → E.History → ℝ)
    (equilibrium : a.IsSequentialEquilibrium remembers.decisionInformationAntichain certificate
      payoff)
    (live : ∀ who (site : M.InformationSite who), site.AllNonterminal)
    (subgame : M.IsSubgameRoot root) (who : ι) (deviation : M.BehavioralPolicy who) :
    expect (M.runBehavioralTerminalFrom certificate
        (Profile.update (sig := M.behavioralSignature) a.strategy who deviation) root)
        (payoff who) ≤
      expect (M.runBehavioralTerminalFrom certificate a.strategy root) (payoff who) := by
  classical
  have := Fintype.ofFinite E.History
  let changed := Profile.update (sig := M.behavioralSignature) a.strategy who deviation
  let gain (h : E.History) :=
    expect (M.runBehavioralTerminalFrom certificate changed h) (payoff who) -
      expect (M.runBehavioralTerminalFrom certificate a.strategy h) (payoff who)
  let mass (h : E.History) :=
    (E.coneMass certificate (M.randomizedChooser a.strategy) h root).toReal
  have total := subgame_gain (root := root) certificate a.strategy deviation (payoff who)
  change gain root = ∑ h with IsFirstDecision root who h, mass h * gain h at total
  suffices ∑ h with IsFirstDecision root who h, mass h * gain h ≤ 0 by
    exact sub_nonpos.mp (total.trans_le this)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : E.History => M.infoOf who h.trace)
    (t := (Finset.univ.filter (IsFirstDecision root who)).image fun h => M.infoOf who h.trace)
    (fun h member => Finset.mem_image_of_mem _ member)]
  refine Finset.sum_nonpos fun info member => ?_
  obtain ⟨witness, first, rfl⟩ := Finset.mem_image.mp member
  replace first := (Finset.mem_filter.mp first).2
  obtain ⟨site, here⟩ := M.exists_informationSite_of_active who witness first.2.1 first.2.2.1
  have all (k : M.InformationHistory who site.1) : IsFirstDecision root who k.1 :=
    firstDecision_of_info subgame remembers (live who site) ⟨witness, here.symm⟩ k first
  have fiber : ∑ h ∈ Finset.univ.filter (IsFirstDecision root who) with
      M.infoOf who h.trace = M.infoOf who witness.trace, mass h * gain h =
        ∑ k : M.InformationHistory who site.1, mass k.1 * gain k.1 := by
    refine Finset.sum_subtype _ (fun h => ?_) _
    rw [Finset.mem_filter, Finset.mem_filter, ← here]
    simp only [Finset.mem_univ, true_and]
    exact ⟨And.right, fun reached => ⟨all ⟨h, reached⟩, reached⟩⟩
  rw [fiber]
  have odds (h k : M.InformationHistory who site.1) :
      (a.belief who site k).toReal * mass h.1 = (a.belief who site h).toReal * mass k.1 := by
    have ratio := M.belief_mul_reach_from_common_ancestor
      a remembers.decisionInformationAntichain
      equilibrium.2 who site root (fun j => (all j).1) h k
    rw [← coneMass_eq_run certificate a.strategy h.1 (all h).1,
      ← coneMass_eq_run certificate a.strategy k.1 (all k).1] at ratio
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal ratio
  exact weighted_gain_nonpos (a.belief who site) (fun k => mass k.1) (fun k => gain k.1)
    (fun _ => ENNReal.toReal_nonneg) odds
    (believed_gain_nonpos a certificate payoff equilibrium.1 site deviation)

/-- **A sequential equilibrium is subgame perfect.** -/
theorem BehavioralAssessment.isBehavioralSubgamePerfect (a : M.BehavioralAssessment)
    (remembers : M.DecisionRecall) {bound : ℕ} (bounded : E.BoundedHorizon bound)
    (payoff : ι → E.History → ℝ)
    (equilibrium : a.IsSequentialEquilibrium remembers.decisionInformationAntichain
      bounded.wellFoundedHistories payoff)
    (live : ∀ who (site : M.InformationSite who), site.AllNonterminal) :
    M.IsBehavioralSubgamePerfect bounded a.strategy fun h who => payoff who h := by
  intro start subgame
  refine (isNash_iff_isεNash_zero _ _).mpr ?_
  have : Finite M.behavioralSignature.Outcome := inferInstanceAs (Finite E.History)
  refine (isεNash_iff_expect_le_of_finite _).mpr fun who deviation => ?_
  have best := a.deviation_from_subgame_le remembers bounded.wellFoundedHistories payoff
    equilibrium live subgame who deviation
  rw [M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ bounded,
    M.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ bounded] at best
  exact best.trans (add_zero _).ge

end GameTheory.Protocol.InformationModel
