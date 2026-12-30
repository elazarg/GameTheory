module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.SequentialPerturbation
public import GameTheory.Analysis.Protocol.Enforcement.LocalizedEnforcement
public import GameTheory.Math.Probability.MonitoredPenalty

@[expose] public section

/-! # Sequential equilibrium under a terminal audit

A fixed audit observes a terminal transcript and samples a vector of collected
charges. The audit is a rule for settlement, with no intervening player decision
or strategic reporting player. Its verdicts may be correlated across players.

The enforcement theorem already derives incentive comparisons from payoff
bounds and conditional collection. This module instantiates that theorem with
an observation-based audit and preserves the actual randomized settlement law.
Audit completeness, attribution, and collection are backend obligations; they
are not consequences of the audit's implementation language.
-/

noncomputable section

namespace GameTheory.Enforcement.TerminalAudit

open Math.Probability

variable {Player Outcome Observation : Type}

/-- Probability that this player's charge is actually collected. An alarm
that cannot be collected must instead return `false` in this verdict. -/
def charge (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (outcome : Outcome) (who : Player) : ℝ :=
  (((audit (observe outcome)).map (fun verdict => verdict who)) true).toReal

theorem charge_mem_Icc (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (outcome : Outcome) (who : Player) :
    charge observe audit outcome who ∈ Set.Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_toReal_apply_le_one _ _⟩

/-- A collection probability is bounded, hence integrable under every law. -/
theorem payoffIntegrable_charge (law : PMF Outcome) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (who : Player) :
    PayoffIntegrable law (fun outcome => charge observe audit outcome who) :=
  payoffIntegrable_of_bounded _ _ (C := 1) fun outcome => by
    rw [abs_of_nonneg (charge_mem_Icc observe audit outcome who).1]
    exact (charge_mem_Icc observe audit outcome who).2

/-- The joint realized payoff vector. -/
def settlement (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (outcome : Outcome) : PMF (Player → ℝ) :=
  (audit (observe outcome)).map (fun verdict who =>
    base outcome who - if verdict who then deposit who else 0)

/-- Expected terminal utility; all audit randomness occurs after strategic play. -/
def utility (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (outcome : Outcome) (who : Player) : ℝ :=
  base outcome who - charge observe audit outcome who * deposit who

/-- The audit adds at most the absolute deposit to an actual base-payoff bound. -/
theorem utility_abs_le
    (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (outcome : Outcome) (who : Player) {bound : ℝ}
    (bounded : |base outcome who| ≤ bound) :
    |utility base observe audit deposit outcome who| ≤ bound + |deposit who| := by
  have collected := charge_mem_Icc observe audit outcome who
  calc
    |utility base observe audit deposit outcome who| ≤
        |base outcome who| + |charge observe audit outcome who * deposit who| :=
      by simpa only [utility, sub_zero, zero_sub, abs_neg] using
        abs_sub_le (base outcome who) 0 (charge observe audit outcome who * deposit who)
    _ = |base outcome who| + charge observe audit outcome who * |deposit who| := by
      rw [abs_mul, abs_of_nonneg collected.1]
    _ ≤ bound + |deposit who| := by
      have charged := mul_le_mul_of_nonneg_right collected.2 (abs_nonneg (deposit who))
      linarith [bounded]

theorem settlement_expect (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (outcome : Outcome) (who : Player) :
    expect (settlement base observe audit deposit outcome) (fun payoffs => payoffs who) =
      utility base observe audit deposit outcome who := by
  have reduced := congrFun (monitoredPayoff_eq (fun result => base result who) observe
    (fun observed => (audit observed).map (fun verdict => verdict who)) (deposit who)) outcome
  rw [monitoredPayoff_eq_expect_map] at reduced
  simpa only [PMF.map_comp, Function.comp_def, expect_map, id_eq, settlement, utility, charge]
    using reduced

/-- Expected collection is the actual audit's marginal collection probability.
No independence between the transcript, audit verdicts, or players is assumed. -/
theorem collection_probability (law : PMF Outcome) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (who : Player) :
    ((((law.map observe).bind audit).map (fun verdict => verdict who)) true).toReal =
      expect law (fun outcome => charge observe audit outcome who) := by
  rw [PMF.map_bind, toReal_bind_apply, expect_map]
  rfl

/-- Zero collection probability for every player means the joint settlement
law is exactly the original payoff vector, not merely equal in expectation. -/
theorem settlement_clean (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (outcome : Outcome) (clean : ∀ who, charge observe audit outcome who = 0) :
    settlement base observe audit deposit outcome = PMF.pure (base outcome) := by
  have quiet (verdict : Player → Bool) (supported : verdict ∈ (audit (observe outcome)).support)
      (who : Player) : verdict who = false := by
    cases selected : verdict who with
    | false => rfl
    | true =>
        have possible : true ∈
            ((audit (observe outcome)).map (fun result => result who)).support := by
          rw [PMF.support_map]
          exact ⟨verdict, supported, selected⟩
        have positive := pmf_toReal_pos_iff.mpr possible
        change 0 < charge observe audit outcome who at positive
        rw [clean who] at positive
        exact (lt_irrefl 0 positive).elim
  calc
    _ = (audit (observe outcome)).map (fun _ => base outcome) := by
      apply map_congr_on_support _
      intro verdict supported
      funext who
      simp only [quiet verdict supported who, Bool.false_eq_true, ite_false, sub_zero]
    _ = _ := by simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]

/-- A state-law projection preserving base utility and the audit's observation
transports zero collection and the full realized settlement law. The projection
may forget private representations; no independence of audit verdicts, players
or represented states is required. -/
theorem settlement_transport_of_normalized_distribution
    (source target : PMF Outcome) (normalize : Outcome → Outcome)
    (law : target.map normalize = source)
    (base : Outcome → Player → ℝ) (observe : Outcome → Observation)
    (audit : Observation → PMF (Player → Bool)) (deposit : Player → ℝ)
    (baseInvariant : ∀ outcome, base (normalize outcome) = base outcome)
    (observationInvariant : ∀ outcome, observe (normalize outcome) = observe outcome)
    (clean : ∀ outcome ∈ source.support, ∀ who, charge observe audit outcome who = 0) :
    (∀ outcome ∈ target.support, ∀ who, charge observe audit outcome who = 0) ∧
      target.bind (fun outcome => (settlement base observe audit deposit outcome).map
          fun payoffs => (normalize outcome, payoffs)) =
        source.map (fun outcome => (outcome, base outcome)) := by
  have targetClean (outcome : Outcome) (supported : outcome ∈ target.support) (who : Player) :
      charge observe audit outcome who = 0 := by
    have projected : normalize outcome ∈ source.support := by
      rw [← law, PMF.support_map]
      exact ⟨outcome, supported, rfl⟩
    have quiet := clean (normalize outcome) projected who
    simpa only [charge, observationInvariant] using quiet
  refine ⟨targetClean, ?_⟩
  calc
    _ = target.bind (fun outcome => PMF.pure (normalize outcome, base (normalize outcome))) := by
      apply bind_congr_on_support _
      intro outcome supported
      rw [settlement_clean base observe audit deposit outcome (targetClean outcome supported),
        PMF.pure_map, baseInvariant]
    _ = target.map (fun outcome => (normalize outcome, base (normalize outcome))) :=
      PMF.bind_pure_comp _ _
    _ = source.map (fun outcome => (outcome, base outcome)) := by
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun outcome => (outcome, base outcome)) law

end GameTheory.Enforcement.TerminalAudit

namespace GameTheory.Protocol.InformationModel.ActionRestriction

open GameTheory.Math.Probability ExecutionProtocol Enforcement.TerminalAudit

variable {Player Observation : Type} [Finite Player] [DecidableEq Player]
  {E T : ExecutionProtocol Player} {M : InformationModel E} {N : InformationModel T}
  [Finite T.History]
  [∀ who, DecidableEq (N.InfoState who)]
  (restriction : M.ActionRestriction N)

/-- A sound terminal audit with a uniform conditional collection guarantee
extends every restricted sequential equilibrium to the same audited target.
Funding compares the base payoffs of each pair of restricted and target
terminal histories.

Collection is required for every extra action at every retained hidden history,
against arbitrary later strategies. No compliance after a collected or sunk
penalty is assumed: the existing completion theorem solves those new sites.
The conclusion is forward preservation, not reflection of all target equilibria.
-/
theorem sequential_equilibrium_extends_of_terminal_audit
    (sourceAntichain : M.DecisionInformationAntichain)
    (sourceCertificate : E.WellFoundedHistories) (targetCertificate : T.WellFoundedHistories)
    (reference : N.BehavioralAssessment) (referenceMixed : reference.IsFullyMixed)
    (decisionRecall : N.DecisionRecall)
    (sourcePayoff : E.History → Player → ℝ) (base : T.History → Player → ℝ)
    (observe : T.History → Observation) (audit : Observation → PMF (Player → Bool))
    (matching : ∀ history who, base (restriction.history history) who = sourcePayoff history who)
    (sound : ∀ history who, charge observe audit (restriction.history history) who = 0)
    (detection deposit : Player → ℝ)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀ (compliant : E.TerminalHistory) (raw : T.TerminalHistory) who,
      base raw.1 who - sourcePayoff compliant.1 who ≤ detection who * deposit who)
    (collection : ∀ (profile : ∀ who, N.BehavioralPolicy who) who
      (site : M.InformationSite who)
      (action : N.Choice who (restriction.site who site).1),
      action ∉ Set.range (restriction.choice who site.1) →
      ∀ history : M.InformationHistory who site.1,
        detection who ≤ (((((N.runBehavioralTerminalFrom targetCertificate
          (Profile.update (sig := N.behavioralSignature) profile who
            ((profile who).commit (restriction.site who site).1 action))
          (restriction.history history.1)).map observe).bind audit).map
            (fun verdict => verdict who)) true).toReal)
    (source : M.BehavioralAssessment)
    (sourceEquilibrium : source.IsSequentialEquilibrium sourceAntichain sourceCertificate
      (fun who history => sourcePayoff history who)) :
    ∃ target : N.BehavioralAssessment,
      target.IsSequentialEquilibrium decisionRecall.decisionInformationAntichain
        targetCertificate (fun who history => utility base observe audit deposit history who) ∧
      restriction.ExtendsProfile source.strategy target.strategy ∧
      (∀ who site, target.belief who (restriction.site who site) =
        (source.belief who site).map (restriction.informationHistory who site)) ∧
      (M.runBehavioralTerminalFrom sourceCertificate source.strategy E.initHistory).map
          restriction.history =
        N.runBehavioralTerminalFrom targetCertificate target.strategy T.initHistory ∧
      (M.runBehavioralTerminalFrom sourceCertificate source.strategy E.initHistory).map
          (fun history => (restriction.history history, sourcePayoff history)) =
        (N.runBehavioralTerminalFrom targetCertificate target.strategy T.initHistory).bind
          (fun history =>
            (settlement base observe audit deposit history).map (fun payoffs => (history,
                payoffs))) ∧
      ∀ history ∈ (N.runBehavioralTerminalFrom targetCertificate target.strategy
          T.initHistory).support, ∀ who, charge observe audit history who = 0 := by
  classical
  let _ : Finite E.History := Finite.of_injective restriction.history
    restriction.history.injective
  let _ := Fintype.ofFinite E.TerminalHistory
  obtain ⟨terminal, _⟩ := M.terminalCone_nonempty sourceCertificate source.strategy
    E.initHistory
  have minimum (who : Player) := Finset.exists_min_image
    (Finset.univ : Finset E.TerminalHistory) (fun h => sourcePayoff h.1 who)
    ⟨terminal, Finset.mem_univ terminal⟩
  let least (who : Player) : E.TerminalHistory := (minimum who).choose
  let lower (who : Player) := sourcePayoff (least who).1 who
  let upper (who : Player) := lower who + detection who * deposit who
  have source_lower (history : E.TerminalHistory) (who : Player) :
      lower who ≤ sourcePayoff history.1 who :=
    (minimum who).choose_spec.2 history (Finset.mem_univ _)
  have target_upper (history : T.TerminalHistory) (who : Player) :
      base history.1 who ≤ upper who :=
    (sub_le_iff_le_add'.mp (sufficient (least who) history who))
  have collects : ∀ (profile : ∀ who, N.BehavioralPolicy who) who
      (site : M.InformationSite who)
      (action : N.Choice who (restriction.site who site).1),
      action ∉ Set.range (restriction.choice who site.1) →
      ∀ history : M.InformationHistory who site.1,
        detection who ≤ expect (N.runBehavioralTerminalFrom targetCertificate
          (Profile.update (sig := N.behavioralSignature) profile who
            ((profile who).commit (restriction.site who site).1 action))
          (restriction.history history.1))
            (fun final => charge observe audit final who) := by
    intro profile who site action extra history
    rw [← collection_probability]
    exact collection profile who site action extra history
  obtain ⟨target, equilibrium, agrees, beliefs, laws, _payoffs⟩ :=
    restriction.sequential_equilibrium_extends_of_local_collection sourceAntichain
      sourceCertificate targetCertificate reference referenceMixed decisionRecall
      (fun who history => sourcePayoff history who) (fun who history => base history who)
      (fun who history => charge observe audit history who) deposit
      (fun who history => by rw [sound, zero_mul, sub_zero]; exact matching history who)
      (fun _ _ _ => True) (fun who _ => lower who) (fun who _ => upper who)
      (fun who _ => detection who) deposit_nonnegative
      (fun who _ _ _ _ => (add_sub_cancel_right (lower who) _).le)
      (fun profile who site action _ _ start final supported => target_upper
        ⟨final, N.runBehavioralTerminalFrom_support_terminal targetCertificate
          (Profile.update (sig := N.behavioralSignature) profile who
            ((profile who).commit (restriction.site who site).1 action))
          (restriction.history start.1) final supported⟩ who)
      (fun profile who site action extra _ history =>
        collects profile who site action extra history)
      (fun sourceProfile _ _ who _ _ _ _ _ => ⟨sourceProfile who,
        fun history _ final supported => ⟨by
          rw [matching]
          exact source_lower
            ⟨final, M.runBehavioralTerminalFrom_support_terminal sourceCertificate _
              history.1 final supported⟩ who, sound final who⟩⟩)
      (fun _ _ _ _ _ _ _ excluded _ => (excluded trivial).elim)
      source sourceEquilibrium
  refine ⟨target, equilibrium, agrees, beliefs, laws, ?_, ?_⟩
  · rw [← laws, PMF.bind_map]
    calc
      _ = (M.runBehavioralTerminalFrom sourceCertificate source.strategy E.initHistory).bind
          (fun history => PMF.pure (restriction.history history, sourcePayoff history)) :=
        (PMF.bind_pure_comp _ _).symm
      _ = _ := by
        apply bind_congr_on_support _
        intro history _
        rw [Function.comp_apply, settlement_clean base observe audit deposit _ (sound history),
          PMF.pure_map]
        congr 1
        exact congrArg (fun payoffs => (restriction.history history, payoffs))
          (funext (matching history)).symm
  · intro history supported who
    rw [← laws, PMF.support_map] at supported
    obtain ⟨original, _, rfl⟩ := supported
    exact sound original who

end GameTheory.Protocol.InformationModel.ActionRestriction
