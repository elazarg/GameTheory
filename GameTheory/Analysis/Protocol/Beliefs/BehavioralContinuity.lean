module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.FiniteInformation
public import GameTheory.Protocol.Predraw
public import GameTheory.Protocol.DecisionPlan
public import GameTheory.Analysis.Protocol.BehavioralConvergence
public import GameTheory.Analysis.Protocol.BehavioralTerminalConvergence
public import GameTheory.Analysis.Protocol.CounterfactualReach
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheory.Math.Probability.Continuity

@[expose] public section

/-! # Continuity of finite behavioral continuation values

Convergence at decision sites suffices for pointwise convergence of every
finite-horizon run. If reachable menus and transitions also branch finitely,
the expectation of any fixed terminal payoff converges. Only the movers at
each state need be finite.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol Filter

variable {ι : Type*} {E : ExecutionProtocol ι} [E.FiniteMovers] {M : InformationModel E}

variable (M) in
/-- Convergence of behavioral laws at decision sites suffices for every
bounded continuation. The policies may vary arbitrarily at unused inputs. -/
theorem runBehavioralFrom_convergesPointwise_of_sites
    {sequence : ℕ → ∀ who, M.BehavioralPolicy who}
    {target : ∀ who, M.BehavioralPolicy who}
    (converges : ∀ who (site : M.InformationSite who),
      PMFConvergesPointwise (fun n => sequence n who site.1) (target who site.1))
    (fuel : ℕ) (history : E.History) :
    PMFConvergesPointwise (fun n => M.runBehavioralFrom (sequence n) fuel history)
      (M.runBehavioralFrom target fuel history) := by
  classical
  let extended (n : ℕ) (who : ι) :=
    (sequence n who).restrictToDecisions.extend (target who)
  have everywhere (who : ι) (info : M.InfoState who) :
      PMFConvergesPointwise (fun n => extended n who info) (target who info) := by
    by_cases decision : M.IsDecisionInfo who info
    · let site : M.InformationSite who := ⟨info, decision⟩
      change PMFConvergesPointwise (fun n => extended n who site.1) (target who site.1)
      simp only [extended, BehavioralDecisionPlan.extend_site]
      exact converges who site
    · have same (n : ℕ) : extended n who info = target who info :=
        dite_eq_right decision
      simpa only [same] using pmfConvergesPointwise_const (target who info)
  have law (n : ℕ) : M.runBehavioralFrom (extended n) fuel history =
      M.runBehavioralFrom (sequence n) fuel history :=
    runBehavioralFrom_extend_restrict (sequence n) target fuel history
  simpa only [law] using M.runBehavioralFrom_convergesPointwise everywhere fuel history

/-- Finite decision menus and finitely supported transitions give every
finite-horizon behavioral run a finite support. -/
theorem runBehavioralFrom_support_finite
    [∀ who (site : M.InformationSite who), Finite (M.Choice who site.1)]
    (transitions : E.FiniteTransitions)
    (profile : ∀ who, M.BehavioralPolicy who) (fuel : ℕ) (history : E.History) :
    (M.runBehavioralFrom profile fuel history).support.Finite :=
  M.runBehavioralFrom_support_finite_of_finite_branching profile fuel history
    (fun current running who => by
      have := M.finite_choice_of_nonterminal current running who
      exact Set.toFinite _) transitions

theorem runBehavioralFrom_expect_tendsto
    [∀ who (site : M.InformationSite who), Finite (M.Choice who site.1)]
    (transitions : E.FiniteTransitions)
    (sequence : ℕ → ∀ who, M.BehavioralPolicy who)
    (profile : ∀ who, M.BehavioralPolicy who)
    (converges : ∀ who (site : M.InformationSite who),
      PMFConvergesPointwise (fun n => sequence n who site.1) (profile who site.1))
    (payoff : E.History → ℝ) (fuel : ℕ) (history : E.History) :
    Tendsto (fun n => expect (M.runBehavioralFrom (sequence n) fuel history) payoff) atTop
      (nhds (expect (M.runBehavioralFrom profile fuel history) payoff)) := by
  induction fuel generalizing history with
  | zero => exact tendsto_const_nhds
  | succ fuel induction =>
      by_cases terminal : E.terminal history.state
      · simp only [M.runBehavioralFrom_of_terminal _ _ terminal]
        exact tendsto_const_nhds
      · have := M.finite_legalJoint history terminal
        let continuation (policies : ∀ who, M.BehavioralPolicy who)
            (draw : { joint : ∀ i, Option (E.Action i) // E.Legal history.state joint }) :
            PMF E.History :=
          (E.step history.state draw).bindOnSupport fun _ realized =>
            M.runBehavioralFrom policies fuel (history.extend draw.2 realized)
        have factor (policies : ∀ who, M.BehavioralPolicy who) :
            expect (M.runBehavioralFrom policies (fuel + 1) history) payoff =
              expect (M.behavioralJoint policies history.trace terminal)
                fun draw => expect (continuation policies draw) payoff := by
          have integrable := payoffIntegrable_of_finite_support _ payoff
            (runBehavioralFrom_support_finite transitions policies (fuel + 1) history)
          rw [M.runBehavioralFrom_succ_of_not_terminal _ fuel terminal] at integrable ⊢
          exact expect_bind_tower _ _ _ integrable
        simp_rw [factor]
        apply (M.behavioralJoint_convergesPointwise_of_sites converges
          history terminal).expect_varying_finite
        intro draw
        apply expect_bindOnSupport_tendsto_of_support_finite _ (transitions history terminal draw)
        · exact fun n _ _ => payoffIntegrable_of_finite_support _ _
            (runBehavioralFrom_support_finite transitions (sequence n) fuel _)
        · exact fun _ _ => payoffIntegrable_of_finite_support _ _
            (runBehavioralFrom_support_finite transitions profile fuel _)
        intro target realized
        exact induction _

end GameTheory.Protocol.InformationModel
