module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.IncentiveCone
public import GameTheory.Math.Probability.StatisticalDistance
public import GameTheory.Math.Probability.ExpectationAtoms
public import GameTheory.Math.Probability.ExpectationBind

@[expose] public section

/-! # Incentive effects of revealing an additional signal

The continuation law may depend on the signal whether or not the decision
maker sees it. Revealing the signal changes the available alternatives from
constant decisions to signal-dependent decisions. Changing the decision only
on one signal scales its conditional incentive comparison by the probability
of that signal. This identifies exactly when the extra signal creates a new
profitable decision for the prescribed action. Belief consistency in an
enclosing game is a separate condition.
-/

noncomputable section

namespace GameTheory.IncentiveComparison

open Math.Probability

variable {Signal Action Outcome : Type*}

/-- Compare a prescribed decision to one that can depend on the observed signal.
The kernel can be a terminal continuation law conditional on that signal. -/
def signalComparison (signals : PMF Signal) (law : Signal → Action → PMF Outcome)
    (prescribed : Action) (alternative : Signal → Action) : IncentiveComparison Outcome :=
  ⟨signals.bind (fun signal => law signal prescribed),
    signals.bind (fun signal => law signal (alternative signal))⟩

section FiniteOutcome

variable [Finite Outcome]
  (signals : PMF Signal) (law : Signal → Action → PMF Outcome) (prescribed : Action)

/-- A one-signal policy switch earns the conditional gain times the signal's
probability. This identity requires no bound on how rare the signal may be. -/
theorem signalComparison_update_gain [DecidableEq Signal] (utility : Outcome → ℝ)
    (signal : Signal) (action : Action) :
    let comparison := signalComparison signals law prescribed
      (fun seen => if signal = seen then action else prescribed)
    expect comparison.alternative utility - expect comparison.prescribed utility =
      (signals signal).toReal *
        (expect (law signal action) utility - expect (law signal prescribed) utility) := by
  let alternative := fun seen => if signal = seen then action else prescribed
  change expect (signals.bind (fun seen => law seen (alternative seen))) utility -
    expect (signals.bind (fun seen => law seen prescribed)) utility = _
  rw [expect_bind_of_finite, expect_bind_of_finite, ← expect_sub
    (payoffIntegrable_bind_conditionalExpectation signals _ _ (payoffIntegrable_of_finite _ _))
    (payoffIntegrable_bind_conditionalExpectation signals _ _ (payoffIntegrable_of_finite _ _))]
  rw [← expect_ite_eq signals signal]
  apply congrArg (expect signals)
  funext seen
  by_cases same : signal = seen
  · subst seen
    simp [alternative]
  · simp [alternative, same]

/-- Conditional optimality on the support is equivalent to optimality before
observing the signal against all signal-dependent alternatives. -/
theorem all_signalComparisons_hold_iff (utility : Outcome → ℝ) :
    (∀ alternative, (signalComparison signals law prescribed alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, ∀ action,
        (IncentiveComparison.mk (law signal prescribed) (law signal action)).Holds utility := by
  classical
  let _ : Fintype Outcome := Fintype.ofFinite _
  simp only [holds_iff, signalComparison]
  constructor
  · intro optimal signal supported action
    by_contra! profitable
    let alternative := fun seen => if signal = seen then action else prescribed
    have gain := signalComparison_update_gain signals law prescribed utility signal action
    have positive := ENNReal.toReal_pos ((signals.mem_support_iff signal).mp supported)
      (signals.apply_ne_top signal)
    have improves := mul_pos positive (sub_pos.mpr profitable)
    change expect (signals.bind (fun seen => law seen (alternative seen))) utility -
      expect (signals.bind (fun seen => law seen prescribed)) utility = _ at gain
    linarith [optimal alternative]
  · intro optimal alternative
    exact expect_bind_mono_on_support signals _ _ utility
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
      (fun signal supported => optimal signal supported (alternative signal))

/-- Pure conditional alternatives suffice even when the prescribed decision
and every signal-dependent alternative may randomize. -/
theorem all_randomizedSignalComparisons_hold_iff (prescribedLaw : PMF Action)
    (utility : Outcome → ℝ) :
    (∀ alternative, (signalComparison signals (fun signal decision =>
      decision.bind (law signal)) prescribedLaw alternative).Holds utility) ↔
      ∀ signal ∈ signals.support, ∀ action,
        (IncentiveComparison.mk (prescribedLaw.bind (law signal)) (law signal action)).Holds
          utility := by
  let _ : Fintype Outcome := Fintype.ofFinite _
  rw [all_signalComparisons_hold_iff]
  simp only [holds_iff]
  constructor
  · intro optimal signal supported action
    simpa only [PMF.pure_bind] using optimal signal supported (PMF.pure action)
  · intro optimal signal supported decision
    exact expect_bind_le_of_forall_on_support decision (law signal) utility
      (payoffIntegrable_of_finite _ _) _ (fun action _ => optimal signal supported action)

end FiniteOutcome

end GameTheory.IncentiveComparison
