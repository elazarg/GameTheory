module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Core.Equilibrium
public import GameTheory.Math.Probability.ExpectationBind
public import GameTheory.Analysis.SignalRefinement
public import GameTheory.Math.Probability.Uniform
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

open GameTheory.Math.Probability

/-! # The same exogenous law with different decision information

A player guesses a fair bit. Before observing it, every randomized decision
pays one half. After observing it, a legal decision kernel achieves one.
The exogenous bit law agrees for every legal policy in both presentations.
This is a decision-information boundary, not an SE preservation obstruction.
-/

noncomputable section

namespace GameTheory.Tests.InformationTiming

open GameTheory GameTheory.Math.Probability

def fair : PMF Bool := uniformLaw Bool

def reward (outcome : Bool × Bool) : ℝ := if outcome.1 = outcome.2 then 1 else 0

def hiddenDistribution (choice : PMF Bool) : PMF (Bool × Bool) :=
  choice.bind fun action => fair.map fun bit => (bit, action)

def revealedDistribution (policy : Bool → PMF Bool) : PMF (Bool × Bool) :=
  fair.bind fun bit => (policy bit).map fun action => (bit, action)

/-- The hidden decision permits arbitrary randomization, independent of the bit. -/
abbrev hiddenForm : GameForm Unit where
  sig := { Strategy := fun _ => PMF Bool, Outcome := Bool × Bool }
  play profile := hiddenDistribution (profile ())

/-- The revealed decision permits every randomized kernel of the observed bit. -/
def revealedForm : GameForm Unit where
  sig := { Strategy := fun _ => Bool → PMF Bool, Outcome := Bool × Bool }
  play profile := revealedDistribution (profile ())

theorem hidden_bit_distribution (choice : PMF Bool) : (hiddenDistribution choice).map Prod.fst =
    fair := by
  simp only [hiddenDistribution, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [PMF.bind_const]
  change fair.map id = fair
  exact PMF.map_id fair

theorem revealed_bit_distribution (policy : Bool → PMF Bool) :
    (revealedDistribution policy).map Prod.fst = fair := by
  simp only [revealedDistribution, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (fair.bind fun bit => (policy bit).map (Function.const Bool bit)) = fair
  simp only [PMF.map_const, PMF.bind_pure]

private theorem fixed_guess_value (action : Bool) :
    expect fair (fun bit => reward (bit, action)) = 1 / 2 := by
  rw [expect_eq_sum]
  cases action <;> norm_num [fair, reward, Fintype.sum_bool,
    toReal_uniformDistribution_apply]

/-- Even randomized hidden policies cannot improve on guessing. -/
theorem hidden_value (profile : Profile hiddenForm.sig) :
    expect (hiddenForm.play profile) reward = 1 / 2 := by
  change expect (hiddenDistribution (profile ())) reward = _
  rw [hiddenDistribution, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  simp only [expect_map, Function.comp_def, fixed_guess_value, expect_constant]

/-- Revealing the bit before the decision admits a policy with value one. -/
theorem revealed_value : expect (revealedForm.play (fun _ => PMF.pure)) reward = 1 := by
  change expect (revealedDistribution PMF.pure) reward = _
  rw [revealedDistribution, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  simp only [PMF.pure_map, expect_pure, reward, ↓reduceIte, expect_constant]

theorem revealed_value_le_one (profile : Profile revealedForm.sig) :
    expect (revealedForm.play profile) reward ≤ 1 := by
  change expect (revealedDistribution (profile ())) reward ≤ 1
  apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
  intro outcome _
  unfold reward
  split <;> norm_num

def guessLaw (bit action : Bool) : PMF (Bool × Bool) := PMF.pure (bit, action)

/-- The fair signal creates a profitable conditional guess, although every
constant alternative ties. -/
theorem reveal_breaks_guessing_optimality :
    (∀ action, (IncentiveComparison.signalComparison fair guessLaw false
      (fun _ => action)).Holds reward) ∧
    ¬ (∀ policy, (IncentiveComparison.signalComparison fair guessLaw false policy).Holds
      reward) := by
  constructor
  · intro action
    rw [IncentiveComparison.holds_iff]
    simp only [IncentiveComparison.signalComparison, expect_bind_of_finite, guessLaw,
      expect_pure, fixed_guess_value, le_rfl]
  · intro optimal
    have supported : true ∈ fair.support := by simp [fair]
    have conditional := (IncentiveComparison.all_signalComparisons_hold_iff
      fair guessLaw false reward).mp optimal true supported true
    rw [IncentiveComparison.holds_iff] at conditional
    norm_num [guessLaw, reward, expect_pure] at conditional

/-- The very same signal creates no incentive when only the state, and no
remaining response to it, affects the payoff. -/
theorem reveal_preserves_state_payoff (utility : Bool → ℝ) (policy : Bool → Bool) :
    (IncentiveComparison.signalComparison fair guessLaw false policy).Holds
      (utility ∘ Prod.fst) := by
  apply (IncentiveComparison.all_signalComparisons_hold_iff fair guessLaw false
    (utility ∘ Prod.fst)).mpr _ policy
  intro bit _ action
  rw [IncentiveComparison.holds_iff]
  simp [guessLaw, expect_pure]

/-- The hidden bit selects whether an envelope is sent at tick zero or one.
It becomes visible one tick after it is sent. -/
def visibleAt (clock : Nat) (early : Bool) : Bool :=
  decide ((if early then 0 else 1) + 1 ≤ clock)

def timedGuess (clock : Nat) (policy : Bool → Bool) : PMF (Bool × Bool) :=
  revealedDistribution fun early => PMF.pure (policy (visibleAt clock early))

/-- The age rule changes guessing incentives only between the two delivery
times. The same guessing policy that is perfect at that tick gets only one
half when neither envelope would be visible or when both would be. -/
theorem timed_guessing (policy : Bool → Bool) (clock : Nat) (outside : clock ≠ 1) :
    expect (timedGuess clock policy) reward = 1 / 2 := by
  have constant (early : Bool) : visibleAt clock early = visibleAt clock false := by
    cases early
    · rfl
    · change decide (1 ≤ clock) = decide (2 ≤ clock)
      rw [decide_eq_decide]
      omega
  unfold timedGuess revealedDistribution
  simp only [constant, PMF.pure_map, expect_bind_of_finite, expect_pure, fixed_guess_value]

theorem timed_guessing_between_deliveries : expect (timedGuess 1 id) reward = 1 := by
  have visible : visibleAt 1 = id := by
    funext early
    cases early <;> decide
  simpa only [timedGuess, visible, id_eq, revealedForm] using revealed_value

/-- If the payoff has already been determined by the state, the same
packet-age signal is harmless for every payoff and at every clock value. -/
theorem timed_state_payoff (utility : Bool → ℝ) (clock : Nat) (policy : Bool → Bool) :
    expect (timedGuess clock policy) (utility ∘ Prod.fst) = expect fair utility := by
  rw [← expect_map, timedGuess, revealed_bit_distribution]

end GameTheory.Tests.InformationTiming
