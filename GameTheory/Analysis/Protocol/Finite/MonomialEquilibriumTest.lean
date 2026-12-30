module

/-
# Monomial equilibrium certificates at an unreached decision

The player exits at the root. Reaching the later decision requires a tremble
toward entry, so its minimum history order must equal the positive order of
entry. Each assessment admits a monomial tremble. The pure deviation scores
distinguish rewarding from punishing there even though root play is identical.
-/

public import GameTheory.Analysis.Protocol.Finite.MonomialEquilibrium
public import GameTheory.Analysis.Protocol.SequentialOneShotTest

@[expose] public section

noncomputable section

namespace GameTheory.Tests.MonomialEquilibrium

open GameTheory.Protocol GameTheory.Protocol.InformationModel GameTheory.Math.Probability
open GameTheory.Tests.SubgameLocalization (observe utility utility_observe)
open GameTheory.Tests.SubgamePerfect GameTheory.Tests.InformationLocalization
open GameTheory.Tests.SequentialOneShot
open scoped Classical

/-- Read every chance weight from the arena itself. -/
def table : ChanceTable arena ℝ where
  players := [()]
  nodup := by simp
  complete _ := by simp
  chance state joint target := (arena.step state joint target).toReal

theorem represents : table.Represents id := fun _ _ _ => rfl

def enter : model.ActionCoordinate :=
  ⟨(), rootSite, some .enter, by simp [rootSite, SubgamePerfect.menu]⟩

abbrev Certificate (a : model.BehavioralAssessment) :=
  model.TrembleCertificate (fun h => model.reachFactors table.players table.chance h.trace) id
    (model.actionWeights a.strategy) (model.beliefWeights a)

def OptimalScores (a : model.BehavioralAssessment) (fuel : ℕ) : Prop :=
  ∀ i (s : model.InformationSite i) (c : model.Choice i s.1),
    model.continuationScore table id
        (model.pureChoiceWeights (model.actionWeights a.strategy) ⟨i, s, c⟩)
        (model.beliefWeights a) s fuel (sePayoff i) ≤
      model.continuationScore table id (model.actionWeights a.strategy)
        (model.beliefWeights a) s fuel (sePayoff i)

/-- Every certificate must assign positive order to entry. The off-path
decision has just one history, reached by exactly that action. -/
theorem entry_order {order weights minimum}
    (cert : Certificate rewardingAssessment order weights minimum) :
    0 < order enter ∧ minimum () decisionSite = order enter := by
  constructor
  · have different : enter.2.2 ≠ rewardingPolicy .root := by
      intro same
      cases congrArg Subtype.val same
    have unused : model.actionWeights rewardingAssessment.strategy enter = 0 :=
      (congrArg ENNReal.toReal (PMF.pure_apply_of_ne _ _ different)).trans ENNReal.toReal_zero
    apply Nat.pos_of_ne_zero
    intro zero
    have eq := cert.action_eq enter
    rw [ite_eq_left zero, unused] at eq
    exact (cert.positive enter).ne' eq
  · have path : trembleOrder order
        (model.reachFactors table.players table.chance decisionHistory.trace) = order enter := by
      change 0 + (order enter + 0) = order enter
      simp
    by_contra different
    apply (cert.mass_pos () decisionSite).ne'
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [eq_decisionHistory_of_mem h]
    exact ite_eq_right fun same => different (same.symm.trans path)

/-- The equilibrium supplies a common tremble and passes every pure deviation
test, including both choices at the unreached decision. -/
theorem rewarding_certified :
    ∃ fuel, 0 < fuel ∧ arena.BoundedHorizon fuel ∧ OptimalScores rewardingAssessment fuel ∧
      ∃ order weights minimum, Certificate rewardingAssessment order weights minimum ∧
        0 < order enter ∧ minimum () decisionSite = order enter := by
  obtain ⟨fuel, positive, bound⟩ := arena.exists_pos_boundedHorizon
  obtain ⟨⟨order, weights, minimum, cert⟩, scores⟩ :=
    (model.sequentialEquilibrium_iff_boundedCertificate table id represents rewardingAssessment
      decisionRecall arena_wellFoundedHistories bound sePayoff).mp
        rewardingAssessment_isSequentialEquilibrium
  exact ⟨fuel, positive, bound, scores, fun u => (order u).val, weights,
    fun i s => (minimum i s).val, cert, entry_order cert⟩

/-- Punishing off path still admits a common tremble. At every bounding
horizon, the pure score tests must reject this assessment. -/
theorem punishing_fails_scores {fuel : ℕ} (bound : arena.BoundedHorizon fuel) :
    (∃ order weights minimum, Certificate assessment order weights minimum) ∧
      ¬ OptimalScores assessment fuel := by
  let seq (n : ℕ) : model.BehavioralAssessment := BehavioralAssessment.ofStrategy fun i info =>
    mix (weight n) (weight_pos n).le (weight_lt_one n).le
      ((trembleAssessment 0).strategy i info) (assessment.strategy i info)
  have consistent : assessment.IsSequentiallyConsistent
      decisionRecall.decisionInformationAntichain := by
    refine ⟨seq, fun n => ⟨?_, bayes_ofStrategy _⟩, ?_, fun _ _ => pmfConvergesPointwise_const _⟩
    · exact fun i s c => mem_support_mix_left _ (weight_pos n).le (weight_lt_one n).le
        (weight_pos n) (trembleAssessment_fullyMixed 0 i s c)
    · exact fun i s => pmfConvergesPointwise_mix_zero weight (fun n => (weight_pos n).le)
        (fun n => (weight_lt_one n).le) weight_tendsto_zero _ _
  have cert := consistent.exists_trembleCertificate model
    (fun h => model.reachFactors table.players table.chance h.trace) id
    (fun p h => model.eval_reachFactors table.players table.nodup table.complete table.chance
      id represents p h.trace)
  refine ⟨cert, fun scores => decision_fails ?_⟩
  have equilibrium :=
    (model.sequentialEquilibrium_iff_monomialCertificate table id represents assessment
      decisionRecall arena_wellFoundedHistories bound sePayoff).mpr ⟨cert, scores⟩
  have observed : (fun i h => utility (observe h) i) = sePayoff := funext fun () => utility_observe
  apply (model.isSequentiallyRational_iff_holds arena_wellFoundedHistories observe
    assessment utility).mp _ () _
  rw [observed]
  exact equilibrium.1

end GameTheory.Tests.MonomialEquilibrium
