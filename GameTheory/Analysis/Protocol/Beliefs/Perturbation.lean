module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Beliefs.Bayes

@[expose] public section

/-! # Common fully mixed perturbations of behavioral profiles

Mix any prescribed profile with one fully mixed reference profile. A positive
weight supplies every legal choice, and weights tending to zero recover every
prescribed strategy coordinate. Bayes normalization then supplies the beliefs
of each approximant. In finite protocols, `ConsistencyCompletion` extracts a
common subsequence with convergent beliefs. Strategy convergence alone does
not determine posteriors at off-path information sets or their incentives.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability Filter

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E}

/-- Mix each action law with the corresponding law of a reference assessment. -/
def BehavioralAssessment.perturb (reference : M.BehavioralAssessment)
    (profile : ∀ who, M.BehavioralPolicy who) (weight : ℝ)
    (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1) : M.BehavioralAssessment :=
  BehavioralAssessment.ofStrategy fun who info =>
    mix weight nonnegative atMostOne (reference.strategy who info) (profile who info)

theorem BehavioralAssessment.perturb_fullyMixed (reference : M.BehavioralAssessment)
    (mixed : reference.IsFullyMixed) (profile : ∀ who, M.BehavioralPolicy who) (weight : ℝ)
    (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1) (positive : 0 < weight) :
    (reference.perturb profile weight nonnegative atMostOne).IsFullyMixed := by
  intro who site choice
  exact mem_support_mix_left weight nonnegative atMostOne positive
    (mixed who site choice)

theorem BehavioralAssessment.perturb_strategy_converges (reference : M.BehavioralAssessment)
    (profile : ∀ who, M.BehavioralPolicy who) (weight : Nat → ℝ)
    (nonnegative : ∀ n, 0 ≤ weight n) (atMostOne : ∀ n, weight n ≤ 1)
    (vanishes : Tendsto weight atTop (nhds 0)) (who : ι) (info : M.InfoState who) :
    PMFConvergesPointwise
      (fun n => (reference.perturb profile (weight n) (nonnegative n)
        (atMostOne n)).strategy who info) (profile who info) := by
  exact pmfConvergesPointwise_mix_zero weight nonnegative atMostOne vanishes
    (reference.strategy who info) (profile who info)

end GameTheory.Protocol.InformationModel
