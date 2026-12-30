module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.CounterfactualRegret
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! # Consistency under a policy change that preserves reach probabilities

Start from a fully mixed assessment. If one player's policy cannot affect the
probability of reaching any decision history, the reference strategy's Bayes
beliefs remain sequentially consistent after replacing that policy. The proof
mixes the new policy with the reference policy at every information value.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol Filter

variable {ι : Type} [DecidableEq ι]
  {E : ExecutionProtocol ι} [E.FiniteMovers] {M : InformationModel E}

section Consistency

/-- When one player's policy cannot affect any decision-history reach
weight, replacing it preserves the reference Bayes beliefs. One common
fully mixed sequence witnesses consistency of the replaced profile. -/
theorem consistent_update_of_reach_invariant
    (reference : M.BehavioralAssessment) (mixed : reference.IsFullyMixed)
    (antichain : M.DecisionInformationAntichain) (who : ι)
    (reach : ∀ (alternative : M.BehavioralPolicy who) (player : ι)
      (site : M.InformationSite player) (history : M.InformationHistory player site.1),
      M.historyReachWeight
        (Profile.update (sig := M.behavioralSignature) reference.strategy who alternative)
          history.1 = M.historyReachWeight reference.strategy history.1)
    (policy : M.BehavioralPolicy who) :
    (⟨Profile.update (sig := M.behavioralSignature) reference.strategy who policy,
      (InformationModel.bayesAssessment _ reference.strategy mixed antichain).belief⟩ :
        M.BehavioralAssessment).IsSequentiallyConsistent antichain := by
  classical
  let weight (n : Nat) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : Nat) : 0 < weight n := by dsimp [weight]; positivity
  have atMostOne (n : Nat) : weight n ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have vanishes : Tendsto weight atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let response (n : Nat) : M.BehavioralPolicy who := fun info =>
    mix (weight n) (positive n).le (atMostOne n)
      (reference.strategy who info) (policy info)
  let sequence (n : Nat) : M.BehavioralAssessment :=
    ⟨Profile.update (sig := M.behavioralSignature) reference.strategy who (response n),
      (InformationModel.bayesAssessment _ reference.strategy mixed antichain).belief⟩
  refine ⟨sequence, ?_, ?_⟩
  · intro n
    constructor
    · intro player site choice
      by_cases own : player = who
      · subst player
        change choice ∈ (Profile.update (sig := M.behavioralSignature)
          reference.strategy who (response n) who site.1).support
        rw [Profile.update_same]
        exact mem_support_mix_left _ _ _ (positive n) (mixed who site choice)
      · change choice ∈ (Profile.update (sig := M.behavioralSignature)
          reference.strategy who (response n) player site.1).support
        rw [Profile.update_of_ne _ _ own]
        exact mixed player site choice
    · intro player site _ history
      have mass : M.informationMass (sequence n).strategy player site =
          M.informationMass reference.strategy player site := by
        unfold informationMass
        exact tsum_congr fun next => reach (response n) player site next
      rw [mass]
      have massPos := M.informationMass_pos_of_fullSupport reference.strategy mixed player site
      refine (M.bayesBelief_apply reference.strategy player site (antichain player site)
        massPos history).trans ?_
      exact congrArg (fun value => value / M.informationMass reference.strategy player site)
        (reach (response n) player site history).symm
  · constructor
    · intro player site
      by_cases own : player = who
      · subst player
        change PMFConvergesPointwise
          (fun n => Profile.update (sig := M.behavioralSignature)
            reference.strategy who (response n) who site.1)
          (Profile.update (sig := M.behavioralSignature)
            reference.strategy who policy who site.1)
        simpa only [Profile.update_same] using
          pmfConvergesPointwise_mix_zero weight (fun n => (positive n).le) atMostOne
            vanishes (reference.strategy who site.1) (policy site.1)
      · change PMFConvergesPointwise
          (fun n => Profile.update (sig := M.behavioralSignature)
            reference.strategy who (response n) player site.1)
          (Profile.update (sig := M.behavioralSignature)
            reference.strategy who policy player site.1)
        simp only [Profile.update_of_ne _ _ own]
        exact pmfConvergesPointwise_const _
    · intro player site
      exact pmfConvergesPointwise_const _

end Consistency

end GameTheory.Protocol.InformationModel
