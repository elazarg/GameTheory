module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.EquilibriumPayoffLimit
public import GameTheory.Analysis.Protocol.ContinuationHorizon

@[expose] public section

/-! # Selecting equilibria with a vanishing fee

Give each player a condition on the plays, and let it pay a small fee after a play that violates the
condition. If the conditions hold in every play of every sequential equilibrium with a fee, then the
game without fees has a sequential equilibrium in which they hold as well
(`GameTheory.Protocol.InformationModel.exists_sequentialEquilibrium_of_fees`). So a fee can select
one of several responses between which a player is indifferent.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open Filter GameTheory.Math.Probability
open scoped Topology

variable {ι : Type*} [Finite ι] [DecidableEq ι] {E : ExecutionProtocol ι} (M : InformationModel E)
  [Finite E.History]

open Classical in
/-- **A vanishing fee selects a sequential equilibrium.** If each condition holds in every play of
every sequential equilibrium in which its violation costs a fee, then they all hold in every play of
some sequential equilibrium without the fee. Each condition may depend on the whole history. -/
theorem exists_sequentialEquilibrium_of_fees
    (memory : M.DecisionRecall) (fallback : (i : ι) → M.Policy i)
    {fuel : Nat} (bounded : E.BoundedHorizon fuel)
    (u : E.History → ι → ℝ) (condition : ι → E.History → Prop)
    (kept : ∀ fee : ℝ, 0 < fee → ∀ assessment : M.BehavioralAssessment,
      assessment.IsSequentialEquilibrium memory.decisionInformationAntichain
        bounded.wellFoundedHistories (fun i h => u h i - if condition i h then 0 else fee) →
      ∀ h ∈ (M.runBehavioral assessment.strategy fuel).support, ∀ i, condition i h) :
    ∃ assessment : M.BehavioralAssessment,
      assessment.IsSequentialEquilibrium memory.decisionInformationAntichain
        bounded.wellFoundedHistories (fun i h => u h i) ∧
      ∀ h ∈ (M.runBehavioral assessment.strategy fuel).support, ∀ i, condition i h := by
  let _ := Fintype.ofFinite ι
  let fee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < fee n := by dsimp [fee]; positivity
  have vanishes : Tendsto fee atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let value (n : ℕ) (i : ι) (h : E.History) := u h i - if condition i h then 0 else fee n
  let ends := bounded.wellFoundedHistories
  choose seq equilibria using fun n => M.exists_sequentialEquilibrium memory fallback (value n) ends
  obtain ⟨a, subseq, grows, conv⟩ :=
    exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight seq
      (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  refine ⟨a, conv.equilibrium_payoff_limit M memory.decisionInformationAntichain ends
    (fun i h => u h i) (fun k => value (subseq k)) (fun k => fee (subseq k))
    (vanishes.comp grows.tendsto_atTop) (fun k i h => ?_) (fun k => equilibria (subseq k)), ?_⟩
  · dsimp [value]
    split_ifs <;> simp [abs_of_nonneg (positive _).le, (positive _).le]
  · intro h member i
    have runs := M.runBehavioralTerminalFrom_convergesPointwise ends conv.1 E.initHistory h
    simp only [M.runBehavioralTerminalFrom_initHistory ends _ bounded] at runs
    by_contra violated
    have zero (n : Nat) : M.runBehavioral (seq (subseq n)).strategy fuel h = 0 := by
      by_contra possible
      have reached := (PMF.mem_support_iff ..).2 possible
      exact violated (kept _ (positive _) _ (equilibria _) h reached i)
    simp only [zero] at runs
    exact (PMF.mem_support_iff ..).1 member (tendsto_nhds_unique runs tendsto_const_nhds)

end GameTheory.Protocol.InformationModel
