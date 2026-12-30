module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Finite.MonomialConsistency
public import GameTheory.Analysis.Protocol.Finite.PureChoice

@[expose] public section

/-! # A finite certificate for sequential equilibrium -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [DecidableEq ι]
  [DecidableEq ((i : ι) × M.InformationSite i)] [DecidableEq M.ActionCoordinate]
  [Finite ι] [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
  [E.FiniteMovers]

/-- The specified assessment is a sequential equilibrium exactly when one
common monomial certificate reproduces all its decisions and beliefs and
no pure one-shot deviation improves the continuation score. Weights are
real. The orders are natural numbers with no prescribed bound. -/
theorem sequentialEquilibrium_iff_monomialCertificate
    (table : ChanceTable E K) (value : K → ℝ) (nature : table.Represents value)
    (a : M.BehavioralAssessment) (memory : M.DecisionRecall) (wf : E.WellFoundedHistories)
    {fuel : ℕ} (bounded : E.BoundedHorizon fuel) (payoff : ι → E.History → ℝ) :
    a.IsSequentialEquilibrium memory.decisionInformationAntichain wf payoff ↔
      (∃ order weight minimum, M.TrembleCertificate
        (fun h => M.reachFactors table.players table.chance h.trace) value
        (M.actionWeights a.strategy) (M.beliefWeights a) order weight minimum) ∧
      ∀ i (s : M.InformationSite i) (c : M.Choice i s.1),
        M.continuationScore table value
          (M.pureChoiceWeights (M.actionWeights a.strategy) ⟨i, s, c⟩)
          (M.beliefWeights a) s fuel (payoff i) ≤
        M.continuationScore table value (M.actionWeights a.strategy)
          (M.beliefWeights a) s fuel (payoff i) := by
  rw [M.sequentialEquilibrium_iff_pureChoiceScores table value nature a memory wf bounded,
    M.consistent_iff_trembleCertificate a memory.decisionInformationAntichain
      (fun h => M.reachFactors table.players table.chance h.trace) value
      (fun p h => M.eval_reachFactors table.players table.nodup table.complete
        table.chance value nature p h.trace)]

/-- The exponent search for a fixed game and chance representation is finite,
with one real feasibility question for each choice of orders and minima. -/
theorem sequentialEquilibrium_iff_boundedCertificate
    (table : ChanceTable E K) (value : K → ℝ) (nature : table.Represents value)
    (a : M.BehavioralAssessment) (memory : M.DecisionRecall) (wf : E.WellFoundedHistories)
    {fuel : ℕ} (bounded : E.BoundedHorizon fuel) (payoff : ι → E.History → ℝ) :
    let paths := fun h : E.History => M.reachFactors table.players table.chance h.trace
    let Order := Fin (M.trembleOrderBound paths + 1)
    a.IsSequentialEquilibrium memory.decisionInformationAntichain wf payoff ↔
      (∃ (order : M.ActionCoordinate → Order) (weight : M.ActionCoordinate → ℝ)
        (minimum : ∀ i, M.InformationSite i → Order),
        M.TrembleCertificate paths value (M.actionWeights a.strategy) (M.beliefWeights a)
          (fun u => (order u).val) weight (fun i s => (minimum i s).val)) ∧
      ∀ i (s : M.InformationSite i) (c : M.Choice i s.1),
        M.continuationScore table value
          (M.pureChoiceWeights (M.actionWeights a.strategy) ⟨i, s, c⟩)
          (M.beliefWeights a) s fuel (payoff i) ≤
        M.continuationScore table value (M.actionWeights a.strategy)
          (M.beliefWeights a) s fuel (payoff i) := by
  dsimp only
  rw [M.sequentialEquilibrium_iff_monomialCertificate table value nature a memory wf bounded,
    M.exists_trembleCertificate_iff_bounded]

end GameTheory.Protocol.InformationModel
