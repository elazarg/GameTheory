module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Compilation.Implementation
public import GameTheory.Analysis.Protocol.Sequential

@[expose] public section

/-! # Sequential implementation observed through a stochastic kernel -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

variable {Player O : Type*} [DecidableEq Player] {E : ExecutionProtocol Player} [E.FiniteMovers]

/-- Observe terminal play through a stochastic kernel. Incentives use the
protocol's own payoff, including any expected settlement. -/
def sequentialProblem (M : InformationModel E) (ends : E.WellFoundedHistories)
    (anti : M.DecisionInformationAntichain) (payoff : Player → E.History → ℝ)
    (observe : E.History → PMF O) :
    ImplementationProblem M.BehavioralAssessment (PMF O) where
  observe a := (M.runBehavioralTerminalFrom ends a.strategy E.initHistory).bind observe
  equilibrium a := a.IsSequentialEquilibrium anti ends payoff

end GameTheory.Protocol.InformationModel
