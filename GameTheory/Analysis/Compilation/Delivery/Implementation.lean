module

public import GameTheory.Analysis.Compilation.Delivery.Preservation
public import GameTheory.Analysis.Compilation.Delivery.Results
public import GameTheory.Analysis.Compilation.Sequential

@[expose] public section

/-! # Implementing a sequential game by a delivery process

A punctual initial placement links the initialized laws. Terminal reporting
can itself be randomized. The fidelity predicate retains a single timing
policy and a single family of record beliefs across all decision sites.
-/

namespace GameTheory.Protocol.InformationModel.Delivery

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

variable [Finite ι] [Finite T.History] [Finite E.History] [Finite D.Way]

/-- Sequential equilibrium, the observed law, and the prescribed behavior and beliefs
are realized by the same delivered assessment, including at unreached decisions. -/
theorem Laws.preserves (laws : D.Laws) {payoff : ι → T.History → ℝ}
    {payoff' : ι → E.History → ℝ} {floor : ι → ℝ} (stakes : D.Stakes payoff payoff' floor)
    (memory : M.DecisionRecall) (memory' : N.DecisionRecall)
    (ends : T.WellFoundedHistories) (ends' : E.WellFoundedHistories)
    {O : Type*}
    (read : T.History → PMF O) (report : E.History → PMF O)
    (agree : ∀ {final y r}, D.place final = some (y, r) → E.terminal final.state →
      report final = read y) :
    (M.sequentialProblem ends memory.decisionInformationAntichain payoff read).Preserves
      (N.sequentialProblem ends' memory'.decisionInformationAntichain payoff' report)
      (fun source target => ∃ lottery hidden, D.Follows laws source target lottery hidden) := by
  intro source equilibrium
  obtain ⟨target, lottery, hidden, follows, optimal⟩ :=
    laws.exists_sequentialEquilibrium stakes memory memory' ends ends' equilibrium
  refine ⟨target, ⟨lottery, hidden, follows⟩, ?_, optimal⟩
  obtain ⟨_, initial, punctual, _⟩ := laws.start
  have distributions := laws.terminal_map ends ends' follows.plays follows.prompt
    initial punctual (read := report) (read' := read) agree
  have mixed := congrArg (fun law : PMF (PMF O) => law.bind id) distributions
  simp only [PMF.bind_map] at mixed
  exact mixed

end GameTheory.Protocol.InformationModel.Delivery
