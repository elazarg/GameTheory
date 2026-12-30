module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Enforcement.CommonCharge
public import GameTheory.Analysis.Compilation.Sequential

@[expose] public section

/-! # Implementing a result and payoff law without charging supported play -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open Math.Probability

variable {Player O : Type} [DecidableEq Player] {E : ExecutionProtocol.{0, 0, 0} Player}
  {M : InformationModel.{0, 0, 0, 0, 0, 0} E} [E.FiniteMovers]
  [∀ i, DecidableEq (M.InfoState i)]

/-- A bounded terminal charge implements the joint result and payoff law
without charging supported play iff some faithful, consistent assessment
realizes that law before charges and passes the conditional gain tests
outside its initialized observation support. -/
theorem exists_clean_implementation_iff [Finite E.History] [Finite O]
    {Result : Type*} (ends : E.WellFoundedHistories) (memory : M.DecisionRecall)
    (base : Player → E.History → ℝ) (observe : E.History → O) (read : E.History → Result)
    (deposit : Player → ℝ) (nonneg : ∀ i, 0 ≤ deposit i)
    (intended : PMF (Result × (Player → ℝ))) (faithful : M.BehavioralAssessment → Prop) :
    let run := fun a : M.BehavioralAssessment =>
      M.runBehavioralTerminalFrom ends a.strategy E.initHistory
    let exempt := fun a => observe '' (run a).support
    (∃ charge : Player → O → ℝ, (∀ i o, charge i o ∈ Set.Icc 0 (deposit i)) ∧
      let net := fun i h => base i h - charge i (observe h)
      (M.sequentialProblem ends memory.decisionInformationAntichain net
        (fun h => PMF.pure (read h, fun i => net i h))).Implements intended
          (fun a => faithful a ∧ ∀ i o, o ∈ exempt a → charge i o = 0)) ↔
    ∃ a, faithful a ∧ (run a).map (fun h => (read h, fun i => base i h)) = intended ∧
      a.IsSequentiallyConsistent memory.decisionInformationAntichain ∧
      a.SwitchGainsCovered ends base observe (fun _ => exempt a) deposit := by
  intro run exempt
  have law (a : M.BehavioralAssessment) (charge : Player → O → ℝ)
      (silent : ∀ i o, o ∈ exempt a → charge i o = 0) :
      (run a).map (fun h => (read h, fun i => base i h - charge i (observe h))) =
        (run a).map (fun h => (read h, fun i => base i h)) := by
    apply map_congr_on_support _
    intro h seen
    have zero (i : Player) := silent i (observe h) ⟨h, seen, rfl⟩
    simp only [zero, sub_zero]
  have criterion (a : M.BehavioralAssessment) := a.exists_charges_iff memory
    ends base observe (fun _ => exempt a) deposit nonneg
  constructor
  · rintro ⟨charge, bounds, a, ⟨eligible, silent⟩, realized, eq⟩
    exact ⟨a, eligible, (law a charge silent).symm.trans realized,
      (criterion a).mp ⟨charge, bounds, silent, eq⟩⟩
  · rintro ⟨a, eligible, realized, tests⟩
    obtain ⟨charge, bounds, silent, eq⟩ := (criterion a).mpr tests
    exact ⟨charge, bounds, a, ⟨eligible, silent⟩, (law a charge silent).trans realized, eq⟩

end GameTheory.Protocol.InformationModel
