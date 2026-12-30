module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheory.Protocol.Predraw

@[expose] public section

/-! # Full mixing reaches every legal decision history

Full support is required only at legal decision sites. Inactive players have
singleton menus. Thus every complete legal history is in the support of play.
A bounded protocol with finite branching therefore has finitely many histories,
including when the ambient state and player types are infinite.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E}

theorem BehavioralAssessment.IsFullyMixed.support_at_history
    {assessment : M.BehavioralAssessment} (mixed : assessment.IsFullyMixed)
    (history : E.History) (running : ¬ E.terminal history.state)
    (who : ι) (choice : M.Choice who (M.infoOf who history.trace)) :
    choice ∈ (assessment.strategy who (M.infoOf who history.trace)).support := by
  by_cases active : E.active history.state who
  · obtain ⟨site, same⟩ := M.exists_informationSite_of_active who history running active
    revert choice
    rw [← same]
    exact mixed who site
  · have := M.subsingleton_choice_of_not_active history.trace active
    rw [eq_pure_of_subsingleton (assessment.strategy who (M.infoOf who history.trace)) choice]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl

variable [E.FiniteMovers]

/-- A bounded protocol admitting full mixing has only finitely many legal
histories when its choices and transitions branch finitely, even when its
ambient state carrier is infinite. -/
theorem BehavioralAssessment.IsFullyMixed.finite_history
    {assessment : M.BehavioralAssessment} (mixed : assessment.IsFullyMixed)
    {bound : Nat} (bounded : E.BoundedHorizon bound)
    (finiteChoices : ∀ who info, (assessment.strategy who info).support.Finite)
    (finiteSteps : ∀ {state : E.State}
      (draw : { joint : ∀ i, Option (E.Action i) // E.Legal state joint }),
      (E.step state draw).support.Finite) : Finite E.History := by
  classical
  have lengths : ∀ history : E.History, history.trace.length ≤ bound := by
    intro ⟨state, trace⟩
    cases trace with
    | start => exact Nat.zero_le _
    | extend prior joint legal realized =>
        have before : prior.length < bound := by
          by_contra tooLong
          exact legal.1 (bounded _ prior (by omega))
        exact Nat.succ_le_of_lt before
  have cover := Set.finite_iUnion fun index : Fin (bound + 1) =>
    M.runBehavioralFrom_support_finite_of_finite_branching assessment.strategy index.val
      E.initHistory (fun history _ who => finiteChoices who _) (fun _ _ draw => finiteSteps draw)
  apply Set.finite_univ_iff.mp
  apply cover.subset
  intro history _
  exact Set.mem_iUnion.mpr ⟨⟨history.trace.length, by have := lengths history; omega⟩,
    (PMF.apply_pos_iff _ _).mp
      (M.historyReachWeight_pos_of_fullSupport assessment.strategy mixed history)⟩

variable (M) in
/-- The canonical Bayes assessment of a fully mixed strategy is fully mixed. -/
theorem bayesAssessment_isFullyMixed (strategy : (who : ι) → M.BehavioralPolicy who)
    (mixed : ∀ who (site : M.InformationSite who) (choice : M.Choice who site.1),
      choice ∈ (strategy who site.1).support)
    (antichain : M.DecisionInformationAntichain) :
    (M.bayesAssessment strategy mixed antichain).IsFullyMixed :=
  mixed

end GameTheory.Protocol.InformationModel
