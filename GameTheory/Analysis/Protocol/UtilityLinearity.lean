module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Sequential
public import GameTheory.Math.Probability.ExpectationAlgebra

@[expose] public section

/-! # Linear utility closure for one sequential assessment

One fixed assessment and continuation runner remain rational for nonnegative
playerwise linear combinations of utilities for which that assessment is
rational. Finite histories supply integrability; its consistency witness is
unchanged. The result does not combine different equilibrium assessments.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.BehavioralAssessment

open GameTheory.Math.Probability

variable {ι : Type*} {E : ExecutionProtocol ι} {M : InformationModel E}

/-- Nonnegative playerwise linear combinations preserve the rationality of one
assessment for one continuation runner. -/
theorem isSequentiallyRationalWith_nonnegative_linear [DecidableEq ι] [Finite E.History]
    (assessment : M.BehavioralAssessment) (run : M.ContinuationRunner)
    (first second : ι → E.History → ℝ) (left right : ι → ℝ)
    (left_nonnegative : ∀ who, 0 ≤ left who)
    (right_nonnegative : ∀ who, 0 ≤ right who)
    (first_rational : assessment.IsSequentiallyRationalWith run first)
    (second_rational : assessment.IsSequentiallyRationalWith run second) :
    assessment.IsSequentiallyRationalWith run
      (fun who history => left who * first who history + right who * second who history) := by
  intro who site
  let firstContext := assessment.continuationContextWith run site (first who)
  let secondContext := assessment.continuationContextWith run site (second who)
  let combinedContext := assessment.continuationContextWith run site
    (fun history => left who * first who history + right who * second who history)
  have integrable (context : GameTheory.Protocol.Context (M.BehavioralPolicy who) E.History)
      (alternative : M.BehavioralPolicy who) : context.IntegrableAt alternative :=
    payoffIntegrable_of_finite _ _
  have combined_value (alternative : M.BehavioralPolicy who) :
      combinedContext.value alternative = left who * firstContext.value alternative +
        right who * secondContext.value alternative := by
    change expect (firstContext.outcome alternative)
      (fun history => left who * first who history + right who * second who history) = _
    rw [expect_add
      (payoffIntegrable_const_mul (payoffIntegrable_of_finite _ _))
      (payoffIntegrable_const_mul (payoffIntegrable_of_finite _ _)),
      expect_const_mul, expect_const_mul]
    rfl
  apply (GameTheory.Protocol.Context.isLocallyOptimal_iff_of_integrable
    (integrable combinedContext _) (fun alternative _ => integrable combinedContext alternative)).2
  intro alternative allowed
  have first_optimal :=
    (GameTheory.Protocol.Context.isLocallyOptimal_iff_of_integrable
      (integrable firstContext _) (fun option _ => integrable firstContext option)).1
      (first_rational who site) alternative allowed
  have second_optimal :=
    (GameTheory.Protocol.Context.isLocallyOptimal_iff_of_integrable
      (integrable secondContext _) (fun option _ => integrable secondContext option)).1
      (second_rational who site) alternative allowed
  rw [combined_value, combined_value]
  exact add_le_add (mul_le_mul_of_nonneg_left first_optimal (left_nonnegative who))
    (mul_le_mul_of_nonneg_left second_optimal (right_nonnegative who))

/-- The same consistent assessment is an equilibrium for every nonnegative
linear combination of two utilities for which it is already an equilibrium. -/
theorem isSequentialEquilibriumFor_nonnegative_linear [E.FiniteMovers] [DecidableEq ι]
    [Finite E.History] (assessment : M.BehavioralAssessment)
    (antichain : M.DecisionInformationAntichain) (run : M.ContinuationRunner)
    (first second : ι → E.History → ℝ) (left right : ι → ℝ)
    (left_nonnegative : ∀ who, 0 ≤ left who)
    (right_nonnegative : ∀ who, 0 ≤ right who)
    (first_equilibrium : assessment.IsSequentialEquilibriumFor antichain
      (fun who site => assessment.continuationContextWith run site (first who)))
    (second_equilibrium : assessment.IsSequentialEquilibriumFor antichain
      (fun who site => assessment.continuationContextWith run site (second who))) :
    assessment.IsSequentialEquilibriumFor antichain
      (fun who site => assessment.continuationContextWith run site
        (fun history => left who * first who history + right who * second who history)) :=
  ⟨assessment.isSequentiallyRationalWith_nonnegative_linear run first second left right
    left_nonnegative right_nonnegative first_equilibrium.1 second_equilibrium.1,
    first_equilibrium.2⟩

/-- A payoff shift may vary across hidden histories at a decision. If it is fixed on every
continuation of each such history, its belief average cancels for every unilateral policy. -/
theorem isSequentiallyRationalWith_of_fixed_difference
    {Player : Type*} [DecidableEq Player] {E : ExecutionProtocol Player}
    {M : InformationModel E} [Finite E.History]
    (assessment : M.BehavioralAssessment) (run : M.ContinuationRunner)
    (original changed : Player → E.History → ℝ)
    (rational : assessment.IsSequentiallyRationalWith run original)
    (fixed : ∀ who (site : M.InformationSite who) (start : M.InformationHistory who site.1),
      ∃ shift : ℝ, ∀ profile final, final ∈ (run profile start.1).support →
        changed who final = original who final + shift) :
    assessment.IsSequentiallyRationalWith run changed := by
  classical
  intro who site
  choose shift constant using fixed who site
  let context := assessment.continuationContextWith run site
  have value (policy : M.BehavioralPolicy who) :
      (context (changed who)).value policy = (context (original who)).value policy +
        expect (assessment.belief who site) shift := by
    let profile := Profile.update (sig := M.behavioralSignature) assessment.strategy who policy
    have perHistory (start : M.InformationHistory who site.1) :
        expect (run profile start.1) (changed who) =
          expect (run profile start.1) (original who) + shift start := by
      rw [expect_congr_on_support (constant start profile),
        expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_constant _ _),
        expect_constant]
    rw [assessment.continuationContextWith_value_tower run site (changed who) policy
          (payoffIntegrable_of_finite _ _),
        assessment.continuationContextWith_value_tower run site (original who) policy
          (payoffIntegrable_of_finite _ _)]
    change expect _ (fun start : M.InformationHistory who site.1 =>
      expect (run profile start.1) (changed who)) = _
    simp_rw [perHistory]
    exact expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  apply (Context.isLocallyOptimal_iff_of_integrable (payoffIntegrable_of_finite _ _)
    (fun _ _ => payoffIntegrable_of_finite _ _)).2
  intro alternative allowed
  have compared := (Context.isLocallyOptimal_iff_of_integrable (payoffIntegrable_of_finite _ _)
    (fun _ _ => payoffIntegrable_of_finite _ _)).1 (rational who site) alternative allowed
  exact (value alternative).trans_le ((add_le_add_left compared _).trans_eq (value _).symm)

/-- Changing each player's payoff units by a nonnegative factor preserves the
same strategies and beliefs at every information set. -/
theorem isSequentialEquilibrium_of_scale [E.FiniteMovers] [DecidableEq ι] [Finite E.History]
    {assessment : M.BehavioralAssessment} {antichain : M.DecisionInformationAntichain}
    {ends : E.WellFoundedHistories} {payoff changed : ι → E.History → ℝ}
    (equilibrium : assessment.IsSequentialEquilibrium antichain ends payoff)
    (scale : ι → ℝ) (positive : ∀ i, 0 ≤ scale i)
    (units : ∀ i h, changed i h = scale i * payoff i h) :
    assessment.IsSequentialEquilibrium antichain ends changed := by
  have linear := assessment.isSequentialEquilibriumFor_nonnegative_linear antichain
    (M.runBehavioralTerminalFrom ends) payoff payoff scale (fun _ => 0) positive
    (fun _ => le_rfl) equilibrium equilibrium
  have eq : changed = fun i h => scale i * payoff i h + 0 * payoff i h := by
    funext i h; simp [units]
  rw [eq]
  exact linear

end GameTheory.Protocol.InformationModel.BehavioralAssessment
