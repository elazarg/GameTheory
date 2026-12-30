module

/- Copyright (c) 2026 GameTheory contributors. All rights reserved. -/

public import GameTheory.Compilation.Nash
public import GameTheory.Compilation.MixtureUtilitySimulation
public import GameTheory.Tests.MixtureSimulation
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Utility-simulation regressions for a genuine mixed deviation -/

noncomputable section

namespace GameTheory.GameForm.MixtureSimulationOn.Tests

open GameTheory.Math.Probability

def booleanUtility (value : Bool) (_player : Unit) : ℝ :=
  if value then 2 else 0

private theorem booleanUtility_bound (value : Bool) :
    |booleanUtility value ()| ≤ 2 := by
  cases value <;> norm_num [booleanUtility]

private theorem observed_integrable {Outcome : Type*} (law : PMF Outcome)
    (observe : Outcome → Bool) :
    UtilityIntegrable (fun outcome (_ : Unit) => booleanUtility (observe outcome) ())
      () law := by
  apply payoffIntegrable_of_bounded law _ (C := 2)
  intro outcome
  exact booleanUtility_bound (observe outcome)

/-- The two implementations compose with the actual compiler graph.
The intermediate game admits a genuine mixed deviation. -/
theorem compiled_preserves (ε : ℝ) :
    (source.nashProblem (booleanUtility ∘ sourceObserve) ε (PMF.pure ∘ sourceObserve)).Preserves
      (target.nashProblem (booleanUtility ∘ targetObserve) ε (PMF.pure ∘ targetObserve))
      (fun a c => c = second.compileProfile (first.compileProfile a)) := by
  have left := (first.preserves_iff booleanUtility ε (fun _ _ => trivial)).mpr (by
    intro a h who b
    cases who
    exact (observed_integrable _ middleObserve).hasExpectation)
  have right := (second.preserves_iff booleanUtility ε (fun _ _ => trivial)).mpr (by
    intro b h who c
    cases who
    exact (observed_integrable _ targetObserve).hasExpectation)
  exact left.trans_of_fidelity right fun _ _ _ f _ g =>
    g.trans (congrArg second.compileProfile f)

def firstUtility : UtilitySimulation source middle
    (fun outcome player => booleanUtility (sourceObserve outcome) player)
    (fun outcome player => booleanUtility (middleObserve outcome) player)
    (singletonGroups Unit) :=
  first.toUtilitySimulation booleanUtility (fun _ _ => trivial) (by
    intro profile who replacement
    cases who
    exact observed_integrable _ middleObserve)

def secondUtility : UtilitySimulation middle target
    (fun outcome player => booleanUtility (middleObserve outcome) player)
    (fun outcome player => booleanUtility (targetObserve outcome) player)
    (singletonGroups Unit) :=
  second.toUtilitySimulation booleanUtility (fun _ _ => trivial) (by
    intro profile who replacement
    cases who
    exact observed_integrable _ targetObserve)

def layeredUtility : UtilitySimulation source target
    (fun outcome player => booleanUtility (sourceObserve outcome) player)
    (fun outcome player => booleanUtility (targetObserve outcome) player)
    (singletonGroups Unit) :=
  firstUtility.trans secondUtility

private theorem source_value (profile : Profile source.sig) (replacement : Bool) :
    expectedUtility (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
      (source.play (Profile.update profile () replacement)) =
        booleanUtility replacement () := by
  cases replacement <;>
    simp [source, sourceObserve, expectedUtility_pure, booleanUtility,
      Profile.update_same]

private theorem coin_value :
    expect coin (fun bit => booleanUtility bit ()) = 1 := by
  rw [expect_eq_sum]
  simp [coin, uniformLaw_apply, booleanUtility]

private theorem target_value (profile : Profile target.sig) (replacement : Fin 3) :
    expectedUtility (fun outcome player => booleanUtility (targetObserve outcome) player) ()
      (target.play (Profile.update profile () replacement)) =
        if replacement = 0 then 0 else if replacement = 1 then 2 else 1 := by
  fin_cases replacement
  · simp [target, targetObserve, booleanUtility, Profile.update_same,
      expectedUtility_pure]
  · simp [target, targetObserve, booleanUtility, Profile.update_same,
      expectedUtility_pure]
  · have hlaw : (coin.map TargetOutcome.published).map targetObserve =
        coin.map id := by
      have hf : targetObserve ∘ TargetOutcome.published = id := by
        funext bit
        rfl
      rw [PMF.map_comp, hf]
    have heq : expectedUtility
        (fun outcome player => booleanUtility (targetObserve outcome) player) ()
        (coin.map TargetOutcome.published) =
          expect coin (fun bit => booleanUtility bit ()) := by
      exact expect_observed_law_eq (coin.map TargetOutcome.published) coin
        targetObserve id (fun bit => booleanUtility bit ()) hlaw
    simpa [target, Profile.update_same] using heq.trans coin_value

/-- The mean-one target deviation forces the uniform certificate to select
the source action worth two. -/
example :
    ∃ alternative : source.sig.Strategy (), alternative = true ∧
      (UtilityHasExpectation
          (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
          (source.play (Profile.update (fun _ => false) () alternative)) →
        UtilityHasExpectation
            (fun outcome player => booleanUtility (targetObserve outcome) player) ()
            (target.play (Profile.update
              (layeredUtility.compileProfile (fun _ => false)) () (2 : Fin 3))) ∧
          extendedExpectedUtility
              (fun outcome player => booleanUtility (targetObserve outcome) player) ()
              (target.play (Profile.update
                (layeredUtility.compileProfile (fun _ => false)) () (2 : Fin 3))) ≤
            extendedExpectedUtility
              (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
              (source.play (Profile.update (fun _ => false) () alternative))) := by
  obtain ⟨alternative, bound⟩ :=
    layeredUtility.unilateral_bound subset_rfl (fun _ => false) () (2 : Fin 3)
  refine ⟨alternative, ?_, bound⟩
  cases alternative with
  | false =>
      have hs := observed_integrable
        (source.play (Profile.update (fun _ => false) () false)) sourceObserve
      obtain ⟨-, hle⟩ := bound hs.hasExpectation
      rw [extendedExpectedUtility_eq (observed_integrable _ targetObserve),
        extendedExpectedUtility_eq hs, target_value _ 2, source_value _ false,
        EReal.coe_le_coe_iff] at hle
      norm_num [booleanUtility] at hle
  | true => rfl

/-- Error two transfers from the false source profile. -/
example : IsεNash target
    (fun outcome player => booleanUtility (targetObserve outcome) player) 2
    (layeredUtility.compileProfile (fun _ => false)) := by
  apply (layeredUtility.isεNash_compileProfile_iff 2 (fun _ => false)).mpr
  rw [isεNash_iff]
  intro who alternative
  cases who
  let hbase := observed_integrable (source.play (fun _ => false)) sourceObserve
  let hdev := observed_integrable
    (source.play (Profile.update (fun _ => false) () alternative)) sourceObserve
  refine (euPreferenceWithin_iff _ _ _ _ _ hbase hdev).2 ?_
  rw [source_value _ alternative]
  have hbaseValue : expectedUtility
      (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
      (source.play (fun _ => false)) = 0 := by
    simp [sourceObserve, booleanUtility, expectedUtility_pure]
  rw [hbaseValue]
  cases alternative <;> norm_num [booleanUtility]

/-- The source action worth two dominates against every source profile. -/
theorem compiled_dominant_isBestResponse :
    IsBestResponse target
      (euPreference fun outcome player => booleanUtility (targetObserve outcome) player) ()
      (layeredUtility.compileProfile (fun _ => false))
      (layeredUtility.compileStrategy () true) := by
  refine layeredUtility.isBestResponse_compileStrategy_of_isDominant subset_rfl () true ?_
    (fun _ => false)
  intro alternative profile
  have hbase : UtilityIntegrable
      (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
      (source.play (Profile.update profile () true)) := observed_integrable _ sourceObserve
  have hdev : UtilityIntegrable
      (fun outcome player => booleanUtility (sourceObserve outcome) player) ()
      (source.play (Profile.update profile () alternative)) :=
    observed_integrable _ sourceObserve
  refine (euPreference_iff _ _ _ _ hbase hdev).2 ?_
  rw [source_value profile alternative, source_value profile true]
  cases alternative <;> norm_num [booleanUtility]

/-- The mixed target deviation has value one, strictly below the compiled
source action worth two. -/
example :
    expectedUtility (fun outcome player => booleanUtility (targetObserve outcome) player) ()
        (target.play (Profile.update (layeredUtility.compileProfile (fun _ => false)) ()
          (2 : Fin 3))) = 1 ∧
      expectedUtility (fun outcome player => booleanUtility (targetObserve outcome) player) ()
        (target.play (Profile.update (layeredUtility.compileProfile (fun _ => false)) ()
          (layeredUtility.compileStrategy () true)))
           = 2 := by
  constructor
  · exact target_value _ 2
  · have hcompile : layeredUtility.compileStrategy () true = (1 : Fin 3) := rfl
    simpa [hcompile] using target_value
      (layeredUtility.compileProfile (fun _ => false)) 1

end GameTheory.GameForm.MixtureSimulationOn.Tests
