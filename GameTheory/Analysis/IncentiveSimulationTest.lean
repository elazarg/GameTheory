module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.IncentiveConeTest
public import GameTheory.Analysis.IncentiveSimulation

@[expose] public section

/-! # Mixing continuation comparisons

The prescribed outcome reveals the source branch, so matching its law forces
the mixing weights. A fair mixture therefore requires both branches. Matching
both laws with these weights transports incentives and survives composition.

Two examples delimit the certificate. Cone inclusion alone need not give a
simulation. Allowing unrelated mixtures for the two laws can turn indifference
into a profitable deviation.
-/

noncomputable section

namespace GameTheory.Analysis.IncentiveSimulationTest

open GameTheory GameTheory.Math.Probability

def source (_who : Unit) (branch : Bool) : IncentiveComparison (Bool × Bool) :=
  ⟨PMF.pure (branch, true), PMF.pure (branch, false)⟩

variable (weights : PMF Bool)

def middle (_who _comparison : Unit) : IncentiveComparison (Bool × Bool) :=
  ⟨weights.map (fun branch => (branch, true)), weights.map (fun branch => (branch, false))⟩

def target (_who : Unit) (_comparison : Bool) : IncentiveComparison (Bool × Bool) :=
  middle weights () ()

def first : IncentiveSimulation source (middle weights) where
  mixing _ _ := weights
  prescribed _ _ := rfl
  alternative _ _ := rfl

def second : IncentiveSimulation (middle weights) (target weights) :=
  .ofMap (fun _ _ => ()) (fun _ _ => rfl) (fun _ _ => rfl)

def composed : IncentiveSimulation source (target weights) :=
  (first weights).trans (second weights)

theorem composition_retains_mixture (who : Unit) (comparison : Bool) :
    (composed weights).mixing who comparison = weights := by
  simp only [composed, IncentiveSimulation.trans, second,
    IncentiveSimulation.ofMap, PMF.pure_bind, first]

/-- The observable branch identifies the mixture from its prescribed law alone. -/
theorem prescribed_iff_weights_eq (other : PMF Bool) :
    (middle weights () ()).prescribed = other.bind (fun b => (source () b).prescribed) ↔
      weights = other := by
  change weights.map (fun b => (b, true)) = other.map (fun b => (b, true)) ↔ _
  exact (pmf_map_injective (f := fun b : Bool => (b, true))
    (fun _ _ same => congrArg Prod.fst same)).eq_iff

/-- A deterministic source-site decoder cannot supply the fair mixture. -/
theorem no_single_source_prescribed (branch : Bool) :
    (middle IncentiveConeTest.fair () ()).prescribed ≠ (source () branch).prescribed := by
  intro same
  have forced := (prescribed_iff_weights_eq IncentiveConeTest.fair (PMF.pure branch)).mp
    (by rw [PMF.pure_bind]; exact same)
  have opposite := mem_support_uniformLaw (!branch)
  rw [← IncentiveConeTest.fair_eq_uniformLaw, forced, PMF.mem_support_pure_iff] at opposite
  cases branch <;> contradiction

/-- Utility may depend on the source branch as well as the choice. -/
theorem preserves_all_utilities :
    IncentiveComparison.Implies source (target weights) :=
  (composed weights).implies

/-- Even on two outcomes the cone criterion may hold without any law-pair simulation. -/
theorem cone_preservation_without_simulation :
    IncentiveConeTest.target.difference ∈ IncentiveComparison.cone IncentiveConeTest.source ∧
      ¬ Nonempty (IncentiveSimulation
        (fun _who : Unit => IncentiveConeTest.source)
        (fun (_who _comparison : Unit) => IncentiveConeTest.target)) := by
  refine ⟨IncentiveConeTest.target_mem_cone, ?_⟩
  rintro ⟨simulation⟩
  exact IncentiveConeTest.no_prescribed_mixture (simulation.mixing () ())
    (simulation.prescribed () ())

def neutral (branch : Bool) : IncentiveComparison Bool :=
  ⟨PMF.pure branch, PMF.pure branch⟩

def crossed : IncentiveComparison Bool := ⟨PMF.pure false, PMF.pure true⟩

/-- Separate mixtures match both laws, but fail to transport even a binary payoff. -/
theorem separate_distribution_matching_insufficient :
    (∃ weights : PMF Bool,
      crossed.prescribed = weights.bind (fun branch => (neutral branch).prescribed)) ∧
    (∃ weights : PMF Bool,
      crossed.alternative = weights.bind (fun branch => (neutral branch).alternative)) ∧
    (∀ utility branch, (neutral branch).Holds utility) ∧
    ¬ crossed.Holds (fun outcome => if outcome then 1 else 0) := by
  refine ⟨⟨PMF.pure false, ?_⟩, ⟨PMF.pure true, ?_⟩, ?_, ?_⟩
  · simp only [crossed, PMF.pure_bind, neutral]
  · simp only [crossed, PMF.pure_bind, neutral]
  · intro utility branch
    exact ((neutral branch).holds_iff utility).mpr le_rfl
  · rw [IncentiveComparison.holds_iff]
    norm_num [crossed, expect_pure]

end GameTheory.Analysis.IncentiveSimulationTest
