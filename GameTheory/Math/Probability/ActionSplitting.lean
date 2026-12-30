module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.ConditionalObservation
public import GameTheory.Math.Probability.ExpectationConditioning
public import GameTheory.Math.Probability.Uniform
public import GameTheory.Math.Probability.Convergence
public import GameTheory.Math.Probability.Support
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Fully mixed splitting of finite private action aliases

A retraction identifies raw actions with their normal forms. Each normal action
is split over its finite fiber, mixing the canonical representative with a
uniform fiber draw. The projected law is exact at every perturbation, the raw
law is fully mixed when the normalized law is, and vanishing fiber noise
recovers the canonical lift. These local laws are used by the reactive finite
menu comparison. The information-set beliefs require a separate argument.
-/

noncomputable section

namespace GameTheory.Math.Probability.PMF

open Filter

variable {Raw Normal : Type} [Fintype Raw]
  (project : Raw → Normal) (canonical : Normal → Raw)
  (retract : ∀ action, project (canonical action) = action)

/-- Uniform lottery among all raw actions representing the given action. -/
def fiberUniform (action : Normal) : PMF Raw := by
  classical
  letI : Nonempty {raw : Raw // project raw = action} := ⟨⟨canonical action, retract action⟩⟩
  exact (uniformLaw {raw : Raw // project raw = action}).map Subtype.val

theorem fiberUniform_supported (action : Normal) (raw : Raw) :
    raw ∈ (fiberUniform project canonical retract action).support ↔ project raw = action := by
  classical
  let : Nonempty {raw : Raw // project raw = action} := ⟨⟨canonical action, retract action⟩⟩
  unfold fiberUniform
  rw [PMF.support_map]
  constructor
  · rintro ⟨candidate, _, rfl⟩
    exact candidate.2
  · intro member
    exact ⟨⟨raw, member⟩, mem_support_uniformLaw _, rfl⟩

theorem fiberUniform_project (action : Normal) :
    (fiberUniform project canonical retract action).map project = PMF.pure action := by
  calc
    _ = (fiberUniform project canonical retract action).map (fun _ => action) :=
      map_congr_on_support _ fun raw member =>
        (fiberUniform_supported project canonical retract action raw).mp member
    _ = PMF.pure action := PMF.map_const _ _

/-- Mix a uniform draw on the fiber with the canonical representative. -/
def splitKernel (weight : ℝ) (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1)
    (action : Normal) : PMF Raw :=
  mix weight nonnegative atMostOne (fiberUniform project canonical retract action)
    (PMF.pure (canonical action))

theorem splitKernel_project (weight : ℝ) (nonnegative : 0 ≤ weight)
    (atMostOne : weight ≤ 1) (action : Normal) :
    (splitKernel project canonical retract weight nonnegative atMostOne action).map project =
      PMF.pure action := by
  rw [splitKernel, mix_map, fiberUniform_project, PMF.pure_map, retract, mix_self]

theorem splitKernel_fullFiber (weight : ℝ) (nonnegative : 0 ≤ weight)
    (atMostOne : weight ≤ 1) (positive : 0 < weight) (action : Normal) (raw : Raw)
    (member : project raw = action) :
    raw ∈ (splitKernel project canonical retract weight nonnegative atMostOne action).support :=
  mem_support_mix_left weight nonnegative atMostOne positive
    ((fiberUniform_supported project canonical retract action raw).mpr member)

theorem split_project (law : PMF Normal) (weight : ℝ) (nonnegative : 0 ≤ weight)
    (atMostOne : weight ≤ 1) :
    (law.bind (splitKernel project canonical retract weight nonnegative atMostOne)).map project =
      law := by
  rw [PMF.map_bind]
  simp only [splitKernel_project, PMF.bind_pure]

theorem split_fullSupport (law : PMF Normal) (mixed : FullSupport law)
    (weight : ℝ) (nonnegative : 0 ≤ weight) (atMostOne : weight ≤ 1) (positive : 0 < weight) :
    FullSupport (law.bind (splitKernel project canonical retract weight nonnegative atMostOne)) :=
    by
  intro raw
  rw [PMF.support_bind]
  exact Set.mem_iUnion₂.mpr ⟨project raw, mixed _,
    splitKernel_fullFiber project canonical retract weight nonnegative atMostOne positive
      (project raw) raw rfl⟩

/-- All action fibers use the same noise sequence. No subsequence is needed
for the strategy limit. Beliefs are a separate obligation. -/
theorem split_converges (sequence : Nat → PMF Normal) (law : PMF Normal)
    (converges : PMFConvergesPointwise sequence law)
    (weight : Nat → ℝ) (nonnegative : ∀ n, 0 ≤ weight n) (atMostOne : ∀ n, weight n ≤ 1)
    (vanishes : Tendsto weight atTop (nhds 0)) :
    PMFConvergesPointwise
      (fun n => (sequence n).bind
        (splitKernel project canonical retract (weight n) (nonnegative n) (atMostOne n)))
      (law.map canonical) := by
  change PMFConvergesPointwise _ (law.bind fun action => PMF.pure (canonical action))
  apply converges.bind
  intro action
  exact pmfConvergesPointwise_mix_zero weight nonnegative atMostOne vanishes
    (fiberUniform project canonical retract action) (PMF.pure (canonical action))

end GameTheory.Math.Probability.PMF
