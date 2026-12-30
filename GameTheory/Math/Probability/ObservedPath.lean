module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Support

@[expose] public section

/-! # Joint observations along a finite sequence of stochastic transitions -/

noncomputable section

namespace GameTheory.Math.Probability

variable {State Obs Final : Type*}

/-- Observe at the starting state and after each transition on the same run. -/
def observedPath (step : Nat → State → PMF State) (read : Nat → State → Obs) :
    Nat → Nat → State → PMF (List Obs)
  | rank, 0, state => PMF.pure [read rank state]
  | rank, count + 1, state =>
      ((step rank state).bind (observedPath step read (rank + 1) count)).map
        (List.cons (read rank state))

/-- When each phase factors the completion law and the endpoint retains each
observation, the endpoint determines the joint law of all observations. The
hypotheses need only hold at reachable states and before the last requested rank. -/
theorem observedPath_eq_map (step : Nat → State → PMF State) (read : Nat → State → Obs)
    (finish : Nat → State → PMF Final) (recover : Nat → Final → Obs)
    (valid : Nat → State → Prop) (limit : Nat)
    (advance : ∀ i < limit, ∀ s, valid i s → ∀ t ∈ (step i s).support, valid (i + 1) t)
    (factor : ∀ i < limit, ∀ s, valid i s →
      finish i s = (step i s).bind (finish (i + 1)))
    (retains : ∀ i ≤ limit, ∀ s, valid i s → ∀ t ∈ (finish i s).support,
      recover i t = read i s)
    (rank count : Nat) (bounded : rank + count ≤ limit) (state : State)
    (atRank : valid rank state) :
    observedPath step read rank count state =
      (finish rank state).map fun t =>
        (List.range' rank (count + 1)).map (fun i => recover i t) := by
  induction count generalizing rank state with
  | zero =>
      simp only [observedPath, List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
      rw [map_congr_on_support _ (g := fun _ => [read rank state])
        (fun t member => congrArg (fun x => [x]) (retains rank (by omega) state atRank t member)),
        pmf_map_fun_const]
  | succ count ih =>
      have inside : rank < limit := by omega
      rw [observedPath, List.range'_succ]
      simp only [List.map_cons]
      calc
        _ = ((step rank state).bind (finish (rank + 1))).map (fun t =>
            read rank state ::
              (List.range' (rank + 1) (count + 1)).map (fun i => recover i t)) := by
          rw [PMF.map_bind, PMF.map_bind]
          apply bind_congr_on_support _
          intro next member
          rw [ih (rank + 1) (by omega) next (advance rank inside state atRank next member),
            PMF.map_comp]
          rfl
        _ = _ := by
          rw [← factor rank inside state atRank]
          apply map_congr_on_support
          intro t member
          rw [retains rank (by omega) state atRank t member]

end GameTheory.Math.Probability
