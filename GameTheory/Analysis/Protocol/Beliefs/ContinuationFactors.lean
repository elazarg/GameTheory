module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Beliefs.RealizationPlan
public import GameTheory.Protocol.HistoryPathMass

@[expose] public section

/-! # Continuation monomials from arbitrary histories -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol GameTheory.Math.Probability

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- Codes for chance probabilities and a complete enumeration of the players. -/
structure ChanceTable (E : ExecutionProtocol ι) (K : Type) where
  /-- Each player occurs exactly once in this enumeration. -/
  players : List ι
  nodup : players.Nodup
  complete : ∀ i, i ∈ players
  /-- Index of the chance factor for a transition under a legal joint action. -/
  chance : ∀ s, {j : ∀ i, Option (E.Action i) // E.Legal s j} → E.State → K

namespace ChanceTable

/-- Interpreting the chance factors gives the actual transition probabilities. -/
def Represents (table : ChanceTable E K) (value : K → ℝ) : Prop :=
  ∀ s j z, value (table.chance s j z) = ((E.step s j) z).toReal

end ChanceTable

variable [DecidableEq E.History] (table : ChanceTable E K)

/-- Peel exactly the requested number of edges and test the remaining prefix.
A missing prefix denotes zero, and an empty product denotes one. -/
def suffixFactors (table : ChanceTable E K) (start : E.History) :
    ℕ → {s : E.State} → E.Trace s → Option (List (Sum K M.ActionCoordinate))
  | 0, s, t => if start = ⟨s, t⟩ then some [] else none
  | _ + 1, _, .start => none
  | n + 1, s, .extend prior j legal _ =>
      (suffixFactors table start n prior).map fun factors =>
        factors ++ (.inl (table.chance _ ⟨j, legal⟩ s) ::
          (M.jointCoordinates table.players prior j legal).map Sum.inr)

variable [DecidablePred E.terminal]

/-- The polynomial for a bounded continuation atom. Terminal endpoints absorb
unused fuel. No division by the probability of the starting history occurs. -/
def continuationFactors (fuel : ℕ) (start target : E.History) :
    Option (List (Sum K M.ActionCoordinate)) :=
  let d := target.trace.length - start.trace.length
  if start.trace.length ≤ target.trace.length ∧ d ≤ fuel ∧ (d = fuel ∨ E.terminal target.state)
  then M.suffixFactors table start d target.trace else none

/-- Evaluate a path product, with zero for an absent path. -/
def evalMonomial {V R : Type} [MonoidWithZero R] (constant : K → R) (x : V → R)
    (factors : Option (List (Sum K V))) : R :=
  (factors.map (evalFactors constant x)).getD 0

variable [E.FiniteMovers] (value : K → ℝ) (nature : table.Represents value)
  (p : ∀ i, M.BehavioralPolicy i)

include nature

omit [DecidablePred E.terminal] in
theorem eval_suffixFactors (start : E.History) (fuel : ℕ) {s : E.State} (t : E.Trace s)
    (depth : t.length = start.trace.length + fuel) :
    evalMonomial value (M.actionWeights p) (M.suffixFactors table start fuel t) =
      ((M.runBehavioralFrom p fuel start) ⟨s, t⟩).toReal := by
  induction fuel generalizing s with
  | zero =>
    simp only [suffixFactors, runBehavioralFrom, runRandomizedFor_zero, PMF.pure_apply]
    split <;> rename_i h
    · simp [evalMonomial, evalFactors, h]
    · simp [evalMonomial, Ne.symm h]
  | succ n ih =>
    cases t with
    | start => simp [Trace.length] at depth
    | @extend source target prior j legal hit =>
      have d : prior.length = start.trace.length + n := by simp only [Trace.length] at depth; omega
      let prev : E.History := ⟨source, prior⟩
      let next := prev.extend legal hit
      have step := M.runBehavioralFrom_one_prob_extend p prev legal.1 ⟨j, legal⟩ _ hit
      change ((M.runBehavioralFrom p 1 prev) next).toReal = _ at step
      have factor := congrArg ENNReal.toReal (E.runRandomizedFor_apply_of_trace_succ
        (M.randomizedChooser p) n start next depth)
      change _ = ((M.runBehavioralFrom p n start) prev *
        (M.runBehavioralFrom p 1 prev) next).toReal at factor
      rw [ENNReal.toReal_mul, step] at factor
      refine Eq.trans ?_ factor.symm
      rw [← ih prior d]
      simp only [suffixFactors]
      cases M.suffixFactors table start n prior with
      | none => simp [evalMonomial]
      | some factors =>
        simp only [Option.map_some, evalMonomial, Option.getD_some, evalFactors,
          List.map_append, List.prod_append, List.map_cons, List.prod_cons, Sum.elim_inl,
          List.map_map, Function.comp_def, Sum.elim_inr]
        rw [nature, M.jointCoordinates_prod table.players table.nodup table.complete, stepProb]
        ring

theorem eval_continuationFactors (fuel : ℕ) (start target : E.History) :
    evalMonomial value (M.actionWeights p) (M.continuationFactors table fuel start target) =
      ((M.runBehavioralFrom p fuel start) target).toReal := by
  let d := target.trace.length - start.trace.length
  change evalMonomial _ _ (if start.trace.length ≤ target.trace.length ∧ d ≤ fuel ∧
    (d = fuel ∨ E.terminal target.state) then M.suffixFactors table start d target.trace
    else none) = _
  by_cases before : start.trace.length ≤ target.trace.length
  · have depth : target.trace.length = start.trace.length + d := by dsimp [d]; omega
    by_cases budget : d ≤ fuel
    · by_cases endpt : d = fuel ∨ E.terminal target.state
      · have allowed := And.intro before (And.intro budget endpt)
        simp only [ite_eq_left allowed]
        rw [M.eval_suffixFactors table value nature p start d target.trace depth]
        rcases endpt with rfl | terminal
        · rfl
        · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le budget
          exact (congrArg ENNReal.toReal (E.runRandomizedFor_apply_terminal_add
            (M.randomizedChooser p) d extra start target depth terminal)).symm
      · have zero := E.runRandomizedFor_apply_eq_zero_of_length_lt_of_not_terminal
          (M.randomizedChooser p) fuel start target (by omega) (fun h => endpt (.inr h))
        have denied : ¬ (start.trace.length ≤ target.trace.length ∧ d ≤ fuel ∧
          (d = fuel ∨ E.terminal target.state)) := fun h => endpt h.2.2
        rw [ite_eq_right denied]
        exact (congrArg ENNReal.toReal zero).symm
    · have zero := E.runRandomizedFor_apply_eq_zero_of_length_gt (M.randomizedChooser p)
          fuel start target (by omega)
      have denied : ¬ (start.trace.length ≤ target.trace.length ∧ d ≤ fuel ∧
          (d = fuel ∨ E.terminal target.state)) := fun h => budget h.2.1
      rw [ite_eq_right denied]
      exact (congrArg ENNReal.toReal zero).symm
  · have zero : (M.runBehavioralFrom p fuel start) target = 0 := by
      by_contra pos
      exact before (E.runRandomizedFor_reachesWithin (M.randomizedChooser p) fuel start target
        ((PMF.mem_support_iff _ _).mpr pos)).trace_length_le
    simp [before, evalMonomial, zero]

end GameTheory.Protocol.InformationModel
