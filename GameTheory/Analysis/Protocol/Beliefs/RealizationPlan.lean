module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.CounterfactualReach
public import GameTheory.Analysis.Protocol.BehavioralBayes

@[expose] public section

/-! # History monomials in finite behavioral coordinates -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol GameTheory.Math.Probability

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- Only choices at genuine decision sites appear as variables. -/
abbrev ActionCoordinate := (i : ι) × (s : M.InformationSite i) × M.Choice i s.1

/-- Real probability of the indicated action at a decision site. -/
def actionWeights (p : ∀ i, M.BehavioralPolicy i) (v : M.ActionCoordinate) : ℝ :=
  (p v.1 v.2.1.1 v.2.2).toReal

theorem decision_of_some {state : E.State} (t : E.Trace state)
    (joint : ∀ i, Option (E.Action i)) (legal : E.Legal state joint) (i : ι)
    (active : (joint i).isSome = true) : M.IsDecisionInfo i (M.infoOf i t) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp active
  refine ⟨⟨⟨state, t⟩, rfl⟩, legal.1, a, ?_⟩
  rw [← ha]
  exact (M.choicesOfLegal t ⟨joint, legal⟩ i).2

/-- The factors of a legal joint move in a supplied player enumeration.
Inactive players contribute no factor. -/
def jointCoordinates (players : List ι) {state : E.State} (t : E.Trace state)
    (joint : ∀ i, Option (E.Action i)) (legal : E.Legal state joint) :
    List M.ActionCoordinate :=
  players.filterMap fun i => if h : (joint i).isSome then
    some ⟨i, ⟨M.infoOf i t, M.decision_of_some t joint legal i h⟩,
      M.choicesOfLegal t ⟨joint, legal⟩ i⟩ else none

/-- An algebraic constant can be stored by its input identifier. Each history
has one chance factor per edge and one action factor per moving player. -/
def reachFactors {K : Type} (players : List ι)
    (chance : ∀ s, {j : ∀ i, Option (E.Action i) // E.Legal s j} → E.State → K) :
    {s : E.State} → E.Trace s → List (Sum K M.ActionCoordinate)
  | _, .start => []
  | target, .extend t j legal _ =>
      reachFactors players chance t ++
        (.inl (chance _ ⟨j, legal⟩ target) :: (M.jointCoordinates players t j legal).map Sum.inr)

/-- Multiply the constants and action weights in a history, counting repetitions. -/
def evalFactors {K V R : Type} [Monoid R] (constant : K → R) (x : V → R)
    (factors : List (Sum K V)) : R :=
  (factors.map (Sum.elim constant x)).prod

theorem jointCoordinates_prod [E.FiniteMovers] (players : List ι) (nodup : players.Nodup)
    (all : ∀ i, i ∈ players) (p : ∀ i, M.BehavioralPolicy i) {s : E.State} (t : E.Trace s)
    (j : ∀ i, Option (E.Action i)) (legal : E.Legal s j) :
    ((M.jointCoordinates players t j legal).map (M.actionWeights p)).prod =
      ((M.behavioralJoint p t legal.1) ⟨j, legal⟩).toReal := by
  classical
  let w := fun i => (p i (M.infoOf i t) (M.choicesOfLegal t ⟨j, legal⟩ i)).toReal
  have factors (xs : List ι) :
      ((M.jointCoordinates xs t j legal).map (M.actionWeights p)).prod = (xs.map w).prod := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases active : (j i).isSome = true
      · simp only [jointCoordinates, List.filterMap_cons, dite_eq_left active, List.map_cons,
          List.prod_cons]
        exact congrArg (w i * ·) ih
      · have off : ¬ E.active s i := by
          have localChoice := legal.2 i
          cases atI : j i with
          | none => rw [atI] at localChoice; exact localChoice
          | some a => simp [atI] at active
        have one : w i = 1 := M.choiceProb_eq_one_of_not_active p t ⟨j, legal⟩ off
        simpa only [jointCoordinates, List.filterMap_cons, dite_eq_right active, List.map_cons,
          List.prod_cons, one, one_mul] using ih
  rw [factors, M.behavioralJoint_prob_eq_prod]
  let domain : Finset ι := ⟨players, nodup⟩
  change _ = ∏ i ∈ E.movers s, w i
  have same : ∏ i ∈ domain, w i = (players.map w).prod := rfl
  rw [← same]
  symm
  apply Finset.prod_subset (fun i _ => all i)
  intro i _ outside
  exact M.choiceProb_eq_one_of_not_active p t ⟨j, legal⟩ fun h => outside (E.mem_movers.mpr h)

/-- Evaluating the emitted monomial at any behavioral profile gives the
actual probability of that history, including paths of probability zero. -/
theorem eval_reachFactors [E.FiniteMovers] {K : Type} (players : List ι)
    (nodup : players.Nodup) (all : ∀ i, i ∈ players)
    (chance : ∀ s, {j : ∀ i, Option (E.Action i) // E.Legal s j} → E.State → K)
    (constant : K → ℝ) (nature : ∀ s j z, constant (chance s j z) = ((E.step s j) z).toReal)
    (p : ∀ i, M.BehavioralPolicy i) {s : E.State} (t : E.Trace s) :
    evalFactors constant (M.actionWeights p) (M.reachFactors players chance t) =
      (M.historyReachWeight p ⟨s, t⟩).toReal := by
  induction t with
  | start =>
    simp [reachFactors, evalFactors, historyReachWeight, runBehavioral, runBehavioralFrom,
      Trace.length, ExecutionProtocol.initHistory]
  | extend prior j legal hit ih =>
    rw [M.historyReachProbability_extend]
    simp only [reachFactors, evalFactors, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, List.map_map, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr] at ih ⊢
    rw [ih, nature, M.jointCoordinates_prod players nodup all, stepProb]
    ring

end GameTheory.Protocol.InformationModel
