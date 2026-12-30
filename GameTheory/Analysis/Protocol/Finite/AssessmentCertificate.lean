module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Finite.AssessmentRow
public import GameTheory.Analysis.Protocol.Finite.PureChoice
public import GameTheory.Analysis.Protocol.Finite.Trembles

@[expose] public section

/-! # Rational certificates for finite sequential equilibria with decision recall -/

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)]
  [DecidableEq ((i : ι) × M.InformationSite i)] [DecidableEq M.ActionCoordinate]

variable [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- Candidate coordinates and a common system of tremble orders and weights.
All fields use only finite indices and rational arithmetic. -/
structure RationalAssessmentWitness where
  /-- Proposed probability of each legal action. -/
  action : M.ActionCoordinate → ℚ
  /-- Proposed posterior probability of each history at a decision site. -/
  belief : M.BeliefCoordinate → ℚ
  /-- Exponent of each action in the common perturbation. -/
  order : M.ActionCoordinate → ℕ
  /-- Positive leading coefficient of each action. -/
  weight : M.ActionCoordinate → ℚ
  /-- Least history exponent at each decision site. -/
  minimum : ∀ i, M.InformationSite i → ℕ

variable (table : ChanceTable E K) (value : K → ℚ) (fuel : ℕ) (payoff : ι → E.History → ℚ)

/-- The primitive tests on a rational witness, including one payoff inequality per
choice at every genuine decision site. -/
def RationalAssessmentWitness.Valid (w : M.RationalAssessmentWitness)
    : Prop :=
  (∀ i s, ∑ c, w.action ⟨i, s, c⟩ = 1) ∧
  (∀ v, 0 ≤ w.belief v) ∧ (∀ i s, ∑ h, w.belief ⟨i, s, h⟩ = 1) ∧
  M.TrembleCertificate (fun h => M.reachFactors table.players table.chance h.trace)
    value w.action w.belief w.order w.weight w.minimum ∧
  ∀ i (s : M.InformationSite i) c,
    M.continuationScore table value (M.pureChoiceWeights w.action ⟨i, s, c⟩) w.belief s
        fuel (payoff i) ≤ M.continuationScore table value w.action w.belief s fuel (payoff i)

/-- Form the same local test consumed by the indexed rational verifier, using
the actual legal history factors of the protocol. -/
def RationalAssessmentWitness.row (w : M.RationalAssessmentWitness) (i : ι)
    (s : M.InformationSite i) : AssessmentRow (M.Choice i s.1) (M.InformationHistory i s.1) where
  action c := w.action ⟨i, s, c⟩
  order c := w.order ⟨i, s, c⟩
  weight c := w.weight ⟨i, s, c⟩
  belief h := w.belief ⟨i, s, h⟩
  historyOrder h := trembleOrder w.order (M.reachFactors table.players table.chance h.1.trace)
  coefficient h := evalFactors value w.weight (M.reachFactors table.players table.chance h.1.trace)
  minimum := w.minimum i s
  score := M.continuationScore table value w.action w.belief s fuel (payoff i)
  pureScore c := M.continuationScore table value (M.pureChoiceWeights w.action ⟨i, s, c⟩)
    w.belief s fuel (payoff i)

omit [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)] in
theorem RationalAssessmentWitness.valid_iff_rows (w : M.RationalAssessmentWitness) :
    w.Valid M table value fuel payoff ↔ ∀ i s, (w.row M table value fuel payoff i s).Valid := by
  constructor
  · rintro ⟨total, pos, norm, tr, opt⟩ i s
    exact ⟨total i s, fun _ => tr.positive _, fun _ => tr.action_eq _, fun _ => pos _, norm i s,
      tr.lower i s, tr.mass_pos i s, tr.posterior i s, opt i s⟩
  · intro pass
    exact ⟨fun i s => (pass i s).action_total, fun ⟨i, s, h⟩ => (pass i s).belief_nonneg h,
      fun i s => (pass i s).belief_total,
      ⟨fun ⟨i, s, c⟩ => (pass i s).weight_pos c, fun ⟨i, s, c⟩ => (pass i s).action_eq c,
        fun i s => (pass i s).lower, fun i s => (pass i s).mass_pos,
        fun i s => (pass i s).posterior⟩, fun i s => (pass i s).optimal⟩

instance RationalAssessmentWitness.decidableValid
    [Fintype ι] [∀ i, Fintype (M.InformationSite i)] (w : M.RationalAssessmentWitness) :
    Decidable (w.Valid M table value fuel payoff) :=
  decidable_of_iff _ (w.valid_iff_rows M table value fuel payoff).symm

private theorem cast_evalFactors {V : Type} (x : V → ℚ) (fs : List (K ⊕ V)) :
    ((evalFactors value x fs : ℚ) : ℝ) =
      evalFactors (fun k => (value k : ℝ)) (fun v => (x v : ℝ)) fs := by
  induction fs with
  | nil => simp [evalFactors]
  | cons f fs ih =>
    cases f <;> simp only [evalFactors, List.map_cons, List.prod_cons, Sum.elim_inl,
      Sum.elim_inr, Rat.cast_mul] at ih ⊢ <;> rw [ih]

private theorem cast_leadingMass {V : Type} (x : V → ℚ) (o : V → ℕ) (m : ℕ) (fs : List (K ⊕ V)) :
    ((leadingMass value x o m fs : ℚ) : ℝ) =
      leadingMass (fun k => (value k : ℝ)) (fun v => (x v : ℝ)) o m fs := by
  unfold leadingMass
  split <;> simp [cast_evalFactors]

omit [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)] [DecidableEq M.ActionCoordinate]
  [DecidableEq ((i : ι) × M.InformationSite i)]
  [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)] in
private theorem cast_score (x : M.ActionCoordinate → ℚ) (y : M.BeliefCoordinate → ℚ)
    {i : ι} (s : M.InformationSite i) :
    ((M.continuationScore table value x y s fuel (payoff i) : ℚ) : ℝ) =
      M.continuationScore table (fun k => (value k : ℝ)) (fun v => (x v : ℝ))
        (fun v => (y v : ℝ)) s fuel (fun h => (payoff i h : ℝ)) := by
  simp only [continuationScore, Rat.cast_sum, Rat.cast_mul]
  have castMono (fs : Option (List (K ⊕ M.ActionCoordinate))) :
      ((evalMonomial value x fs : ℚ) : ℝ) =
        evalMonomial (fun k => (value k : ℝ)) (fun v => (x v : ℝ)) fs := by
    cases fs <;> simp [evalMonomial, cast_evalFactors]
  simp only [castMono]

variable [Finite ι] [E.FiniteMovers]

omit [∀ i, DecidableEq (M.InfoState i)] in
/-- The finite tests certify every assessment with the submitted coordinates,
regardless of the policies' values outside decision sites. -/
theorem RationalAssessmentWitness.equilibrium_of_weights
    (w : M.RationalAssessmentWitness) (valid : w.Valid M table value fuel payoff)
    (nature : table.Represents fun k => (value k : ℝ))
    (hrecall : M.DecisionRecall) (bounded : E.BoundedHorizon fuel) (a : M.BehavioralAssessment)
    (ax : M.actionWeights a.strategy = fun v => (w.action v : ℝ))
    (bys : M.beliefWeights a = fun v => (w.belief v : ℝ)) :
    a.IsSequentialEquilibrium hrecall.decisionInformationAntichain bounded.wellFoundedHistories
      (fun i h => (payoff i h : ℝ)) := by
  classical
  obtain ⟨_, _, _, tremble, optimal⟩ := valid
  let paths (h : E.History) := M.reachFactors table.players table.chance h.trace
  have realCert : M.TrembleCertificate paths (fun k => (value k : ℝ)) (fun v => (w.action v : ℝ))
      (fun v => (w.belief v : ℝ)) w.order (fun v => (w.weight v : ℝ)) w.minimum := by
    constructor
    · intro v; exact_mod_cast tremble.positive v
    · intro v
      simpa only [apply_ite Rat.cast, Rat.cast_zero] using
        congrArg ((↑) : ℚ → ℝ) (tremble.action_eq v)
    · exact tremble.lower
    · intro i s
      simp only [← cast_leadingMass, ← Rat.cast_sum]
      exact_mod_cast tremble.mass_pos i s
    · intro i s h
      simp only [← cast_leadingMass, ← Rat.cast_sum, ← Rat.cast_mul]
      exact_mod_cast tremble.posterior i s h
  rw [← ax, ← bys] at realCert
  have consistent := realCert.isSequentiallyConsistent M hrecall.decisionInformationAntichain
    fun p h => M.eval_reachFactors table.players table.nodup table.complete
      table.chance (fun k => (value k : ℝ)) nature p h.trace
  refine (M.sequentialEquilibrium_iff_pureChoiceScores table (fun k => (value k : ℝ)) nature a
    hrecall bounded.wellFoundedHistories bounded _).mpr ⟨consistent, ?_⟩
  intro i s c
  rw [ax, bys]
  have castPure : (fun v => ((M.pureChoiceWeights w.action ⟨i, s, c⟩ v : ℚ) : ℝ)) =
      M.pureChoiceWeights (fun v => (w.action v : ℝ)) ⟨i, s, c⟩ := by
    funext v
    simp [pureChoiceWeights, apply_ite Rat.cast]
  rw [← castPure, ← cast_score, ← cast_score]
  exact_mod_cast optimal i s c

omit [∀ i, DecidableEq (M.InfoState i)] in
/-- Passing the finite rational tests constructs an actual sequential equilibrium
with exactly the submitted action and belief coordinates. -/
theorem RationalAssessmentWitness.exists_equilibrium
    (w : M.RationalAssessmentWitness) (valid : w.Valid M table value fuel payoff)
    (nature : table.Represents fun k => (value k : ℝ))
    (hrecall : M.DecisionRecall) (bounded : E.BoundedHorizon fuel)
    (fallback : ∀ i, M.BehavioralPolicy i) :
    ∃ a : M.BehavioralAssessment,
      M.actionWeights a.strategy = (fun v => (w.action v : ℝ)) ∧
      M.beliefWeights a = (fun v => (w.belief v : ℝ)) ∧
      a.IsSequentialEquilibrium hrecall.decisionInformationAntichain bounded.wellFoundedHistories
        (fun i h => (payoff i h : ℝ)) := by
  have ⟨total, beliefPos, beliefTotal, tremble, _⟩ := valid
  have actionPos v : 0 ≤ w.action v := by
    rw [← tremble.action_eq v]
    split <;> first | exact (tremble.positive v).le | exact le_rfl
  have norm i s : ∑ c, (w.action ⟨i, s, c⟩ : ℝ) = 1 := by exact_mod_cast total i s
  obtain ⟨a, ax, bys⟩ := (M.exists_assessment_iff fallback (fun v => (w.action v : ℝ))
    (fun v => (w.belief v : ℝ))).mpr ⟨⟨fun v => by dsimp; exact_mod_cast actionPos v, norm⟩,
      fun v => by exact_mod_cast beliefPos v, fun i s => by exact_mod_cast beliefTotal i s⟩
  exact ⟨a, ax, bys, w.equilibrium_of_weights M table value fuel payoff valid nature
    hrecall bounded a ax bys⟩

end GameTheory.Protocol.InformationModel
