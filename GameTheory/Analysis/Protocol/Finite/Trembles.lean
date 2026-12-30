module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Finite.Consistency

@[expose] public section

/-! # Finite certificates for off-path posteriors from a common monomial tremble -/

namespace GameTheory.Protocol.InformationModel

open Filter
open scoped Topology

/-- The exponent of a history is the sum of the exponents of its action factors. -/
def trembleOrder {K V : Type} (order : V → ℕ) (factors : List (K ⊕ V)) : ℕ :=
  (factors.map (Sum.elim (fun _ => 0) order)).sum

/-- After division by the common power for a fiber, higher-order histories vanish. -/
def leadingMass {K V R : Type} [MonoidWithZero R] (value : K → R) (weight : V → R)
    (order : V → ℕ) (minimum : ℕ) (factors : List (K ⊕ V)) : R :=
  if trembleOrder order factors = minimum then evalFactors value weight factors else 0

private theorem evalFactors_scale {K V : Type} (value : K → ℝ) (weight : V → ℝ)
    (order : V → ℕ) (t : ℝ) (factors : List (K ⊕ V)) :
    evalFactors value (fun v => t ^ order v * weight v) factors =
      t ^ trembleOrder order factors * evalFactors value weight factors := by
  induction factors with
  | nil => simp [trembleOrder, evalFactors]
  | cons f fs ih =>
    cases f <;> simp only [evalFactors, List.map_cons, List.prod_cons, Sum.elim_inl,
      Sum.elim_inr, trembleOrder, List.sum_cons, zero_add, pow_add] at ih ⊢ <;> rw [ih] <;> ring

private theorem tendsto_evalFactors {K V : Type} (value : K → ℝ) {f : ℕ → V → ℝ} {g : V → ℝ}
    (lim : ∀ v, Tendsto (fun n => f n v) atTop (𝓝 (g v))) (fs : List (K ⊕ V)) :
    Tendsto (fun n => evalFactors value (f n) fs) atTop (𝓝 (evalFactors value g fs)) := by
  induction fs with
  | nil => exact tendsto_const_nhds
  | cons a fs ih =>
    cases a with
    | inl k => exact tendsto_const_nhds.mul ih
    | inr v => exact (lim v).mul ih

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- Finite tests for the posterior of a normalized monomial perturbation. One order
and positive weight per action serve every site. Each fiber supplies a lower bound
on its history orders and must have strictly positive surviving mass. -/
structure TrembleCertificate {R : Type} [Field R] [LinearOrder R]
    (paths : E.History → List (K ⊕ M.ActionCoordinate)) (value : K → R)
    (action : M.ActionCoordinate → R) (belief : M.BeliefCoordinate → R)
    (order : M.ActionCoordinate → ℕ) (weight : M.ActionCoordinate → R)
    (minimum : ∀ i, M.InformationSite i → ℕ) : Prop where
  positive : ∀ v, 0 < weight v
  action_eq : ∀ v, (if order v = 0 then weight v else 0) = action v
  lower : ∀ i s (h : M.InformationHistory i s.1),
    minimum i s ≤ trembleOrder order (paths h.1)
  mass_pos : ∀ i s, 0 < ∑ h : M.InformationHistory i s.1,
    leadingMass value weight order (minimum i s) (paths h.1)
  posterior : ∀ i s (h : M.InformationHistory i s.1),
    belief ⟨i, s, h⟩ * (∑ k : M.InformationHistory i s.1,
      leadingMass value weight order (minimum i s) (paths k.1)) =
      leadingMass value weight order (minimum i s) (paths h.1)

variable [Finite ι] [Finite E.History]

/-- The certificate supplies one fully mixed Bayesian approximation to all the
specified rows at every accuracy, including fibers of zero equilibrium reach.

Normalize each action row after multiplying its weights by powers of the same
positive parameter. Each row normalizer tends to one. In a belief fiber, divide
all reaches by the common minimum power. Only the leading coefficients survive
in the limit, and their sum is strictly positive by the certificate. -/
theorem TrembleCertificate.approximates
    {paths : E.History → List (K ⊕ M.ActionCoordinate)} {value : K → ℝ}
    {action : M.ActionCoordinate → ℝ} {belief : M.BeliefCoordinate → ℝ}
    {order : M.ActionCoordinate → ℕ} {weight : M.ActionCoordinate → ℝ}
    {minimum : ∀ i, M.InformationSite i → ℕ}
    (cert : M.TrembleCertificate paths value action belief order weight minimum)
    (total : ∀ i s, ∑ c, action ⟨i, s, c⟩ = 1) (ε : ℝ) (pos : 0 < ε) :
    ∃ x y, M.InteriorBayes (fun z h => evalFactors value z (paths h)) x y ∧
      (∀ v, |x v - action v| < ε) ∧ (∀ v, |y v - belief v| < ε) := by
  classical
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have tpos (n) : 0 < t n := by dsimp [t]; positivity
  have vanish : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let term (n : ℕ) (v : M.ActionCoordinate) := t n ^ order v * weight v
  have termLim (v) : Tendsto (fun n => term n v) atTop (𝓝 (action v)) := by
    rw [← cert.action_eq v]
    by_cases h : order v = 0
    · simp [term, h]
    · simpa [term, h] using (vanish.pow (order v)).mul_const (weight v)
  let normalizer (n i) (s : M.InformationSite i) := ∑ c, term n ⟨i, s, c⟩
  have normLim i s : Tendsto (fun n => normalizer n i s) atTop (𝓝 1) := by
    simpa only [normalizer, ← total i s] using
      tendsto_finsetSum Finset.univ (fun c _ => termLim ⟨i, s, c⟩)
  let residual (n) (v : M.ActionCoordinate) := weight v / normalizer n v.1 v.2.1
  have resLim v : Tendsto (fun n => residual n v) atTop (𝓝 (weight v)) := by
    simpa only [residual, ← Pi.div_def, div_one] using
      (tendsto_const_nhds (x := weight v)).div (normLim v.1 v.2.1) one_ne_zero
  let x (n) (v : M.ActionCoordinate) := t n ^ order v * residual n v
  have xeq n v : x n v = term n v / normalizer n v.1 v.2.1 := by
    dsimp only [x, term, residual]; ring
  have xlim v : Tendsto (fun n => x n v) atTop (𝓝 (action v)) := by
    simpa only [xeq, ← Pi.div_def, div_one] using (termLim v).div (normLim v.1 v.2.1) one_ne_zero
  let numerator (n) (v : M.BeliefCoordinate) :=
    t n ^ (trembleOrder order (paths v.2.2.1) - minimum v.1 v.2.1) *
      evalFactors value (residual n) (paths v.2.2.1)
  let mass (v : M.BeliefCoordinate) :=
    leadingMass value weight order (minimum v.1 v.2.1) (paths v.2.2.1)
  have numLim (v) : Tendsto (fun n => numerator n v) atTop (𝓝 (mass v)) := by
    have h := cert.lower v.1 v.2.1 v.2.2
    have lim := (vanish.pow (trembleOrder order (paths v.2.2.1) - minimum v.1 v.2.1)).mul
      (tendsto_evalFactors value resLim (paths v.2.2.1))
    by_cases eq : trembleOrder order (paths v.2.2.1) = minimum v.1 v.2.1
    · simpa [numerator, mass, leadingMass, eq] using lim
    · have ne := Nat.ne_of_gt (Nat.sub_pos_of_lt (lt_of_le_of_ne h (Ne.symm eq)))
      simpa [numerator, mass, leadingMass, eq, ne] using lim
  let denom n i (s : M.InformationSite i) := ∑ h, numerator n ⟨i, s, h⟩
  have denLim i s : Tendsto (fun n => denom n i s) atTop (𝓝 (∑ h, mass ⟨i, s, h⟩)) :=
    tendsto_finsetSum Finset.univ fun h _ => numLim ⟨i, s, h⟩
  let y n (v : M.BeliefCoordinate) := numerator n v / denom n v.1 v.2.1
  have ylim (v) : Tendsto (fun n => y n v) atTop (𝓝 (belief v)) := by
    have eq := (eq_div_iff (cert.mass_pos v.1 v.2.1).ne').mpr (cert.posterior v.1 v.2.1 v.2.2)
    rw [eq]
    exact (numLim v).div (denLim v.1 v.2.1) (cert.mass_pos v.1 v.2.1).ne'
  have eventuallyPos : ∀ᶠ n in atTop, ∀ i s, 0 < denom n i s :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      (denLim i s).eventually (lt_mem_nhds (cert.mass_pos i s))
  have xs := eventually_all_abs_sub_lt (f := x) (g := action) xlim pos
  have ys := eventually_all_abs_sub_lt (f := y) (g := belief) ylim pos
  obtain ⟨n, denPos, xa, yb⟩ := (eventuallyPos.and (xs.and ys)).exists
  refine ⟨x n, y n, ⟨?_, ?_, ?_⟩, xa, yb⟩
  · intro v
    rw [xeq]
    apply div_pos (mul_pos (pow_pos (tpos n) _) (cert.positive v))
    let : Nonempty (M.Choice v.1 v.2.1.1) := ⟨v.2.2⟩
    exact Finset.sum_pos (fun c _ => mul_pos (pow_pos (tpos n) _) (cert.positive _))
      Finset.univ_nonempty
  · intro i s
    have ne : normalizer n i s ≠ 0 := by
      let : Nonempty (M.Choice i s.1) := s.nonempty_choice
      exact ne_of_gt (Finset.sum_pos (fun c _ =>
        mul_pos (pow_pos (tpos n) _) (cert.positive ⟨i, s, c⟩)) Finset.univ_nonempty)
    simp only [xeq, ← Finset.sum_div]
    exact div_self ne
  · intro i s h
    have factor (k : M.InformationHistory i s.1) :
        evalFactors value (x n) (paths k.1) = t n ^ minimum i s * numerator n ⟨i, s, k⟩ := by
      rw [evalFactors_scale]
      dsimp only [numerator]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (cert.lower i s k)]
    simp only [factor, ← Finset.mul_sum]
    change (numerator n _ / denom n i s) * (_ * denom n i s) = _
    field_simp [(denPos i s).ne']

/-- A common monomial tremble certifies sequential consistency whenever the
history monomials compute the protocol's reach probabilities. -/
theorem TrembleCertificate.isSequentiallyConsistent [E.FiniteMovers]
    {paths : E.History → List (K ⊕ M.ActionCoordinate)} {value : K → ℝ}
    {a : M.BehavioralAssessment}
    {order : M.ActionCoordinate → ℕ} {weight : M.ActionCoordinate → ℝ}
    {minimum : ∀ i, M.InformationSite i → ℕ}
    (cert : M.TrembleCertificate paths value (M.actionWeights a.strategy) (M.beliefWeights a)
      order weight minimum)
    (anti : M.DecisionInformationAntichain)
    (rep : ∀ p h, evalFactors value (M.actionWeights p) (paths h) =
      (M.historyReachWeight p h).toReal) :
    a.IsSequentiallyConsistent anti := by
  apply (M.consistent_iff_finite_constraints a anti
    (fun x h => evalFactors value x (paths h)) rep).mpr
  exact cert.approximates M ((M.normalizedRows_iff a.strategy _).mpr ⟨_, rfl⟩).2

end GameTheory.Protocol.InformationModel
