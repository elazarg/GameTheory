module

public import GameTheory.Analysis.Protocol.Finite.Trembles
public import GameTheory.Math.BoundedOrders
public import GameTheory.Math.MonomialLimits

@[expose] public section

/-! # Extracting one monomial perturbation for an entire assessment

Use one variable per action and one auxiliary variable per information site.
Along an approximating sequence the auxiliary variable is the probability of
reaching the site. Each posterior is a history monomial divided by that variable.
Extracting rates for all ratios at once forces histories in different information
sets to use the same action weights and orders. A posterior has a positive atom,
so the rate of each auxiliary variable is the minimum history order at its site.

For integer power sequences in finite extensive games, see Francesc Dilmé,
«A characterization of consistent assessments using power sequences of
strategy profiles», Proposition 4.2, DOI 10.1007/s00182-023-00874-z. Philip J.
Reny gives a Farkas proof and a finite bound on the powers in Remark 2.5 and
the appendix, DOI 10.1007/s00182-026-00997-z. Here a small rational witness
for the linear comparisons bounds both action orders and site minima while
keeping the same leading weights.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability Filter
open scoped Topology

variable {K A S : Type}

private def factors : List (K ⊕ A) → List (A ⊕ S)
  | [] => []
  | .inl _ :: xs => factors xs
  | .inr a :: xs => .inl a :: factors xs

private theorem factor_variables (c : K → ℝ) (x : A ⊕ S → ℝ) (xs : List (K ⊕ A)) :
    evalFactors c (fun a => x (.inl a)) xs =
      evalFactors c (fun _ => 1) xs * ((factors xs).map x).prod := by
  induction xs with
  | nil => simp [evalFactors, factors]
  | cons f fs ih =>
    cases f <;> simp only [evalFactors, List.map_cons, List.prod_cons, Sum.elim_inl,
      Sum.elim_inr, factors, one_mul] at ih ⊢ <;> rw [ih] <;> ring

private theorem sum_variables {R : Type} [AddMonoidWithOne R] (d : A ⊕ S → R)
    (order : A → ℕ) (eq : ∀ a, (order a : R) = d (.inl a)) (xs : List (K ⊕ A)) :
    ((factors xs).map d).sum = (trembleOrder order xs : R) := by
  induction xs with
  | nil => simp [factors, trembleOrder]
  | cons f fs ih =>
    cases f <;> simp only [factors, List.map_cons, List.sum_cons, Sum.elim_inl,
      Sum.elim_inr, trembleOrder, zero_add, Nat.cast_add, eq] at ih ⊢ <;> rw [ih]

private theorem length_factors (xs : List (K ⊕ A)) :
    (factors (S := S) xs).length ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a <;> simp only [factors, List.length_cons] <;> omega

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

private def rateNumerator (paths : E.History → List (K ⊕ M.ActionCoordinate)) :
    M.ActionCoordinate ⊕ M.BeliefCoordinate →
      List (M.ActionCoordinate ⊕ ((i : ι) × M.InformationSite i)) :=
  Sum.elim (fun v => [.inl v]) (fun b => factors (paths b.2.2.1))

private def rateDenominator :
    M.ActionCoordinate ⊕ M.BeliefCoordinate →
      List (M.ActionCoordinate ⊕ ((i : ι) × M.InformationSite i)) :=
  Sum.elim (fun _ => []) (fun b => [.inr ⟨b.1, b.2.1⟩])

variable [Finite ι] [Finite E.History]
  [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]

/-- A bound for every order and site minimum, determined solely by the number
of action, belief and site coordinates and the longest factor list. -/
def trembleOrderBound (paths : E.History → List (K ⊕ M.ActionCoordinate)) : ℕ :=
  let _ := Fintype.ofFinite E.History
  GameTheory.Math.orderBound (Nat.card (M.ActionCoordinate ⊕ M.BeliefCoordinate))
    (Nat.card (M.ActionCoordinate ⊕ ((i : ι) × M.InformationSite i)))
    (max 1 (Finset.univ.sup fun h => (paths h).length))

/-- A certificate can use bounded exponents without changing any weight,
action probability or posterior. This holds for rational and real witnesses. -/
theorem TrembleCertificate.exists_bounded_orders {R : Type} [Field R] [LinearOrder R]
    {paths : E.History → List (K ⊕ M.ActionCoordinate)} {value : K → R}
    {action : M.ActionCoordinate → R} {belief : M.BeliefCoordinate → R}
    {order : M.ActionCoordinate → ℕ} {weight : M.ActionCoordinate → R}
    {minimum : ∀ i, M.InformationSite i → ℕ}
    (cert : M.TrembleCertificate paths value action belief order weight minimum) :
    ∃ order' minimum', (∀ u, order' u ≤ M.trembleOrderBound paths) ∧
      (∀ i s, minimum' i s ≤ M.trembleOrderBound paths) ∧
      M.TrembleCertificate paths value action belief order' weight minimum' := by
  classical
  let _ := Fintype.ofFinite E.History
  let V := M.ActionCoordinate ⊕ ((i : ι) × M.InformationSite i)
  let I := M.ActionCoordinate ⊕ M.BeliefCoordinate
  let d : V → ℕ := Sum.elim order (fun s => minimum s.1 s.2)
  let L := max 1 (Finset.univ.sup fun h => (paths h).length)
  have nlen : ∀ i : I, (M.rateNumerator paths i).length ≤ L := by
    rintro (u | ⟨i, s, h⟩)
    · exact le_max_left _ _
    · exact (length_factors (paths h.1)).trans
        ((Finset.le_sup (f := fun k => (paths k).length)
          (Finset.mem_univ h.1)).trans (le_max_right _ _))
  have dlen : ∀ i : I, (M.rateDenominator i).length ≤ L := by
    rintro (u | b)
    · exact Nat.zero_le _
    · exact le_max_left _ _
  have lower : ∀ i : I, ((M.rateDenominator i).map d).sum ≤
      ((M.rateNumerator paths i).map d).sum := by
    rintro (u | ⟨i, s, h⟩)
    · exact Nat.zero_le _
    · simpa only [rateNumerator, rateDenominator, Sum.elim_inr, List.map_singleton,
        List.sum_singleton, sum_variables d order (fun _ => rfl), Nat.cast_id]
        using! cert.lower i s h
  obtain ⟨e, bound, same⟩ := GameTheory.Math.exists_bounded_orders
    (M.rateNumerator paths) M.rateDenominator d L nlen dlen lower
  let order' (u : M.ActionCoordinate) := e (.inl u)
  let minimum' i (s : M.InformationSite i) := e (.inr ⟨i, s⟩)
  have ties (u : M.ActionCoordinate) : order' u = 0 ↔ order u = 0 := by
    simpa only [rateNumerator, rateDenominator, Sum.elim_inl, List.map_singleton,
      List.sum_singleton, List.map_nil, List.sum_nil] using! (same (.inl u)).2
  have row i (s : M.InformationSite i) (h : M.InformationHistory i s.1) :
      minimum' i s ≤ trembleOrder order' (paths h.1) ∧
        (trembleOrder order' (paths h.1) = minimum' i s ↔
          trembleOrder order (paths h.1) = minimum i s) := by
    simpa only [rateNumerator, rateDenominator, Sum.elim_inr, List.map_singleton,
      List.sum_singleton, sum_variables d order (fun _ => rfl),
      sum_variables e order' (fun _ => rfl), Nat.cast_id] using! same (.inr ⟨i, s, h⟩)
  have mass i (s : M.InformationSite i) (h : M.InformationHistory i s.1) :
      leadingMass value weight order' (minimum' i s) (paths h.1) =
        leadingMass value weight order (minimum i s) (paths h.1) := by
    simp only [leadingMass, (row i s h).2]
  refine ⟨order', minimum', fun _ => bound _, fun _ _ => bound _, cert.positive, ?_,
    fun i s h => (row i s h).1, ?_, ?_⟩
  · intro u
    simpa only [ties] using cert.action_eq u
  · intro i s
    simpa only [mass] using cert.mass_pos i s
  · intro i s h
    simpa only [mass] using cert.posterior i s h

/-- The discrete part of the certificate ranges over explicit finite types.
The weights continue to range over the original field. -/
theorem exists_trembleCertificate_iff_bounded {R : Type} [Field R] [LinearOrder R]
    (paths : E.History → List (K ⊕ M.ActionCoordinate)) (value : K → R)
    (action : M.ActionCoordinate → R) (belief : M.BeliefCoordinate → R) :
    (∃ order weight minimum,
      M.TrembleCertificate paths value action belief order weight minimum) ↔
    ∃ (order : M.ActionCoordinate → Fin (M.trembleOrderBound paths + 1))
      (weight : M.ActionCoordinate → R)
      (minimum : ∀ i, M.InformationSite i → Fin (M.trembleOrderBound paths + 1)),
      M.TrembleCertificate paths value action belief
        (fun u => (order u).val) weight (fun i s => (minimum i s).val) := by
  constructor
  · rintro ⟨_, weight, _, cert⟩
    obtain ⟨order, minimum, bo, bm, bounded⟩ := cert.exists_bounded_orders M
    exact ⟨fun u => ⟨order u, Nat.lt_succ_of_le (bo u)⟩, weight,
      fun i s => ⟨minimum i s, Nat.lt_succ_of_le (bm i s)⟩, bounded⟩
  · rintro ⟨order, weight, minimum, cert⟩
    exact ⟨fun u => (order u).val, weight, fun i s => (minimum i s).val, cert⟩

variable [E.FiniteMovers]

/-- Every consistent assessment admits a single family of integer orders and
positive real weights for all its decision sites, including zero-reach sites.
The history factorization may use arbitrary indices for chance constants. -/
theorem BehavioralAssessment.IsSequentiallyConsistent.exists_trembleCertificate
    {a : M.BehavioralAssessment} {anti : M.DecisionInformationAntichain}
    (consistent : a.IsSequentiallyConsistent anti)
    (paths : E.History → List (K ⊕ M.ActionCoordinate)) (value : K → ℝ)
    (rep : ∀ p h, evalFactors value (M.actionWeights p) (paths h) =
      (M.historyReachWeight p h).toReal) :
    ∃ order weight minimum, M.TrembleCertificate paths value (M.actionWeights a.strategy)
      (M.beliefWeights a) order weight minimum := by
  classical
  let choices (i : ι) (s : M.InformationSite i) : Fintype (M.Choice i s.1) :=
    Fintype.ofFinite _
  obtain ⟨seq, good, converges⟩ := consistent
  let reach (n : ℕ) (h : E.History) :=
    evalFactors value (M.actionWeights (seq n).strategy) (paths h)
  have interior (n : ℕ) := (M.interiorBayes_iff anti a.strategy
    (fun x h => evalFactors value x (paths h)) rep ..).mpr
      ⟨seq n, (good n).1, (good n).2, rfl, rfl⟩
  have reach_pos (n : ℕ) (h : E.History) : 0 < reach n h := by
    unfold reach
    rw [rep]
    exact ENNReal.toReal_pos (M.historyReachWeight_pos_of_fullSupport
      (seq n).strategy (good n).1 h).ne'
      ((M.runBehavioral (seq n).strategy h.trace.length).apply_ne_top h)
  let Site := (i : ι) × M.InformationSite i
  let V := M.ActionCoordinate ⊕ Site
  let I := M.ActionCoordinate ⊕ M.BeliefCoordinate
  let mass (n : ℕ) (s : Site) :=
    ∑ h : M.InformationHistory s.1 s.2.1, reach n h.1
  have mass_pos (n : ℕ) (s : Site) : 0 < mass n s := by
    let : Nonempty (M.InformationHistory s.1 s.2.1) :=
      ⟨(a.belief s.1 s.2).support_nonempty.choose⟩
    exact Finset.sum_pos (fun h _ => reach_pos n h.1) Finset.univ_nonempty
  let path (n : ℕ) : V → ℝ := Sum.elim (M.actionWeights (seq n).strategy) (mass n)
  have path_pos (n : ℕ) (v : V) : 0 < path n v := by
    cases v with
    | inl u => exact (interior n).1 u
    | inr s => exact mass_pos n s
  let num : I → List V := M.rateNumerator paths
  let den : I → List V := M.rateDenominator
  let c : I → ℝ := Sum.elim (fun _ => 1)
    (fun b => evalFactors value (fun _ => 1) (paths b.2.2.1))
  let target : I → ℝ := Sum.elim (M.actionWeights a.strategy) (M.beliefWeights a)
  have coeff_pos (i : I) : 0 < c i := by
    cases i with
    | inl _ => exact one_pos
    | inr b =>
      have pos : 0 < c (.inr b) * ((num (.inr b)).map (path 0)).prod := by
        exact (reach_pos 0 b.2.2.1).trans_eq (factor_variables value (path 0) (paths b.2.2.1))
      apply pos_of_mul_pos_left pos
      apply le_of_lt
      apply List.prod_pos
      intro x hx
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact path_pos 0 v
  have limit (i : I) : Tendsto (fun n => c i * ((num i).map (path n)).prod /
      ((den i).map (path n)).prod) atTop (𝓝 (target i)) := by
    rcases i with ⟨i, s, u⟩ | ⟨i, s, h⟩
    · simp only [num, den, rateNumerator, rateDenominator, c, path, target, Sum.elim_inl,
        List.map_singleton,
        List.prod_singleton, List.map_nil, List.prod_nil, one_mul, div_one]
      exact (converges.strategy i s).toReal u
    · refine ((converges.belief i s).toReal h).congr' (Eventually.of_forall fun n => ?_)
      simp only [num, den, rateNumerator, rateDenominator, c, Sum.elim_inr,
        List.map_singleton, List.prod_singleton]
      rw [← factor_variables value (path n) (paths h.1)]
      exact (eq_div_iff (mass_pos n ⟨i, s⟩).ne').mpr ((interior n).2.2 i s h)
  obtain ⟨w, d, positive, rates⟩ :=
    GameTheory.Math.exists_monomial_rates (I := I) (V := V) num den c target path
      coeff_pos path_pos limit
  let order (u : M.ActionCoordinate) := (d (.inl u)).toNat
  let weight (u : M.ActionCoordinate) := w (.inl u)
  let minimum i (s : M.InformationSite i) := (d (.inr ⟨i, s⟩)).toNat
  have action (u : M.ActionCoordinate) :
      (order u : ℤ) = d (.inl u) ∧
        (if order u = 0 then weight u else 0) = M.actionWeights a.strategy u := by
    have row := rates (.inl u)
    simp only [num, den, rateNumerator, rateDenominator, c, target, Sum.elim_inl,
        List.map_singleton, List.map_nil,
      List.sum_nil, List.sum_singleton, List.prod_singleton, List.prod_nil, one_mul,
      div_one] at row
    by_cases pos : 0 < M.actionWeights a.strategy u
    · obtain ⟨zero, eq⟩ := row.1 pos
      simp [order, weight, zero, eq]
    · have strict := row.2 pos
      have zero := le_antisymm (le_of_not_gt pos) ENNReal.toReal_nonneg
      have ne : order u ≠ 0 := by unfold order; omega
      exact ⟨Int.toNat_of_nonneg strict.le, by rw [ite_eq_right ne, zero]⟩
  have atom i (s : M.InformationSite i) (h : M.InformationHistory i s.1) :
      (0 < (a.belief i s h).toReal →
        (trembleOrder order (paths h.1) : ℤ) = d (.inr ⟨i, s⟩) ∧
        evalFactors value weight (paths h.1) / w (.inr ⟨i, s⟩) = (a.belief i s h).toReal) ∧
      (¬ 0 < (a.belief i s h).toReal →
        d (.inr ⟨i, s⟩) < (trembleOrder order (paths h.1) : ℤ)) := by
    have row := rates (.inr ⟨i, s, h⟩)
    simp only [num, den, rateNumerator, rateDenominator, c, Sum.elim_inr,
        List.map_singleton, List.sum_singleton,
      List.prod_singleton, sum_variables d order (fun u => (action u).1),
      ← factor_variables value w (paths h.1)] at row
    exact row
  have minimum_eq i (s : M.InformationSite i) : (minimum i s : ℤ) = d (.inr ⟨i, s⟩) := by
    obtain ⟨h, support⟩ := (a.belief i s).support_nonempty
    have eq := ((atom i s h).1 (pmf_toReal_pos_iff.mpr support)).1
    exact Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans eq.le)
  have leading i (s : M.InformationSite i) (h : M.InformationHistory i s.1) :
      minimum i s ≤ trembleOrder order (paths h.1) ∧
        leadingMass value weight order (minimum i s) (paths h.1) =
          (a.belief i s h).toReal * w (.inr ⟨i, s⟩) := by
    have min_eq := minimum_eq i s
    by_cases pos : 0 < (a.belief i s h).toReal
    · obtain ⟨eq, ratio⟩ := (atom i s h).1 pos
      have same : trembleOrder order (paths h.1) = minimum i s := by omega
      exact ⟨same.ge, by
        rw [leadingMass, ite_eq_left same]
        exact (div_eq_iff (positive _).ne').mp ratio⟩
    · have strict := (atom i s h).2 pos
      have lt : minimum i s < trembleOrder order (paths h.1) := by omega
      have zero := le_antisymm (le_of_not_gt pos) ENNReal.toReal_nonneg
      exact ⟨lt.le, by rw [leadingMass, ite_eq_right lt.ne', zero, zero_mul]⟩
  have total i (s : M.InformationSite i) :
      ∑ h : M.InformationHistory i s.1, leadingMass value weight order (minimum i s) (paths h.1)
        = w (.inr ⟨i, s⟩) := by
    simp only [fun h => (leading i s h).2, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  refine ⟨order, weight, minimum, fun u => positive _, fun u => (action u).2,
    fun i s h => (leading i s h).1, ?_, ?_⟩
  · intro i s
    rw [total]
    exact positive _
  · intro i s h
    rw [total]
    exact (leading i s h).2.symm

/-- The finite certificate characterizes consistency of the specified assessment.
Its weights are real, and all tremble orders are natural numbers. -/
theorem consistent_iff_trembleCertificate (a : M.BehavioralAssessment)
    (anti : M.DecisionInformationAntichain)
    (paths : E.History → List (K ⊕ M.ActionCoordinate)) (value : K → ℝ)
    (rep : ∀ p h, evalFactors value (M.actionWeights p) (paths h) =
      (M.historyReachWeight p h).toReal) :
    a.IsSequentiallyConsistent anti ↔
      ∃ order weight minimum, M.TrembleCertificate paths value (M.actionWeights a.strategy)
        (M.beliefWeights a) order weight minimum := by
  classical
  let choices (i : ι) (s : M.InformationSite i) : Fintype (M.Choice i s.1) :=
    Fintype.ofFinite _
  constructor
  · exact fun h => h.exists_trembleCertificate M paths value rep
  · rintro ⟨_, _, _, cert⟩
    exact cert.isSequentiallyConsistent M anti rep

end GameTheory.Protocol.InformationModel
