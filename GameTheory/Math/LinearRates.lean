module

public import GameTheory.Math.LinearInequality
public import GameTheory.Math.ListCounts
public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Integer orders for a finite family of linear rates

When integer linear forms along one path have finite limits or tend to negative
infinity, one real vector realizes all finite limits. A common integer direction
annihilates those forms and is strictly positive on all the divergent ones.
-/

namespace GameTheory.Math

open Filter
open scoped Topology

private theorem exact_linear_limits {I : Type*} {V : Type*} [Fintype V]
    (A : I → V → ℤ) (target : I → ℝ) (path : ℕ → V → ℝ)
    (fixed : ∀ i, Tendsto (fun n => ∑ v, (A i v : ℝ) * path n v) atTop (𝓝 (target i))) :
    ∃ y : V → ℝ, ∀ i, ∑ v, (A i v : ℝ) * y v = target i := by
  let M : Matrix I V ℝ := Matrix.of fun i v => (A i v : ℝ)
  have convergence : Tendsto (fun n => M.mulVecLin (path n)) atTop (𝓝 target) :=
    tendsto_pi_nhds.mpr fixed
  have closed := M.mulVecLin.range.isClosed_of_finiteDimensional
  obtain ⟨y, realized⟩ := closed.mem_of_tendsto convergence
    (Eventually.of_forall fun n => ⟨path n, rfl⟩)
  exact ⟨y, fun i => congrFun realized i⟩

/-- Any Farkas obstruction to the required rates would give an identically zero
linear form along the path with an arbitrarily negative upper bound. -/
private theorem rational_rates {I : Type*} {V : Type*} [Fintype I] [Fintype V]
    (A : I → V → ℤ) (b : I → ℤ) (offset : I → ℝ) (path : ℕ → V → ℝ)
    (bounds : ∀ t : ℝ, ∀ i, ∀ᶠ n in atTop,
      ∑ v, (A i v : ℝ) * path n v ≤ offset i - (b i : ℝ) * t) :
    ∃ x : V → ℚ, ∀ i, (b i : ℚ) ≤ ∑ v, (A i v : ℚ) * x v := by
  apply (LinearInequality.exists_solution_iff_no_certificate
    (fun i v => (A i v : ℚ)) (fun i => (b i : ℚ))).mpr
  rintro ⟨u, nonnegative, annihilates, positive⟩
  have nonneg (i : I) : 0 ≤ (u i : ℝ) := by exact_mod_cast nonnegative i
  have zero (v : V) : ∑ i, (u i : ℝ) * (A i v : ℝ) = 0 := by
    exact_mod_cast annihilates v
  let c := ∑ i, (u i : ℝ) * offset i
  let d := ∑ i, (u i : ℝ) * (b i : ℝ)
  have pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast positive
  let t := (c + 1) / d
  obtain ⟨n, all⟩ := (eventually_all.mpr (bounds t)).exists
  have bound : 0 ≤ c - d * t := by
    calc
      0 = ∑ v, (∑ i, (u i : ℝ) * (A i v : ℝ)) * path n v := by simp [zero]
      _ = ∑ i, (u i : ℝ) * (∑ v, (A i v : ℝ) * path n v) :=
        (Matrix.dotProduct_mulVec (fun i => (u i : ℝ))
          (Matrix.of fun i v => (A i v : ℝ)) (path n)).symm
      _ ≤ ∑ i, (u i : ℝ) * (offset i - (b i : ℝ) * t) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (all i) (nonneg i)
      _ = c - d * t := by
        simp only [c, d, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [show d * t = c + 1 from mul_div_cancel₀ _ pos.ne'] at bound
  linarith

/-- Clearing the common denominator can only improve a nonnegative lower bound. -/
private theorem integer_rates {I : Type*} {V : Type*} [Fintype V]
    (A : I → V → ℤ) (b : I → ℤ) (nonneg : ∀ i, 0 ≤ b i)
    (x : V → ℚ) (meets : ∀ i, (b i : ℚ) ≤ ∑ v, (A i v : ℚ) * x v) :
    ∃ o : V → ℤ, ∀ i, b i ≤ ∑ v, A i v * o v := by
  let M : Matrix V Unit ℚ := Matrix.of fun v _ => x v
  have one : (1 : ℚ) ≤ M.den := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr M.den_ne_zero
  have pos := zero_lt_one.trans_le one
  have num (v : V) : (M.num v () : ℚ) = x v * M.den :=
    (div_eq_iff pos.ne').mp (M.num_div_den v ())
  refine ⟨fun v => M.num v (), fun i => ?_⟩
  have scaled : (b i : ℚ) ≤ ∑ v, (A i v : ℚ) * (M.num v () : ℚ) := by
    calc
      _ ≤ (b i : ℚ) * M.den := le_mul_of_one_le_right (by exact_mod_cast nonneg i) one
      _ ≤ (∑ v, (A i v : ℚ) * x v) * M.den := mul_le_mul_of_nonneg_right (meets i) pos.le
      _ = _ := by simp only [Finset.sum_mul, mul_assoc, num]
  exact_mod_cast scaled

/-- Stable rows enter with both signs and zero right-hand side. Each divergent
row needs only one sign and gets a unit lower bound. -/
private theorem integer_direction {I : Type*} {V : Type*} [Fintype I] [Fintype V]
    (A : I → V → ℤ) (stable : I → Prop) (target : I → ℝ) (path : ℕ → V → ℝ)
    (fixed : ∀ i, stable i → Tendsto
      (fun n => ∑ v, (A i v : ℝ) * path n v) atTop (𝓝 (target i)))
    (vanish : ∀ i, ¬ stable i → Tendsto
      (fun n => ∑ v, (A i v : ℝ) * path n v) atTop atBot) :
    ∃ o : V → ℤ, ∀ i, (stable i → ∑ v, A i v * o v = 0) ∧
      (¬ stable i → 0 < ∑ v, A i v * o v) := by
  classical
  let row : I ⊕ {i // stable i} → V → ℤ := Sum.elim A fun i v => -A i.1 v
  let rhs : I ⊕ {i // stable i} → ℤ :=
    Sum.elim (fun i => if stable i then 0 else 1) (fun _ => 0)
  let bound : I ⊕ {i // stable i} → ℝ :=
    Sum.elim (fun i => if stable i then target i + 1 else 0) (fun i => -target i.1 + 1)
  have bounds (t : ℝ) : ∀ r, ∀ᶠ n in atTop,
      ∑ v, (row r v : ℝ) * path n v ≤ bound r - (rhs r : ℝ) * t := by
    rintro (i | i)
    · by_cases h : stable i
      · simpa [row, rhs, bound, h] using
          (fixed i h).eventually (ge_mem_nhds (lt_add_one (target i)))
      · simpa [row, rhs, bound, h] using
          (vanish i h).eventually (eventually_le_atBot (-t))
    · simpa [row, rhs, bound, Finset.sum_neg_distrib] using
        (fixed i.1 i.2).neg.eventually (ge_mem_nhds (lt_add_one (-target i.1)))
  have nonneg : ∀ r, 0 ≤ rhs r := by
    rintro (i | i)
    · by_cases h : stable i <;> simp [rhs, h]
    · simp [rhs]
  obtain ⟨x, hx⟩ := rational_rates row rhs bound path bounds
  obtain ⟨o, ho⟩ := integer_rates row rhs nonneg x hx
  refine ⟨o, fun i => ⟨fun h => le_antisymm ?_ ?_, fun h => ?_⟩⟩
  · simpa [row, rhs, Finset.sum_neg_distrib] using ho (.inr ⟨i, h⟩)
  · simpa [row, rhs, h] using ho (.inl i)
  · exact zero_lt_one.trans_le (by simpa [row, rhs, h] using ho (.inl i))

/-- Finite limits of differences of list sums can all be matched by a single
assignment. There are also common integer orders that tie exactly those pairs
and make the numerator order higher on every pair tending to negative infinity. -/
theorem exists_integer_orders_of_limits {I : Type*} {V : Type*} [Finite I] [Finite V]
    (num den : I → List V) (stable : I → Prop) (target : I → ℝ) (path : ℕ → V → ℝ)
    (fixed : ∀ i, stable i → Tendsto
      (fun n => ((num i).map (path n)).sum - ((den i).map (path n)).sum) atTop (𝓝 (target i)))
    (vanish : ∀ i, ¬ stable i → Tendsto
      (fun n => ((num i).map (path n)).sum - ((den i).map (path n)).sum) atTop atBot) :
    (∃ y : V → ℝ, ∀ i, stable i → ((num i).map y).sum - ((den i).map y).sum = target i) ∧
    ∃ o : V → ℤ, ∀ i, (stable i → ((num i).map o).sum = ((den i).map o).sum) ∧
      (¬ stable i → ((den i).map o).sum < ((num i).map o).sum) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite V
  let A (i : I) (v : V) : ℤ := ((num i).count v : ℤ) - (den i).count v
  have eval {R : Type} [Ring R] (i : I) (x : V → R) :
      ∑ v, (A i v : R) * x v = ((num i).map x).sum - ((den i).map x).sum := by
    simp only [A, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      sum_list_by_count]
  constructor
  · obtain ⟨y, hy⟩ := exact_linear_limits (fun i : {i // stable i} => A i.1)
      (fun i => target i.1) path (fun i => by simpa only [eval] using fixed i.1 i.2)
    exact ⟨y, fun i h => (eval i y).symm.trans (hy ⟨i, h⟩)⟩
  · obtain ⟨o, ho⟩ := integer_direction A stable target path
      (fun i h => by simpa only [eval] using fixed i h)
      (fun i h => by simpa only [eval] using vanish i h)
    refine ⟨o, fun i => ?_⟩
    have order := eval i o
    simp only [Int.cast_id] at order
    simpa only [order, sub_eq_zero, sub_pos] using ho i

end GameTheory.Math
