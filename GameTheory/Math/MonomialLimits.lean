module

/-
# Positive monomial ratios along a common path

After dividing out the positive coefficients, logarithms turn each ratio into
a difference of sums. Positive limits give finite linear equations, and zero
limits give strict inequalities for the orders. Exponentiating a common
solution of the equations recovers the leading weights.
-/

public import GameTheory.Math.LinearRates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

@[expose] public section

namespace GameTheory.Math

open Filter
open scoped Topology

/-- A finite family of limiting ratios has a common certificate. Equal orders
retain the positive limits, and a strictly higher numerator order accounts
for each vanishing ratio. Repeated variables count with multiplicity. -/
theorem exists_monomial_rates {I : Type*} {V : Type*} [Finite I] [Finite V]
    (num den : I → List V) (c target : I → ℝ) (path : ℕ → V → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ n v, 0 < path n v)
    (lim : ∀ i, Tendsto (fun n => c i * ((num i).map (path n)).prod /
      ((den i).map (path n)).prod) atTop (𝓝 (target i))) :
    ∃ (w : V → ℝ) (o : V → ℤ), (∀ v, 0 < w v) ∧ ∀ i,
      (0 < target i → ((num i).map o).sum = ((den i).map o).sum ∧
        c i * ((num i).map w).prod / ((den i).map w).prod = target i) ∧
      (¬ 0 < target i → ((den i).map o).sum < ((num i).map o).sum) := by
  let ratio (i : I) (n : ℕ) :=
    ((num i).map (path n)).prod / ((den i).map (path n)).prod
  have positive (l : List V) (n : ℕ) : ∀ x ∈ l.map (path n), 0 < x := by
    intro x h
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hx n v
  have prod_pos (l : List V) (n : ℕ) : 0 < (l.map (path n)).prod :=
    List.prod_pos (positive l n)
  have ratio_pos (i : I) (n : ℕ) : 0 < ratio i n :=
    div_pos (prod_pos _ _) (prod_pos _ _)
  have limit (i : I) : Tendsto (ratio i) atTop (𝓝 (target i / c i)) := by
    refine ((lim i).div_const (c i)).congr' (Eventually.of_forall fun n => ?_)
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (hc i).ne']
  have logs (i : I) (n : ℕ) :
      Real.log (ratio i n) = ((num i).map (Real.log ∘ path n)).sum -
        ((den i).map (Real.log ∘ path n)).sum := by
    unfold ratio
    rw [Real.log_div (prod_pos _ _).ne' (prod_pos _ _).ne',
      Real.log_list_prod (fun x h => (positive _ _ x h).ne'),
      Real.log_list_prod (fun x h => (positive _ _ x h).ne'), List.map_map, List.map_map]
  obtain ⟨⟨y, weights⟩, ⟨o, orders⟩⟩ := exists_integer_orders_of_limits num den
    (fun i => 0 < target i) (fun i => Real.log (target i / c i)) (fun n => Real.log ∘ path n)
    (by
      intro i hi
      exact ((Real.continuousAt_log (div_pos hi (hc i)).ne').tendsto.comp
        (limit i)).congr' (Eventually.of_forall (logs i)))
    (by
      intro i hi
      have zero : target i / c i = 0 :=
        le_antisymm (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (hc i).le)
          (ge_of_tendsto' (limit i) fun n => (ratio_pos i n).le)
      have right : Tendsto (ratio i) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero] using limit i,
          Eventually.of_forall (ratio_pos i)⟩
      exact (Real.tendsto_log_nhdsGT_zero.comp right).congr' (Eventually.of_forall (logs i)))
  refine ⟨Real.exp ∘ y, o, fun v => Real.exp_pos _, fun i => ⟨fun hi => ?_, (orders i).2⟩⟩
  refine ⟨(orders i).1 hi, ?_⟩
  have equal := congrArg Real.exp (weights i hi)
  rw [Real.exp_sub, Real.exp_list_sum, Real.exp_list_sum, List.map_map, List.map_map,
    Real.exp_log (div_pos hi (hc i))] at equal
  rw [mul_div_assoc, equal, mul_div_cancel₀ _ (hc i).ne']

end GameTheory.Math
