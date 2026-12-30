module

public import GameTheory.Math.ListCounts
public import GameTheory.Math.SmallRationalWitness

@[expose] public section

/-! # Bounded natural orders for list comparisons

A finite collection of comparisons between sums of natural orders can be
realized with uniformly bounded orders. The bound depends only on the number
of comparisons, the number of coordinates and the maximum list length.
-/

namespace GameTheory.Math

private theorem sum_count_nat {V : Type*} [DecidableEq V] [Fintype V]
    (l : List V) (x : V → ℕ) :
    ∑ v, (l.count v : ℤ) * (x v : ℤ) = ((l.map x).sum : ℤ) := by
  rw [← sum_list_by_count l x]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_id]

/-- A numerator bound for a system with one slack coordinate per comparison. -/
def orderBound (rows cols length : ℕ) : ℕ :=
  (cols + rows).factorial * ((rows + 1) * (length + 2)^2)^(cols + rows)

/-- Every weak comparison of list sums admits a bounded realization with
exactly the same ties. Strict rows use a unit gap and a nonnegative slack.
After clearing a common positive denominator, every such gap stays positive. -/
theorem exists_bounded_orders {I : Type*} {V : Type*} [Finite I] [Finite V]
    (num den : I → List V) (d : V → ℕ) (L : ℕ)
    (nlen : ∀ i, (num i).length ≤ L) (dlen : ∀ i, (den i).length ≤ L)
    (le : ∀ i, ((den i).map d).sum ≤ ((num i).map d).sum) :
    ∃ e : V → ℕ, (∀ v, e v ≤ orderBound (Nat.card I) (Nat.card V) L) ∧
      ∀ i, ((den i).map e).sum ≤ ((num i).map e).sum ∧
        (((num i).map e).sum = ((den i).map e).sum ↔
          ((num i).map d).sum = ((den i).map d).sum) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite V
  let strict (i : I) := ((den i).map d).sum < ((num i).map d).sum
  let b (i : I) : ℤ := if strict i then 1 else 0
  let M : Matrix I (V ⊕ I) ℤ := Matrix.of fun i => Sum.elim
    (fun v => ((num i).count v : ℤ) - (den i).count v)
    (fun j => if i = j then -b i else 0)
  have hb (i : I) : (b i).natAbs ≤ L + 1 := by
    unfold b
    split <;> simp
  have hM (i : I) : ∀ j, (M i j).natAbs ≤ L + 1 := by
    rintro (v | j)
    · change (((num i).count v : ℤ) - (den i).count v).natAbs ≤ L + 1
      have hn := (List.count_le_length (a := v)).trans (nlen i)
      have hd := (List.count_le_length (a := v)).trans (dlen i)
      omega
    · change (if i = j then -b i else 0).natAbs ≤ L + 1
      split
      · simpa using hb i
      · simp
  have eval (w : V ⊕ I → ℕ) (i : I) :
      ∑ j, M i j * (w j : ℤ) =
        (((num i).map (fun v => w (.inl v))).sum : ℤ) -
          (((den i).map (fun v => w (.inl v))).sum : ℤ) - b i * (w (.inr i) : ℤ) := by
    rw [Fintype.sum_sum_type]
    simp only [M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, sub_mul,
      Finset.sum_sub_distrib, sum_count_nat, ite_mul, zero_mul, Fintype.sum_ite_eq, neg_mul]
    rw [← sub_eq_add_neg]
  let slack (i : I) := ((num i).map d).sum - ((den i).map d).sum - 1
  let x : V ⊕ I → ℕ := Sum.elim d slack
  have feasible (i : I) : ∑ j, M i j * (x j : ℤ) = b i := by
    rw [eval]
    change (((num i).map d).sum : ℤ) - (((den i).map d).sum : ℤ) -
      b i * (slack i : ℤ) = b i
    unfold b strict slack
    have weak := le i
    split <;> simp only [one_mul, zero_mul] <;> omega
  obtain ⟨D, N, hD, -, bound, eq⟩ := exists_small_nonnegative_solution M b (L + 1) hM hb
    (fun j => (x j : ℝ)) (fun _ => Nat.cast_nonneg _) (fun i => by exact_mod_cast feasible i)
  refine ⟨fun v => N (.inl v), fun v => ?_, fun i => ?_⟩
  · simpa only [orderBound, Nat.card_eq_fintype_card, Fintype.card_sum] using bound (.inl v)
  · have row := eq i
    rw [eval] at row
    have weak := le i
    simp only [b, strict] at row
    split at row <;> simp only [one_mul, mul_one, zero_mul, mul_zero] at row <;> omega

end GameTheory.Math
