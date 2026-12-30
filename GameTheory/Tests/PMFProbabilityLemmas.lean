module

/-
# Ordinary PMF probability identities

The fixtures deliberately use Nat carriers: PMFs remain meaningful when the
carrier is infinite, and the independent product controls use arbitrary laws.
-/

public import GameTheory.Math.Probability.Mixture
public import GameTheory.Math.Probability.Product
public import GameTheory.Math.Probability.ExpectationAtoms
public import GameTheory.Math.Probability.ExpectationComposition
public import GameTheory.Math.Probability.ExpectationMixture

@[expose] public section

noncomputable section

open GameTheory.Math.Probability

namespace GameTheory.Tests.PMFProbabilityLemmas

-- A concrete menu has a fixed executable equality test.
example (law : PMF (Option Bool)) :
    (expect law fun actual => if some false = actual then 1 else 0) =
      (law (some false)).toReal := by
  rw [expect_ite_eq, mul_one]

-- Arbitrary carriers can use the classical equality test.
open Classical in
example {α : Type*} (law : PMF α) (a : α) (value : ℝ) :
    expect law (fun actual => if a = actual then value else 0) = (law a).toReal * value := by
  classical
  exact expect_ite_eq law a value

def twoPointNat : PMF Nat :=
  mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure 1) (PMF.pure 2)

def mergeAtZero (n : Nat) : Nat := if n = 1 ∨ n = 2 then 0 else n

def twoPointBool : PMF Bool :=
  mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure true) (PMF.pure false)

def jointObservable : Nat × Bool → ℝ := fun p =>
  if p.1 = 1 ∧ p.2 then 3 else if p.1 = 2 ∧ ¬p.2 then 5 else 0

def pairLaw (μ : PMF Nat) (ν : PMF Bool) : PMF (Nat × Bool) :=
  bindPairLaw μ (fun _ => ν)

theorem map_probability_merges_at_zero :
    (twoPointNat.map mergeAtZero).toOuterMeasure {0} =
      twoPointNat.toOuterMeasure (mergeAtZero ⁻¹' ({0} : Set Nat)) := by
  exact PMF.toOuterMeasure_map_apply _ _ _

private theorem mergeLaw : twoPointNat.map mergeAtZero = PMF.pure 0 := by
  unfold twoPointNat
  rw [mix_map, PMF.pure_map, PMF.pure_map]
  have hleft : mergeAtZero 1 = 0 := by norm_num [mergeAtZero]
  have hright : mergeAtZero 2 = 0 := by norm_num [mergeAtZero]
  rw [hleft, hright]
  exact mix_self _ (by norm_num) (by norm_num) (PMF.pure 0)

theorem map_probability_merges_at_zero_is_one :
    ((twoPointNat.map mergeAtZero) 0).toReal = 1 := by
  rw [mergeLaw]
  simp

theorem map_probability_outside_support_is_zero :
    (twoPointNat.map mergeAtZero) 99 = 0 := by
  rw [mergeLaw]
  simp

theorem jointObservableIntegrable :
    PayoffIntegrable (pairLaw twoPointNat twoPointBool) jointObservable :=
  payoffIntegrable_of_bounded _ _ (C := 5) (by
    intro p
    unfold jointObservable
    split_ifs <;> norm_num)

theorem jointObservableRowIntegrable (a : Nat) :
    PayoffIntegrable twoPointBool (fun b => jointObservable (a, b)) :=
  payoffIntegrable_of_bounded _ _ (C := 5) (by
    intro b
    unfold jointObservable
    split_ifs <;> norm_num)

theorem jointObservableIteratedIntegrable :
    PayoffIntegrable twoPointNat (fun a =>
      expect twoPointBool (fun b => jointObservable (a, b))) :=
  payoffIntegrable_of_bounded _ _ (C := 5) (by
    intro a
    exact expect_abs_le_of_bounded (μ := twoPointBool)
      (f := fun b => jointObservable (a, b)) (by norm_num : (0 : ℝ) ≤ 5)
      (by intro b; unfold jointObservable; split_ifs <;> norm_num))

theorem expect_product_nonseparable :
    expect (pairLaw twoPointNat twoPointBool) jointObservable =
    expect twoPointNat (fun a =>
      expect twoPointBool (fun b => jointObservable (a, b))) := by
  exact expect_bindPairLaw_tower twoPointNat twoPointBool jointObservable
    jointObservableIntegrable

theorem expect_product_nonseparable_value :
    expect (pairLaw twoPointNat twoPointBool) jointObservable
       = 2 := by
  rw [expect_product_nonseparable]
  have hrowValue (a : Nat) :
      expect twoPointBool (fun b => jointObservable (a, b)) =
        if a = 1 then 3 / 2 else if a = 2 then 5 / 2 else 0 := by
    unfold twoPointBool
    rw [expect_mix (1 / 2) (by norm_num) (by norm_num)
      (PMF.pure true) (PMF.pure false) (fun b => jointObservable (a, b))
      (payoffIntegrable_pure true _) (payoffIntegrable_pure false _)]
    split_ifs <;> simp_all [jointObservable, expect_pure] <;> norm_num
  have hvalue := expect_congr_on_support (μ := twoPointNat)
    (fun a _ => hrowValue a)
  rw [hvalue]
  unfold twoPointNat
  rw [expect_mix (1 / 2) (by norm_num) (by norm_num)
    (PMF.pure 1) (PMF.pure 2)
    (fun a => if a = 1 then 3 / 2 else if a = 2 then 5 / 2 else 0)
    (payoffIntegrable_pure 1 _) (payoffIntegrable_pure 2 _)]
  norm_num [expect_pure]

theorem pairLaw_pure_right (a : Nat) (b : Bool) :
    pairLaw (PMF.pure a) (PMF.pure b) = PMF.pure (a, b) := by
  rw [pairLaw, bindPairLaw, PMF.pure_bind, PMF.pure_map]

theorem expect_product_pure_right (a : Nat) (b : Bool) (u : Nat × Bool → ℝ) :
    expect (pairLaw (PMF.pure a) (PMF.pure b)) u =
      expect (PMF.pure a) (fun x =>
        expect (PMF.pure b) (fun y => u (x, y))) := by
  have hlaw := pairLaw_pure_right a b
  calc
    expect (pairLaw (PMF.pure a) (PMF.pure b)) u =
        expect (PMF.pure (a, b)) u :=
      expect_congr_law hlaw u
    _ = expect (PMF.pure a) (fun x =>
        expect (PMF.pure b) (fun y => u (x, y))) := by
      simp [expect_pure]

theorem expect_product_on_infinite_carriers (μ ν : PMF Nat)
    (u : Nat × Nat → ℝ)
    (hjoint : PayoffIntegrable (bindPairLaw μ (fun _ => ν)) u) :
    expect (bindPairLaw μ (fun _ => ν)) u =
      expect μ (fun a => expect ν (fun b => u (a, b))) := by
  exact expect_bindPairLaw_tower μ ν u hjoint

theorem bind_matching_summaries_ignores_unreachable_branches :
    (twoPointNat.bind fun n =>
      if n = 1 ∨ n = 2 then PMF.pure 7 else PMF.pure 99) =
      twoPointBool.bind (fun _ => PMF.pure 7) := by
  have hsupport : ∀ n ∈ twoPointNat.support, n = 1 ∨ n = 2 := by
    intro n hn
    rw [PMF.mem_support_iff, twoPointNat, mix_apply, PMF.pure_apply] at hn
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · exact Or.inr h2
      · simp [h1, h2] at hn
  calc
    twoPointNat.bind (fun n =>
        if n = 1 ∨ n = 2 then PMF.pure 7 else PMF.pure 99) =
      twoPointNat.bind (fun _ => PMF.pure 7) := by
        apply bind_congr_on_support
        intro n hn
        simp [hsupport n hn]
    _ = PMF.pure 7 := PMF.bind_const _ _
    _ = twoPointBool.bind (fun _ => PMF.pure 7) := (PMF.bind_const _ _).symm

theorem projection_identity {ι : Type*} [Fintype ι] {A : ι → Type*}
    (laws : ∀ i, PMF (A i)) :
    (independentProduct laws).map (fun values i => values i) = independentProduct laws :=
  independentProduct_map_embedding (Function.Embedding.refl ι) laws

theorem projection_proper_subset (laws : Fin 3 → PMF Nat) :
    (independentProduct laws).map
      (fun values (i : Fin 2) => values (i.castLE (by decide))) =
      independentProduct (fun i : Fin 2 => laws (i.castLE (by decide))) := by
  let e : Fin 2 ↪ Fin 3 := ⟨fun i => i.castLE (by decide), Fin.castLE_injective (by decide)⟩
  exact independentProduct_map_embedding e laws

theorem projection_empty {ι : Type*} [Fintype ι] {A : ι → Type*}
    (laws : ∀ i, PMF (A i)) (e : Fin 0 ↪ ι) :
    (independentProduct laws).map (fun values i => values (e i)) =
      PMF.pure (fun i => Fin.elim0 i) := by
  rw [independentProduct_map_embedding e laws]
  have hlaws : (fun i : Fin 0 => laws (e i)) =
      (fun i : Fin 0 => PMF.pure (Fin.elim0 i)) := by
    funext i
    exact Fin.elim0 i
  rw [hlaws, independentProduct_pure]

end GameTheory.Tests.PMFProbabilityLemmas
