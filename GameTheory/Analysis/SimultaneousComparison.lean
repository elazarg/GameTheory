module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.MatrixValue
public import GameTheory.Math.Probability.ExpectationCommutation

@[expose] public section

/-! # Simultaneous finite comparisons by minimax -/

noncomputable section
namespace GameTheory

open Math.Probability MatrixGame

universe u

/-- A common lottery meets every comparison if and only if each lottery
of comparisons admits a pure response meeting its average threshold. -/
theorem exists_common_lottery_iff {Action Test : Type u} [Finite Action] [Nonempty Action]
    [Finite Test] (margin : Action → Test → ℝ) (threshold : ℝ) :
    (∃ policy : PMF Action, ∀ t, threshold ≤ expect policy (fun a => margin a t)) ↔
      ∀ tests : PMF Test, ∃ a, threshold ≤ expect tests (margin a) := by
  classical
  constructor
  · rintro ⟨policy, valid⟩ tests
    obtain ⟨a, -, good⟩ := exists_mem_support_expect_le policy (fun a => expect tests (margin a))
      (payoffIntegrable_of_finite ..)
    refine ⟨a, le_trans ?_ good⟩
    rw [expect_comm_of_support_finite policy tests (Set.toFinite _) (Set.toFinite _) margin]
    exact (expect_constant tests threshold).symm.le.trans
      (expect_mono (fun t _ => valid t) (payoffIntegrable_of_finite ..)
        (payoffIntegrable_of_finite ..))
  intro tests
  cases isEmpty_or_nonempty Test with
  | inl empty => exact ⟨PMF.pure (Classical.arbitrary _), fun t => isEmptyElim t⟩
  | inr inhabited =>
    let _ := Fintype.ofFinite Action
    let _ := Fintype.ofFinite Test
    obtain ⟨a, good⟩ := tests (valueColumn margin)
    have cap := (columnCaps_iff margin _ _).mp (valueColumn_caps margin) (PMF.pure a)
    rw [expectedPayoff_pure_row] at cap
    refine ⟨valueRow margin, fun t => ?_⟩
    have safe := (rowGuarantees_iff margin _ _).mp (valueRow_guarantees margin) (PMF.pure t)
    rw [expectedPayoff_pure_column] at safe
    exact good.trans (cap.trans safe)

end GameTheory
