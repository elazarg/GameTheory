module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.TotalVariation

@[expose] public section

/-! # A payoff bound from closeness in total variation -/

noncomputable section

namespace GameTheory.Tests.TotalVariation

open GameTheory.Math.Probability

/-- A bit that is true with probability one quarter. -/
def rare : PMF Bool :=
  mix (1 / 4) (by norm_num) (by norm_num) (PMF.pure true) (PMF.pure false)

theorem rare_close : PMF.WithinTV (1 / 4) rare (PMF.pure false) := by
  have dominated (bit : Bool) :
      (3 / 4 : ℝ) * ((PMF.pure false) bit).toReal ≤ (rare bit).toReal := by
    rw [rare, mix_apply_toReal]
    nlinarith [ENNReal.toReal_nonneg (a := (PMF.pure true : PMF Bool) bit)]
  have bound := PMF.WithinTV.of_domination (PMF.pure false) rare (3 / 4) (by norm_num) dominated
  simpa only [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using bound.symm

/-- The payoff moves by at most the distance times the length of the payoff interval. -/
theorem payoff_bound :
    |expect rare (fun bit => if bit then (3 : ℝ) else -1) -
      expect (PMF.pure false) (fun bit => if bit then (3 : ℝ) else -1)| ≤ 1 := by
  have bound := rare_close.abs_expect_sub_le_interval (fun bit => if bit then (3 : ℝ) else -1)
    (-1) 4 (by intro bit _; cases bit <;> norm_num)
  norm_num at bound ⊢
  exact bound

end GameTheory.Tests.TotalVariation
