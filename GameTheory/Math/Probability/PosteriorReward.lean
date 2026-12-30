module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.ExpectationCommutation

@[expose] public section

/-! # Posterior reward bounds for a common response law -/

noncomputable section
namespace GameTheory.Math.Probability

/-- If the response has the same law at every supported hidden history, an upper bound
on realized utility by the response's gross reward also bounds expected utility by the
mean posterior reward. Terminal utility can include additional history-dependent costs. -/
theorem expect_le_common_response_reward {H T S A : Type*}
    (belief : PMF H) (run : H → PMF T) (state : H → S) (answer : T → A)
    (responses : PMF A) (common : ∀ h ∈ belief.support, (run h).map answer = responses)
    (value : T → ℝ) (integrable : PayoffIntegrable (belief.bind run) value)
    (reward : S → A → ℝ) {bound : ℝ} (bounded : ∀ s a, |reward s a| ≤ bound)
    (upper : ∀ h ∈ belief.support, ∀ t ∈ (run h).support, value t ≤ reward (state h) (answer t)) :
    expect (belief.bind run) value ≤
      expect responses (fun a => expect (belief.map state) (fun s => reward s a)) := by
  let joint := bindPairLaw belief run
  let gross := fun p : H × T => reward (state p.1) (answer p.2)
  have limit (p : H × T) : |gross p| ≤ bound := bounded ..
  calc
    _ ≤ expect joint gross := by
      rw [← bindPairLaw_map_snd, expect_map]
      apply expect_mono _ ((payoffIntegrable_map_iff Prod.snd joint value).mp
        (by rwa [bindPairLaw_map_snd])) (payoffIntegrable_of_bounded _ _ limit)
      rintro ⟨h, t⟩ member
      obtain ⟨k, poss, mapped⟩ := (PMF.mem_support_bind_iff ..).mp member
      obtain ⟨u, reached, eq⟩ := (PMF.mem_support_map_iff ..).mp mapped
      cases eq
      exact upper _ poss _ reached
    _ = expect belief (fun h => expect responses (reward (state h))) := by
      rw [show joint = belief.bind (fun h => (run h).map fun t => (h, t)) from rfl,
        expect_bind_tower_bounded _ _ _ limit]
      apply expect_congr_on_support
      intro h member
      rw [expect_map, ← common h member, expect_map]
      rfl
    _ = expect (belief.map state) (fun s => expect responses (reward s)) :=
      (expect_map state belief (fun s => expect responses (reward s))).symm
    _ = _ := expect_comm _ _ reward (payoffIntegrable_of_bounded _ _ (fun p => bounded p.1 p.2))

end GameTheory.Math.Probability
