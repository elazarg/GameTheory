module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Enforcement.TerminalAudit
public import GameTheory.Math.Transfers

@[expose] public section

/-! # Monetary settlement evaluated by quasi-linear utility

The transfer vector records money received by each player. Valuations are
separate analysis data and are added only when evaluating a realized outcome.
Audit randomness changes transfers, not valuations; the identities below retain
the joint realized vector and require no independence between verdicts.
-/

noncomputable section

namespace GameTheory

open Math.Probability

/-- Utility of an outcome paired with its realized monetary receipts. -/
def monetaryUtility {Player Outcome : Type*} (valuation : Outcome → Player → ℝ)
    (realized : Outcome × (Player → ℝ)) (who : Player) : ℝ :=
  valuation realized.1 who + realized.2 who

namespace Enforcement.TerminalAudit

variable {Player Outcome Observation : Type}

/-- Adding valuation after monetary settlement gives exactly the same realized
utility law as settling the sum of valuation and transfers. -/
theorem settlement_add_valuation (valuation transfer : Outcome → Player → ℝ)
    (observe : Outcome → Observation) (audit : Observation → PMF (Player → Bool))
    (deposit : Player → ℝ) (outcome : Outcome) :
    (settlement transfer observe audit deposit outcome).map
        (fun receipts who => valuation outcome who + receipts who) =
      settlement (fun result who => valuation result who + transfer result who)
        observe audit deposit outcome := by
  simp only [settlement, PMF.map_comp]
  congr 1
  funext verdict who
  simp only [Function.comp_def]
  ring

/-- Expected quasi-linear utility is computed from the actual monetary audit
settlement, with no assumption about correlation between player verdicts. -/
theorem settlement_expect_monetaryUtility (valuation transfer : Outcome → Player → ℝ)
    (observe : Outcome → Observation) (audit : Observation → PMF (Player → Bool))
    (deposit : Player → ℝ) (outcome : Outcome) (who : Player) :
    expect (settlement transfer observe audit deposit outcome)
        (fun receipts => monetaryUtility valuation (outcome, receipts) who) =
      utility (fun result owner => valuation result owner + transfer result owner)
        observe audit deposit outcome who := by
  have mapped := settlement_add_valuation valuation transfer observe audit deposit outcome
  have integrated := congrArg (fun law : PMF (Player → ℝ) => expect law (fun values => values who))
    mapped
  rw [expect_map, settlement_expect] at integrated
  exact integrated

end Enforcement.TerminalAudit
end GameTheory
