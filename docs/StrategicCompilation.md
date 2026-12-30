# Strategic compilation

A game transformation can preserve a distribution while changing a player's
incentive at a decision the equilibrium never reaches. To specify a pass, choose
the equilibrium predicate, what to observe, and which source and target candidates
count as faithful to one another. These choices are independent.

## Imports

| I want to | Import |
| --- | --- |
| State or compose a preservation claim for arbitrary observations | `GameTheory.Compilation.Implementation` |
| Translate strategy profiles and cover unilateral deviations | `GameTheory.Compilation` |
| Report a terminal law for a sequential equilibrium | `GameTheory.Analysis.Compilation.Sequential` |
| Transfer sequential incentives or study failure of implementation | `GameTheory.Analysis.Compilation` |
| Replace an immediate decision by delivery opportunities | `GameTheory.Analysis.Compilation.Delivery` |
| Follow the order desk example | `GameTheory.Analysis.Compilation.ContingentOrder` |

The two compilation roots are opt-in. The static root is independent of the
analytic layer. A proof concerning only a single protocol can usually import
a smaller module such as [one-shot values](../GameTheory/Analysis/Protocol/Decisions/OneShotValue.lean),
[shared lotteries](../GameTheory/Analysis/Protocol/Decisions/SharedLotteries.lean),
[beliefs](../GameTheory/Analysis/Protocol/Beliefs.lean) or
[enforcement](../GameTheory/Analysis/Protocol/Enforcement.lean).

## Ask which choices the same witness must make

An [implementation problem](../GameTheory/Compilation/Implementation.lean)
consists of an observation function and an equilibrium predicate. Write
`P.Implements μ F` for the existence of a candidate `a` with `F a`,
`P.observe a = μ` and `P.equilibrium a`. A candidate can include a whole
assessment. Fidelity can then constrain a conditional belief even when the
observation is just an initialized terminal distribution.

`P.Preserves Q R` asks, for every equilibrium `a` of `P`, for an implementation
by `Q` of `P.observe a` with fidelity `R a`. The implementing candidate may
depend on `a`. To specify a fixed translation `f`, take `R a b` to be `b = f a`
and apply `preserves_graph_iff`. If `f` must work for all utilities, quantify
it before the utility. The [coalescing example](../GameTheory/Analysis/Tests/CoalescingEquilibrium.lean)
exhibits a single source equilibrium and two utilities. Each utility admits an
implementing target equilibrium, yet they require opposite choices at the
same unreached target site. Even a translator that reads the entire source
profile cannot work for both.

For a two-pass proof, suppose `first : P.Preserves Q R` and
`second : Q.Preserves T S`. Then `first.trans second` relates `a` to `c` by
`∃ b, R a b ∧ S b c`. Both passes use exactly the same middle candidate.
Use `first.trans_of_fidelity second` when the final fidelity proof also
needs the fact that `b` is an equilibrium, or when it must retain `b` and
its optimality as evidence. `Preserves.reobserve` applies a common function
to the two observations without changing the candidates.

## Establish incentives and observations

* [Nash implementation](../GameTheory/Compilation/Nash.lean) uses a profile,
  an incentive tolerance and a reporting kernel. For a total mixture
  simulation with full deviation coverage, `preserves_iff` identifies the
  remaining expectation requirement at compiled source equilibria.
* [Sequential implementation](../GameTheory/Analysis/Compilation/Sequential.lean)
  uses an assessment and a terminal reporting kernel. Under decision recall,
  consistency and a finite observed outcome type, the
  [root and unreached comparisons](../GameTheory/Analysis/Compilation/SequentialIncentiveTransfer.lean)
  recover conditional optimality for utilities of those outcomes. Root
  comparisons alone leave some continuation choices undetermined.
* For a given assessment, [common charges](../GameTheory/Analysis/Protocol/Enforcement/CommonCharge.lean)
  test whether one bounded charge per player works at all sites. For
  [clean implementation](../GameTheory/Analysis/Compilation/CleanImplementation.lean),
  the assessment must also be faithful and generate the intended joint
  result and payoff law. Its own initialized support determines the exempt
  observations.
* [Approximation](../GameTheory/Compilation/Approximation.lean) bounds the
  observed law in total variation. Observation errors add under composition.
  Incentive tolerance is a parameter of the equilibrium predicate.
  Under [compactness](../GameTheory/Analysis/Compilation/ImplementationDistance.lean),
  failure of exact implementation excludes some positive radius for the
  fixed problem. This radius can depend on the game and on fidelity.

## Replace an immediate decision by delivery opportunities

Start from [Delivery.Basic](../GameTheory/Analysis/Compilation/Delivery/Basic.lean).
A regular target history is placed at a source history and a delivery record.
The record describes whose turn it is, earlier waits and the options for
transmission. At a turn, a player sees the source view and a timing key.
Several private source views can share the same key.

1. Supply a `Delivery` and prove `Delivery.Laws`. These hypotheses cover
   initial placement, who can act, what information survives, and how
   waiting, transmitting, automatic steps and failure change the placement.
2. Prove `Delivery.Stakes`. Regular terminal play pays the source payoff.
   A failed delivery or an illegal move has the specified consequences for
   the affected player. In the absence of an omission option the failure
   payoff must be low enough. With an omission the player can secure the
   prescribed failure payoff by omitting.
3. Supply finite players, histories and transmission methods, decision recall
   and well-founded histories for both protocols, and compatible terminal
   reports. Reports may themselves be random.
4. Apply [`Delivery.Laws.preserves`](../GameTheory/Analysis/Compilation/Delivery/Implementation.lean).
   It provides a target sequential equilibrium with the same reported law.
   Its [`Follows` witness](../GameTheory/Analysis/Compilation/Delivery/Equilibrium.lean)
   records the shared timing lotteries and a distribution over delivery
   records for each key. At each site where the player acts for the source,
   the projected belief factors into the source belief on the relevant
   history information and the record law. One [common approximation](../GameTheory/Analysis/Compilation/Delivery/Consistency.lean)
   enforces these facts even at unreached sites.

The incentive argument uses `Follows.exists_factor`. Sending a non-omission
choice of source value `V` is worth `e + γ (V − e)`, where `e` is the
failure payoff and `γ` lies between zero and one. The factor depends only on
the key and the way of sending. The source equilibrium value is at least
`e`. Thus a larger factor gives a weak improvement for every source view
sharing the key, strict whenever the surplus is positive. If omission has
positive probability, optimality of that omission forces the surplus to vanish.
This is where the shared lottery criterion suffices.

### A buyer with a deadline

In [ContingentOrder](../GameTheory/Analysis/Compilation/ContingentOrder.lean)
a buyer sees one of two equally likely demand signals. Matching demand
earns two units, a mismatch earns one and rejection pays zero. An order at
the first deadline is filled immediately. The desk reviews a deferred order
with a fair coin. Failure to order gives no receipt. The two signals use
the same timing keys.

`laws` and `stakes` discharge the structural and payoff hypotheses.
`direct_equilibrium` supplies a source equilibrium. `matches_demand` proves
that every source equilibrium orders correctly. `lift_equilibrium` uses
the generic preservation theorem. `desk_equilibrium` gives a desk equilibrium
with probability one half on each matching pair of demand and order, and
zero mass on rejection. `late_loss` separately verifies the one-half
rejection probability for an order under review. The example tests the
timing and failure branches. Its buyer observes demand, so it does not test
uncertainty across several histories in a buyer's information set.
