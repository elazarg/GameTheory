# Game Theory in Lean4

[![CI](https://github.com/elazarg/GameTheory/actions/workflows/ci.yml/badge.svg)](https://github.com/elazarg/GameTheory/actions/workflows/ci.yml)

A Lean 4 library for finite and discrete game theory, built on Mathlib. Static
and sequential games share one semantic core: a single deviation API carries
Nash, correlated, Bayesian, and refinement results; the language encodings
compile into that core; and the executable algorithms are tied to their
specifications by correctness theorems. An optional complexity package proves
NP- and PPAD-completeness results for explicit game and fixed-point encodings.

## Getting started

GameTheory follows Mathlib releases. The Lean toolchain it builds with is in
[`lean-toolchain`](lean-toolchain), and the Mathlib revision is in
[`lakefile.lean`](lakefile.lean). Use the same toolchain in your project, and
match any Mathlib requirement you declare yourself to GameTheory's.

Add the library to your `lakefile.lean`. Pin it to a release tag or a commit.
Release tags are named after the Lean version they build with.

```lean
require "elazarg" / "GameTheory" @ git "<tag-or-commit>"
```

Then fetch the dependencies and the prebuilt Mathlib cache, and build:

```text
lake update
lake exe cache get
lake build
```

The default build follows the public `GameTheory` and `GameTheory.Math`
umbrellas. Other modules build when explicitly imported or named as a Lake
target. For complete source-boundary, build, lint, and transitive-axiom checks,
including tests and experimental evidence, run `python scripts/audit.py`.

Authored files use Lean's module system with public imports and exposed public
declarations. The [mechanical migration notes](docs/ModuleMigration.md) document
the preserved visibility policy and compatibility options.

Lake also fetches the other dependencies, including the fixed-point theorem
library used by `GameTheory.Analysis`.

`import GameTheory` gives the static, sequential, epistemic, evolutionary, and
executable foundations. Everything else is an explicit import, which keeps each
family's assumptions out of the basic one:

| Goal | Import |
|---|---|
| Pure and mixed games, preferences, Nash, CE/CCE, Bayesian games, welfare, learning foundations | `GameTheory.Core` |
| Protocol execution, histories, information, assessment, SPE, backward induction | `GameTheory.Protocol` |
| Finite pure-Nash enumeration and checked rational algorithms | `GameTheory.Finite.Algorithm`, `GameTheory.Finite.Correctness` |
| Consistent beliefs, reach probabilities and observed decisions | `GameTheory.Analysis.Protocol.Beliefs` |
| One-shot deviations, shared lotteries, Nash and unreached decisions | `GameTheory.Analysis.Protocol.Decisions` |
| Monomial consistency, one-shot scores and rational assessment certificates | `GameTheory.Analysis.Protocol.Finite` |
| Bounded charges, observable sanctions and extra actions | `GameTheory.Analysis.Protocol.Enforcement` |
| Strategic implementation, mixture and utility simulations, composition | `GameTheory.Compilation` |
| Timed delivery of decisions, with a [worked example](docs/StrategicCompilation.md) | `GameTheory.Analysis.Compilation.Delivery` |
| Sequential implementation with prescribed decisions and observations | `GameTheory.Analysis.Compilation` |
| Mixed-Nash existence, minimax, refinements, approachability, convergence | `GameTheory.Analysis` |
| Single-parameter envelopes, interim payments, and independent-type revenue equivalence | `GameTheory.Analysis.RevenueEquivalence` |
| Discrete probability, DAGs, online learning, discounted sums, reusable geometry | `GameTheory.Math` |
| Repeated games, public monitoring, PPE, self-generation, uniform equilibrium | `GameTheory.Repeated` |
| Stochastic games, public policies, restart calculus, uniform payoffs | `GameTheory.Stochastic` |
| Auctions, Groves mechanisms, information design, implementation, fair division | `GameTheory.Mechanism` |
| Bargaining, matching, coalitional games, voting-power indices | `GameTheory.Cooperative` |
| NFG, EFG, FOSG, MAID, Bayesian, intrinsic, and multi-round encodings | `GameTheory.Languages.*` |

`GameTheory.Math` is its own Lake target and stands alone, without any game
definitions:

```lean
import GameTheory.Math.Probability.Bounds

open GameTheory.Math.Probability

#check eventMass_toReal_le_expect_div
```

## Examples

The examples are executable documentation. The classic finite games connect a
table frontend to the semantic equilibrium predicates:

```lean
import GameTheory.Examples.Classic

open GameTheory GameTheory.Examples

#check prisonersDilemma_bothDefect_isNash
#check matchingPennies_noPureNash
```

Good entry points:

- [`Examples/Classic.lean`](GameTheory/Examples/Classic.lean) — Prisoner's
  Dilemma, Matching Pennies, Battle of the Sexes, and a potential game;
- [`Examples/NFG.lean`](GameTheory/Examples/NFG.lean) — a countably infinite
  action carrier, handled without enumeration;
- [`Examples/StochasticUniform.lean`](GameTheory/Examples/StochasticUniform.lean)
  — a nonconstant finite stochastic payoff and its uniform bound;
- [`Tests/StochasticContinuation.lean`](GameTheory/Tests/StochasticContinuation.lean)
  — chronological histories, continuation, and restart;
- [`Tests/Bayesian.lean`](GameTheory/Tests/Bayesian.lean) — direct Bayesian and
  protocol-form Nash agreeing.

The [capability matrix](docs/CapabilityMatrix.md) indexes the public workflows
with their exact imports and compiled consumers.

## Computational complexity

The separate [GameTheoryComplexity package](extensions/complexity/README.md)
provides machine-checked complexity classifications:

| Problem | Result | Import |
|---|---|---|
| Exact two-player mixed Nash search for rectangular integer payoff tables, with independently signed payoffs | PPAD-complete | `GameTheoryComplexity.BimatrixNash` |
| Mixed Nash existence with both expected payoffs at least one, for symmetric two-player integer payoff tables | NP-complete | `GameTheoryComplexity.Backend.NashNPComplete` |
| Succinct grid Sperner search | PPAD-complete | `GameTheoryComplexity.Sperner` |
| Approximate fixed-point search for circuit-induced continuous piecewise affine self maps of the unit square | PPAD-complete | `GameTheoryComplexity.Brouwer` |

These results include polynomial-time verifier and reduction machines. Search
reductions decode every accepted target answer; exact rational Nash certificates
are connected to the library's mixed-equilibrium semantics.

The native source port and full upstream-matching validation are complete. The
optional package's stable merge gate is blocked: its unmodified upstream
probability dependency needs Mathlib APIs unavailable on the tracked 4.35
toolchain. Final 4.36 release maintenance and full local/published-base consumer
audits remain required; the package README records the completed checks and limits.

Add the optional package to your `lakefile.lean`, pinning a commit containing it:

```lean
require GameTheoryComplexity from git
  "https://github.com/elazarg/GameTheory" @ "<extension-commit>" / "extensions/complexity"
```

Then import the result you need:

```lean
import GameTheoryComplexity.BimatrixNash

#check GameTheory.Complexity.bimatrixNashRelation_PPADComplete
```

ComplexityLib and CSLib dependencies belong to this optional package; base
GameTheory clients do not fetch them. The [package README](extensions/complexity/README.md)
documents the precise encodings, dependency pins, and further probability and
machine-composition APIs. The [computational roadmap](docs/ComputationalResultsRoadmap.md)
tracks remaining results.

## Organization

`GameTheory.Math` owns the reusable mathematics, including products,
conditioning, and guarded expectation for ordinary Mathlib `PMF` laws.
`GameTheory.Core` owns static forms, utility,
deviations, preferences, and solution concepts. `GameTheory.Protocol` owns the
single execution and behavioral-policy semantics the sequential languages share.
The two [compilation roots](docs/StrategicCompilation.md) are opt-in. Their common relation requires one
target equilibrium to match the source observation and the specified fidelity,
which can include decisions at unreached information sets.
`GameTheory.Analysis` owns analytic existence and convergence arguments and is
the only root allowed to import the external fixed-point library. Architecture
audits check these project dependency boundaries.

Assumptions sit on the theorem or operation that needs them: finite support,
finite player/action carriers, and payoff integrability are requested locally.
Executable modules use explicit enumerations and computable scalars;
correctness modules connect them to the real-valued semantics.

## Scope

Discrete semantics uses `PMF` on arbitrary carriers; each law may have countably
infinite support. Expected-utility comparisons use the extended-real
expectation, so a law with infinite expected gains or losses is worth `+∞` or
`−∞` and is compared like any other. Only a law whose gains and losses are both
infinite has no expectation; such an alternative fails its equilibrium
comparison, rather than disappearing from the deviation quantifier. Theorems
that compute with real expected utilities request integrability of the laws
they compute with; finite support and bounded payoffs are sufficient ways to
discharge it.

Ordinary measures represent infinite policy products and arbitrary independent
per-player policy laws, with exact finite-prefix behavioral correspondences.
General measurable games and infinite-play outcome laws are outside the core;
focused experiments with infinite-play laws live under
`GameTheory.Experimental`.

The [delivery ledger](docs/DeliveryLedger.md) lists theorem families that are
partial or planned.

The [MathEconLib comparison](docs/MathEconLibComparison.md) records differences
in coverage and semantics, with recommendations for both libraries.

## Development

```text
python scripts/audit.py                 # strict build, lint, and transitive axiom audit
python scripts/audit.py --source-only   # fast source and import checks while editing
python scripts/audit.py --complexity    # audit the resolved optional package
lake --iofail build <module>            # focused build; warnings and info fail
```

The optional audit follows its resolved local or released base dependency. It
rejects every info/warning in extension build logs, including cached diagnostics.
Third-party imports must compile, but their warnings and proof suggestions are
allowed. The axiom audit checks their transitive use by authored declarations.

Before tagging a release, set the package `version` in `lakefile.lean` and
`CITATION.cff` to the tag's version number (without the `v` prefix). The audit
verifies package, toolchain, and Mathlib version agreement; CI also checks the
release tag.

Architecture and contribution rules live in
[`docs/GameTheory2Design.md`](docs/GameTheory2Design.md) and
[`AGENTS.md`](AGENTS.md). The predecessor library is at tag `v1-final`, with its
workflows mapped in the [v1 capability map](docs/V1CapabilityMap.md).

## Citation

If you use this library in your work, please cite it using
[`CITATION.cff`](CITATION.cff). Include the tag or commit you used when citing a
particular revision.

Licensed under the [Apache License 2.0](LICENSE).
