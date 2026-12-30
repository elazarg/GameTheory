# D93. Strategic implementation and game compilation

Adopted on the evidence of EXP-187. This refines the import placement in
[D60](D60-noninvertible-strategic-transfer.md).

## What an implementation certifies

Fix an equilibrium predicate, an observation and a relation between source
and target candidates. For every source equilibrium, one target candidate
must satisfy the relation, yield the same observation and be an equilibrium.
All three claims refer to that candidate. A profile, an assessment and a
joint implementation witness can each serve as the candidate type.

`ImplementationProblem.Preserves.trans_of_fidelity` gives the proof of
end-to-end fidelity access to the intermediate equilibrium. For instance,
a decision and its continuation belief can be transported across both
passes. Separate existential claims with the same reported outcome would
let the passes silently choose different continuations.

## Alternatives and failure tests

* Keeping simulation records in Core makes every static client depend on
  whole-game compilers. Protocol continuation proofs only need the local
  mixture inequality. The pure embedding and its precise expected-utility
  premise also stand on their own.
* One compilation umbrella would require either a dependency on project
  Analysis for a static simulation or omission of the sequential client.
* A uniform strategy translation is useful when available. Requiring one
  for all preservation theorems would exclude target assessments chosen
  in response to the source equilibrium. The relation itself assumes no
  strategy map, payoff factorization or finite carrier.

Reject the shared relation if either client has to discard fidelity, use
different witnesses for incentives and observations, or duplicate the local
transfer theorem. In the static test a mixed deviation has no pure source
counterpart. The simulation still yields preservation with equality to the
compiled profile, and `MixtureSimulationOn.preserves_iff` identifies exactly
the remaining expectation condition under full coverage. In the sequential
test two assessments agree on all root deviations. The off-path continuation
separates implementation for the same game and prescribed observation.

## Import decision

`GameTheory.Compilation.Implementation` imports no other project module.
`GameTheory.Compilation` supplies the static instances and composable uniform
translations. Its import closure has zero project Analysis modules.
`GameTheory.Analysis.Compilation` supplies the sequential instances. The
four ordinary roots checked in EXP-187 include neither compilation layer.
The source audit checks import edges and the Core fixture checks declaration
availability.

These results give a sufficient transformation criterion for particular
solution concepts. They assert no reverse implication for arbitrary fidelity
relations and no general method for finding an implementing assessment.
