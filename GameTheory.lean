module

/-
# GameTheory

Public root of the greenfield GameTheory library.

`GameTheory.Core` is the stable foundation and static theory;
`GameTheory.Protocol` is the sequential layer and its compilation into the
core; `GameTheory.Epistemic` is the partition and knowledge branch;
`GameTheory.Evolutionary` is the static ESS/NSS branch; `GameTheory.Finite` is
the executable rational frontend and its correctness layer.

Several roots are deliberately opt-in. `GameTheory.Compilation` covers
strategic implementation and uniform strategy translations. `GameTheory.Analysis` carries audited
fixed-point and topology dependencies; `GameTheory.Cooperative`,
`GameTheory.Congestion`, `GameTheory.Mechanism`, `GameTheory.Repeated`, and
`GameTheory.Stochastic` expose domain families; and the encodings under
`GameTheory.Languages` demonstrate that native shapes reach the shared layers
without dummy data. Each language records its own scope limits, and none yet
covers its source formalism in full. `GameTheory.Experimental` contains
recorded architecture evidence, not public library surface.
-/

public import GameTheory.Core
public import GameTheory.Protocol
public import GameTheory.Epistemic
public import GameTheory.Evolutionary
public import GameTheory.Finite.Algorithm
public import GameTheory.Finite.Correctness

@[expose] public section

namespace GameTheory

end GameTheory
