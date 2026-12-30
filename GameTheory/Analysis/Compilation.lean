module

/-
# Strategic compilation for sequential games

This root imports the sequential and analytic preservation theorems.
Use `GameTheory.Compilation` independently for static game forms.
-/

public import GameTheory.Analysis.Compilation.SequentialIncentiveTransfer
public import GameTheory.Analysis.Compilation.CleanImplementation
public import GameTheory.Analysis.Compilation.Delivery
public import GameTheory.Analysis.Compilation.DisclosureObstruction
public import GameTheory.Analysis.Compilation.ImplementationDistance

@[expose] public section
