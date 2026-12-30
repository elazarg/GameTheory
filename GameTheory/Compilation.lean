module

/-
# Strategic compilation

Import the implementation relation alone to compare equilibrium witnesses
with prescribed fidelity. The remaining modules supply static game instances,
uniform strategy translations, and their deviation and composition theorems.
-/

public import GameTheory.Compilation.NashComparison
public import GameTheory.Compilation.MixedSimulation
public import GameTheory.Compilation.MixtureSimulationComposition
public import GameTheory.Compilation.MixtureUtilitySimulation

@[expose] public section
