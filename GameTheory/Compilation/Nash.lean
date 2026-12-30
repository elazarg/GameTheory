module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Compilation.Implementation
public import GameTheory.Compilation.MixtureSimulation

@[expose] public section

/-! # Nash implementation with stochastic observations -/

noncomputable section

namespace GameTheory

open Math.Probability

variable {Player O : Type*} [DecidableEq Player]

/-- The game's payoff can depend on history omitted from the reported outcome. -/
def GameForm.nashProblem (game : GameForm Player) (utility : game.sig.Outcome → Player → ℝ)
    (error : ℝ) (observe : game.sig.Outcome → PMF O) :
    ImplementationProblem (Profile game.sig) (PMF O) where
  observe a := (game.play a).bind observe
  equilibrium := IsεNash game utility error

namespace GameForm.MixtureSimulationOn

universe us uo ut up

variable {source : GameForm.{_, us, uo} Player} {target : GameForm.{_, ut, up} Player}
  {read : source.sig.Outcome → O} {report : target.sig.Outcome → O}
  {Considered : (who : Player) → target.sig.Strategy who → Prop}

/-- Under full deviation coverage, preservation with the compiled profile is
equivalent to existence of the deviating expected utilities at source equilibria.
No finiteness or off-equilibrium integrability is needed. -/
theorem preserves_iff (simulation : MixtureSimulationOn source target read report Considered)
    (value : O → Player → ℝ) (ε : ℝ) (all : ∀ who action, Considered who action) :
    (source.nashProblem (value ∘ read) ε (PMF.pure ∘ read)).Preserves
      (target.nashProblem (value ∘ report) ε (PMF.pure ∘ report))
      (fun a b => b = simulation.compileProfile a) ↔
    ∀ a, IsεNash source (value ∘ read) ε a → ∀ who replacement,
      UtilityHasExpectation (value ∘ report) who
        (target.play (Profile.update (simulation.compileProfile a) who replacement)) := by
  rw [ImplementationProblem.preserves_graph_iff]
  constructor
  · intro h a eq
    have compiled := (h a eq).2
    exact ((simulation.isεNash_compileProfile_iff value ε a all).mp compiled).2
  · intro h a eq
    exact ⟨simulation.honest_law a,
      (simulation.isεNash_compileProfile_iff value ε a all).mpr ⟨eq, h a eq⟩⟩

end GameForm.MixtureSimulationOn
end GameTheory
