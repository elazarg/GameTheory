module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

@[expose] public section

/-! # Strategic implementation with specified fidelity

A candidate can be a profile, an assessment, or a joint witness for several
protocols. An observation can be a probability law or a family of conditional laws.
The equilibrium predicate fixes the deviations and payoffs. Fidelity
can constrain the same candidate even at histories of zero probability.
-/

namespace GameTheory

universe u v w z

/-- A target game viewed through an observation and a solution concept. -/
structure ImplementationProblem (Candidate : Type u) (Observation : Type v) where
  /-- What must agree between the two candidates, such as a terminal law. -/
  observe : Candidate → Observation
  /-- The solution concept and the game-specific incentive requirements. -/
  equilibrium : Candidate → Prop

namespace ImplementationProblem

variable {A : Type u} {B : Type w} {C : Type z} {O : Type v}
  {P : ImplementationProblem A O} {Q : ImplementationProblem B O}
  {T : ImplementationProblem C O} {μ : O} {F G : A → Prop}

/-- One equilibrium witnesses both fidelity and the intended observation. -/
def Implements (P : ImplementationProblem A O) (intended : O) (faithful : A → Prop) : Prop :=
  ∃ a, faithful a ∧ P.observe a = intended ∧ P.equilibrium a

/-- The implementing candidate also witnesses any weaker fidelity requirement. -/
theorem Implements.weaken (h : P.Implements μ F) (weaker : ∀ a, F a → G a) :
    P.Implements μ G := by
  obtain ⟨a, f, law, eq⟩ := h
  exact ⟨a, weaker a f, law, eq⟩

/-- Every source equilibrium has a target implementation related to it. -/
def Preserves (P : ImplementationProblem A O) (Q : ImplementationProblem B O)
    (R : A → B → Prop) : Prop :=
  ∀ a, P.equilibrium a → Q.Implements (P.observe a) (R a)

/-- Fixing the translator first forces both conclusions for its exact output. -/
theorem preserves_graph_iff (P : ImplementationProblem A O) (Q : ImplementationProblem B O)
    (compile : A → B) :
    P.Preserves Q (fun a b => b = compile a) ↔
      ∀ a, P.equilibrium a → Q.observe (compile a) = P.observe a ∧ Q.equilibrium (compile a) := by
  simp only [Preserves, Implements, exists_eq_left]

/-- Combine fidelity at the two passes using the same intermediate equilibrium.
The end-to-end relation may retain that equilibrium as part of its witness. -/
theorem Preserves.trans_of_fidelity {R : A → B → Prop} {S : B → C → Prop} {U : A → C → Prop}
    (first : P.Preserves Q R) (second : Q.Preserves T S)
    (compose : ∀ a b c, R a b → Q.equilibrium b → S b c → U a c) :
    P.Preserves T U := by
  intro a e
  obtain ⟨b, r, l, eb⟩ := first a e
  obtain ⟨c, s, m, ec⟩ := second b eb
  exact ⟨c, compose a b c r eb s, m.trans l, ec⟩

/-- Passes share the intermediate equilibrium, including all its off-path choices. -/
theorem Preserves.trans {R : A → B → Prop} {S : B → C → Prop}
    (first : P.Preserves Q R) (second : Q.Preserves T S) :
    P.Preserves T (fun a c => ∃ b, R a b ∧ S b c) :=
  first.trans_of_fidelity second fun _ b _ r _ s => ⟨b, r, s⟩

/-- Composing with a common observation function keeps the very same witnesses. -/
def reobserve (P : ImplementationProblem A O) {O' : Type w} (read : O → O') :
    ImplementationProblem A O' where
  observe a := read (P.observe a)
  equilibrium := P.equilibrium

theorem Preserves.reobserve {R : A → B → Prop} (h : P.Preserves Q R)
    {O' : Type z} (read : O → O') : (P.reobserve read).Preserves (Q.reobserve read) R := by
  intro a eq
  obtain ⟨b, f, law, e⟩ := h a eq
  exact ⟨b, f, congrArg read law, e⟩

end ImplementationProblem
end GameTheory
