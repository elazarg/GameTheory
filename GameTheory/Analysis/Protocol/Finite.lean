module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Finite.Consistency
public import GameTheory.Analysis.Protocol.Finite.Equilibrium
public import GameTheory.Analysis.Protocol.Finite.Trembles
public import GameTheory.Finite.AssessmentRow
public import GameTheory.Analysis.Protocol.Finite.AssessmentCertificate
public import GameTheory.Analysis.Protocol.Finite.MonomialEquilibrium

@[expose] public section

/-! # Finite games as equations

Finite real constraints characterize sequential equilibrium. A common monomial
tremble characterizes consistency, including at histories of zero reach. In a
bounded protocol with decision recall, pure one-shot scores suffice to check
rationality. The orders and site minima range over explicit finite types. The
weights are positive real numbers. A valid rational witness gives a sequential
equilibrium with exactly the specified action and belief probabilities, provided
the chance table represents the protocol and legal fallback policies are available.
-/
