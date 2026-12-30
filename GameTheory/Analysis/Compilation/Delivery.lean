module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Compilation.Delivery.Basic
public import GameTheory.Analysis.Compilation.Delivery.Beliefs
public import GameTheory.Analysis.Compilation.Delivery.Client
public import GameTheory.Analysis.Compilation.Delivery.Consistency
public import GameTheory.Analysis.Compilation.Delivery.Decision
public import GameTheory.Analysis.Compilation.Delivery.Deviation
public import GameTheory.Analysis.Compilation.Delivery.Equilibrium
public import GameTheory.Analysis.Compilation.Delivery.Outline
public import GameTheory.Analysis.Compilation.Delivery.Preservation
public import GameTheory.Analysis.Compilation.Delivery.Reach
public import GameTheory.Analysis.Compilation.Delivery.Results
public import GameTheory.Analysis.Compilation.Delivery.Settling
public import GameTheory.Analysis.Compilation.Delivery.Implementation
public import GameTheory.Analysis.Compilation.Delivery.Trembles
public import GameTheory.Analysis.Compilation.Delivery.Values

@[expose] public section

/-! # Games played through a delivery process

* `Decision` describes when to send, omit a choice or wait.
* `Outline` and `Settling` track the source history across deterministic steps.
* `Basic` states the delivery laws and payoff conditions.
* `Beliefs`, `Trembles` and `Consistency` give joint beliefs from a common perturbation.
* `Values`, `Equilibrium` and `Preservation` transport sequential optimality.
* `Results` and `Reach` recover the terminal law and source histories.
* `Implementation` gives preservation with the same strategy and belief witnesses.
* `Client` and `Deviation` handle the remaining choices in client policies.
-/
