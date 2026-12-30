module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.Information

@[expose] public section

/-! # Joint behavioral laws and their player marginals -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability

variable {ι : Type*} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- A player's marginal of a behavioral joint draw is the law of its local
action. Only the set of movers at the current state needs to be finite. -/
theorem behavioralJoint_map_eval [E.FiniteMovers]
    (policies : ∀ i, M.BehavioralPolicy i) {state : E.State}
    (trace : E.Trace state) (running : ¬ E.terminal state) (who : ι) :
    (M.behavioralJoint policies trace running).map (fun draw => draw.1 who) =
      (policies who (M.infoOf who trace)).map Subtype.val := by
  have marginal := finitaryProduct_map_eval
    (fun i => policies i (M.infoOf i trace)) (E.movers state) who
    (or_iff_not_imp_left.mpr (M.isPointMass_of_not_mem_movers policies trace who))
  rw [behavioralJoint, ← marginal, PMF.map_comp, PMF.map_comp]
  rfl

/-- For finitely many players, forgetting legality gives the product of their
local action laws, including the forced choices of inactive players. -/
theorem behavioralJoint_map_val_eq_product [Fintype ι]
    (policies : ∀ i, M.BehavioralPolicy i) {state : E.State}
    (trace : E.Trace state) (running : ¬ E.terminal state) :
    (M.behavioralJoint policies trace running).map Subtype.val =
      independentProduct (fun i => (policies i (M.infoOf i trace)).map Subtype.val) := by
  rw [M.behavioralJoint_eq_independentProduct, PMF.map_comp, ← independentProduct_map]
  rfl

end GameTheory.Protocol.InformationModel
