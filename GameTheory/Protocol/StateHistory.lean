module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Protocol.SingleStep

@[expose] public section

/-! # Games in which a state determines its history

If no two histories of a game end in the same state, then the game can be followed by its
states alone (`GameTheory.Protocol.ExecutionProtocol.historyAt?`).

If something can be read from some states only, then
`GameTheory.Protocol.ExecutionProtocol.History.readAll` reads the last state of a history as long as
all states before it can be read.
-/

noncomputable section

namespace GameTheory.Protocol.ExecutionProtocol

open Math.Probability

variable {ι : Type*} (E : ExecutionProtocol ι)

open Classical in
/-- The history that ends in a state, if there is one. -/
def historyAt? (state : E.State) : Option E.History :=
  if found : ∃ h : E.History, h.state = state then some found.choose else none

variable {E}

theorem historyAt?_eq_some (tree : Function.Injective fun h : E.History => h.state)
    {state : E.State} {h : E.History} : E.historyAt? state = some h ↔ h.state = state := by
  unfold historyAt?
  constructor
  · intro same
    split at same
    · rename_i found
      rw [← Option.some.inj same]
      exact found.choose_spec
    · cases same
  · rintro rfl
    have found : ∃ k : E.History, k.state = h.state := ⟨h, rfl⟩
    rw [dite_eq_left found]
    exact congrArg some (tree found.choose_spec)

theorem historyAt?_extend (tree : Function.Injective fun h : E.History => h.state)
    (h : E.History) {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint)
    {target : E.State} (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support) :
    E.historyAt? target = some (h.extend legal reached) :=
  (historyAt?_eq_some tree).mpr rfl

/-- A step of the game, seen at the states. -/
theorem History.follow_map_some (tree : Function.Injective fun h : E.History => h.state)
    (h : E.History) {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint) :
    (h.follow joint).map some = (E.step h.state ⟨joint, legal⟩).map E.historyAt? :=
  h.follow_map_eq legal some E.historyAt? fun _ reached =>
    (historyAt?_extend tree h legal reached).symm

/-! ## Reading the states on the way -/

section Reading

variable {α : Type*} (read : E.State → Option α)

/-- Read the last state of a trace provided every earlier state can be read. -/
def Trace.readAll : {state : E.State} → E.Trace state → Option α
  | _, .start => read E.init
  | state, .extend prior _ _ _ => (Trace.readAll prior).bind fun _ => read state

/-- What can be read from the last state, if something can be read from every state on the way. -/
def History.readAll (h : E.History) : Option α := h.trace.readAll read

variable {read} {h : E.History}

theorem History.readAll_next {a : α} (moved : h ≠ E.initHistory)
    (before : h.prior.readAll read = some a) : h.readAll read = read h.state := by
  obtain ⟨_, trace⟩ := h
  cases trace with
  | start => exact (moved rfl).elim
  | extend prior => exact congrArg (Option.bind · fun _ => _) before

theorem History.readAll_eq_none (before : h.prior.readAll read = none) :
    h.readAll read = none := by
  obtain ⟨_, trace⟩ := h
  cases trace with
  | start => exact before
  | extend prior => exact congrArg (Option.bind · fun _ => _) before

theorem History.read_of_readAll {a : α} (found : h.readAll read = some a) :
    read h.state = some a := by
  by_cases first : h = E.initHistory
  · subst first
    exact found
  · cases before : h.prior.readAll read with
    | none => cases (History.readAll_eq_none before).symm.trans found
    | some => exact (History.readAll_next first before).symm.trans found

/-- If nothing can be read after a state that cannot be read, then it is enough to look at the last
state. -/
theorem History.readAll_eq (stops : ∀ h : E.History, read h.prior.state = none →
    read h.state = none) (h : E.History) : h.readAll read = read h.state := by
  obtain ⟨_, trace⟩ := h
  induction trace with
  | start => rfl
  | @extend source target prior joint legal reached ih =>
      cases before : read source with
      | none =>
          exact (History.readAll_eq_none (h := ⟨_, .extend prior joint legal reached⟩)
            (ih.trans before)).trans (stops ⟨_, .extend prior joint legal reached⟩ before).symm
      | some =>
          exact History.readAll_next (h := ⟨_, .extend prior joint legal reached⟩)
            (History.extend_ne_initHistory ⟨_, prior⟩ legal reached) (ih.trans before)

/-- After a step from a history that can be read, only the new state matters. -/
theorem History.follow_readAll {a : α} (before : h.readAll read = some a)
    {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint) :
    (h.follow joint).map (History.readAll read) =
      (h.follow joint).map fun later => read later.state :=
  map_congr_on_support _ fun later member => by
    obtain ⟨moved, prior⟩ := History.prior_of_mem_follow legal member
    exact History.readAll_next moved (by rwa [prior])

end Reading

end GameTheory.Protocol.ExecutionProtocol
