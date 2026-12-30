module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.Beliefs.CrossSiteBeliefs
public import GameTheory.Math.Probability.Support
public import GameTheory.Analysis.Protocol.InformationLocalization

@[expose] public section

/-! # Consistent beliefs at a decision reached surely from a public history -/

noncomputable section
namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol
variable {ι : Type} {E : ExecutionProtocol ι} [E.FiniteMovers]
  (M : InformationModel E)

/-- If a fixed number of steps from a public history always reaches one decision
site, the consistent posterior is exactly that history law. This holds even if
the public history has zero equilibrium reach. -/
theorem belief_map_eq_runFrom_public_prefix
    (a : M.BehavioralAssessment) (anti : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent anti) (i : ι) (s : M.InformationSite i)
    (root : E.History) (fuel : ℕ)
    (ancestor : ∀ h : M.InformationHistory i s.1, E.HistoryReaches root h.1)
    (visits : ∀ h ∈ (M.runBehavioralFrom a.strategy fuel root).support,
      M.infoOf i h.trace = s.1 ∧ ¬ E.terminal h.state) :
    (a.belief i s).map Subtype.val = M.runBehavioralFrom a.strategy fuel root := by
  classical
  let run := M.runBehavioralFrom a.strategy
  let inFiber := fun h (mem : h ∈ (run fuel root).support) => (visits h mem).1
  let conditional : PMF (M.InformationHistory i s.1) := pmfToSubtype (run fuel root) inFiber
  have forget : conditional.map Subtype.val = run fuel root := map_val_pmfToSubtype _ _
  have depth (n : ℕ) (h : M.InformationHistory i s.1) (hit : h.1 ∈ (run n root).support) :
      h.1.trace.length = root.trace.length + fuel := by
    have atCut (k : E.History) (mem : k ∈ (run fuel root).support) :=
      (M.terminal_or_trace_length_eq_of_mem_support_runBehavioralFrom a.strategy fuel root k
        mem).resolve_left (visits k mem).2
    rcases le_total n fuel with early | late
    · obtain ⟨k, after⟩ := (run (fuel - n) h.1).support_nonempty
      have atK : k ∈ (run fuel root).support := by
        change k ∈ (M.runBehavioralFrom _ fuel root).support
        rw [← Nat.add_sub_of_le early, M.runBehavioralFrom_add]
        exact (PMF.mem_support_bind_iff ..).mpr ⟨h.1, hit, after⟩
      have same := M.siteHistory_antichain (anti i s) h.1 k h.2 (visits k atK).1
        ⟨_, M.runBehavioralFrom_reachesWithin _ _ _ _ after⟩
      rw [same]
      exact atCut k atK
    · change h.1 ∈ (M.runBehavioralFrom _ n root).support at hit
      rw [← Nat.add_sub_of_le late, M.runBehavioralFrom_add] at hit
      obtain ⟨k, atK, after⟩ := (PMF.mem_support_bind_iff ..).mp hit
      have same := M.siteHistory_antichain (anti i s) k h.1 (visits k atK).1 h.2
        ⟨_, M.runBehavioralFrom_reachesWithin _ _ _ _ after⟩
      rw [← same]
      exact atCut k atK
  rw [M.belief_eq_of_common_ancestor a anti consistent i s root ancestor conditional]
  · exact forget
  · intro h
    have mass := congrFun (congrArg DFunLike.coe forget) h.1
    rw [pmf_map_apply_of_injective _ Subtype.val_injective h] at mass
    rw [mass]
    by_cases len : h.1.trace.length = root.trace.length + fuel
    · rw [len, Nat.add_sub_cancel_left]
    · have never (n : ℕ) : h.1 ∉ (run n root).support := fun mem => len (depth n h mem)
      exact ((PMF.apply_eq_zero_iff ..).mpr (never fuel)).trans
        ((PMF.apply_eq_zero_iff ..).mpr (never _)).symm

end GameTheory.Protocol.InformationModel
