module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Analysis.Protocol.VanishingFees
public import GameTheory.Analysis.Protocol.Decisions.SequentialFromNash
public import GameTheory.Core.UtilityComparison

@[expose] public section

/-! # Selecting equilibrium outcomes with two security strategies -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open GameTheory.Math.Probability

variable {E : ExecutionProtocol Bool} (M : InformationModel E) [Finite E.History]

/-- Suppose each player can secure its share of the entire available surplus while
ensuring its own terminal condition. Then some sequential equilibrium satisfies both
conditions on every supported path. Each condition may depend on the whole history. -/
theorem exists_sequentialEquilibrium_of_secure_conditions
    (memory : M.DecisionRecall) (fallback : (i : Bool) → M.Policy i)
    {fuel : Nat} (bounded : E.BoundedHorizon fuel)
    (u : E.History → Bool → ℝ) (v : Bool → ℝ) (condition : Bool → E.History → Prop)
    (ceiling : ∀ h, u h false + u h true ≤ v false + v true)
    (secure : ∀ (profile : Profile M.behavioralSignature) (i : Bool),
      ∃ alternative : M.BehavioralPolicy i,
        let law := M.runBehavioral (Profile.update (sig := M.behavioralSignature)
          profile i alternative) fuel
        v i ≤ expect law (u · i) ∧ ∀ h ∈ law.support, condition i h) :
    ∃ assessment : M.BehavioralAssessment,
      assessment.IsSequentialEquilibrium memory.decisionInformationAntichain
        bounded.wellFoundedHistories (fun i h => u h i) ∧
      ∀ h ∈ (M.runBehavioral assessment.strategy fuel).support, ∀ i, condition i h := by
  classical
  refine M.exists_sequentialEquilibrium_of_fees memory fallback bounded u condition
    fun fee positive assessment equilibrium h member i => ?_
  let value (h : E.History) (i : Bool) := u h i - if condition i h then 0 else fee
  let law := M.runBehavioral assessment.strategy fuel
  let game := M.toBehavioralGameForm fuel
  have : Finite game.sig.Outcome := inferInstanceAs (Finite E.History)
  have truncated := (assessment.isSequentialEquilibrium_iff_truncated_of_bounded M
    memory.decisionInformationAntichain bounded.wellFoundedHistories bounded
    (fun i h => value h i)).mp equilibrium
  have nash := ((assessment.isSequentialEquilibriumFor_iff_nash_and_unreached M memory bounded
    value).mp truncated).2.1
  have root := (isεNash_iff_expect_le_of_finite (form := game) value).1
    ((isNash_iff_isεNash_zero game value).mp nash)
  have lower (p : Bool) : v p ≤ expect law (value · p) := by
    obtain ⟨alt, guarantee, ok⟩ := secure assessment.strategy p
    have same := expect_congr_on_support (μ := M.runBehavioral
      (Profile.update (sig := M.behavioralSignature) assessment.strategy p alt) fuel)
      (f := (u · p)) (g := (value · p)) (fun h hm => by simp [value, ok h hm])
    have best := root p alt
    rw [add_zero] at best
    exact (guarantee.trans_eq same).trans best
  let pot := fun t => value t false + value t true
  have below (t : E.History) : pot t ≤ v false + v true := by
    have cap := ceiling t
    dsimp [pot, value]
    split_ifs <;> linarith
  have total := expect_add (μ := law) (f := (value · false)) (g := (value · true))
    (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
  have exactPot : expect law pot = v false + v true := le_antisymm
    (expect_le_const _ _ (payoffIntegrable_of_finite ..) _ fun t _ => below t)
    ((add_le_add (lower false) (lower true)).trans_eq total.symm)
  have full := expect_eq_const_of_le_on_support law pot _ (payoffIntegrable_of_finite ..)
    (fun t _ => below t) exactPot h member
  by_contra violated
  have cap := ceiling h
  dsimp [pot, value] at full
  cases i <;> split_ifs at full <;> first | contradiction | linarith

end GameTheory.Protocol.InformationModel
