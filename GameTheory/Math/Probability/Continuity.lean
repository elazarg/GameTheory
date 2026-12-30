module

/- Portions copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

/-
# Continuity for finite carriers and finitely supported laws

These statements use real coordinates in the finite-dimensional cases that
need them, without placing a topology on the semantic PMF carrier.
-/

public import GameTheory.Math.Probability.Convergence
public import GameTheory.Math.Probability.ExpectationAtoms

@[expose] public section

noncomputable section

namespace GameTheory.Math.Probability

variable {X α β : Type*} [TopologicalSpace X]

/-- Expectation is jointly continuous in finite-carrier masses and payoff
coordinates. -/
theorem continuous_pmf_expect [Finite α]
    (law : X → PMF α) (observable : X → α → ℝ)
    (hlaw : ∀ value, Continuous fun x => (law x value).toReal)
    (hobservable : ∀ value, Continuous fun x => observable x value) :
    Continuous fun x => expect (law x) (observable x) := by
  let _ : Fintype α := Fintype.ofFinite _
  simp_rw [expect_eq_sum]
  exact continuous_finsetSum _ fun value _ =>
    (hlaw value).mul (hobservable value)

/-- A finite-source PMF bind has continuously varying real mass at each
target atom when source and kernel masses vary continuously. -/
theorem continuous_pmf_bind_mass [Finite α]
    (law : X → PMF α) (kernel : X → α → PMF β)
    (hlaw : ∀ source, Continuous fun x => (law x source).toReal)
    (hkernel : ∀ source value, Continuous fun x => (kernel x source value).toReal)
    (value : β) :
    Continuous fun x => ((law x).bind (kernel x) value).toReal := by
  let _ : Fintype α := Fintype.ofFinite _
  have hformula (x : X) :
      ((law x).bind (kernel x) value).toReal =
        ∑ source : α, (law x source).toReal * (kernel x source value).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq
      (fun source => ENNReal.mul_ne_top ((law x).apply_ne_top source)
        ((kernel x source).apply_ne_top value))]
    simp only [ENNReal.toReal_mul, tsum_fintype]
  simp_rw [hformula]
  exact continuous_finsetSum _ fun source _ =>
    (hlaw source).mul (hkernel source value)

/-- A fixed finitely supported source law binds continuously varying kernels
to continuously varying masses; only kernels on the support matter. -/
theorem continuous_pmf_bind_mass_of_support_finite
    (law : PMF α) (hfinite : law.support.Finite) (kernel : X → α → PMF β)
    (hkernel : ∀ source ∈ law.support, ∀ value,
      Continuous fun x => (kernel x source value).toReal)
    (value : β) :
    Continuous fun x => (law.bind (kernel x) value).toReal := by
  have hformula (x : X) :
      (law.bind (kernel x) value).toReal =
        ∑ source ∈ hfinite.toFinset, (law source).toReal * (kernel x source value).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := hfinite.toFinset), ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro source _
      exact ENNReal.mul_ne_top (law.apply_ne_top source) ((kernel x source).apply_ne_top value)
    · intro source hsource
      have hzero : law source = 0 := by
        simpa [Set.Finite.mem_toFinset, PMF.mem_support_iff] using hsource
      simp [hzero]
  simp_rw [hformula]
  exact continuous_finsetSum _ fun source hsource =>
    continuous_const.mul (hkernel source (hfinite.mem_toFinset.mp hsource) value)

end GameTheory.Math.Probability

namespace GameTheory.Math.Probability

open Filter

/-- The expectation of a fixed finitely supported law converges along
observables converging on its support. -/
theorem expect_tendsto_of_support_finite {α : Type*} (law : PMF α)
    (finite : law.support.Finite) (values : ℕ → α → ℝ) (value : α → ℝ)
    (converges : ∀ entry ∈ law.support,
      Tendsto (fun n => values n entry) atTop (nhds (value entry))) :
    Tendsto (fun n => expect law (values n)) atTop (nhds (expect law value)) := by
  simp_rw [expect_eq_sum_of_support_finite law finite]
  exact tendsto_finsetSum _ fun entry supported =>
    (converges entry (finite.mem_toFinset.mp supported)).const_mul ((law entry).toReal)

/-- A finitely supported outer law passes convergence of its integrable
supported branches to the dependent bind. -/
theorem expect_bindOnSupport_tendsto_of_support_finite {α β : Type*} (law : PMF α)
    (finite : law.support.Finite)
    (kernels : ℕ → ∀ entry ∈ law.support, PMF β)
    (kernel : ∀ entry ∈ law.support, PMF β) (payoff : β → ℝ)
    (integrable : ∀ n entry supported, PayoffIntegrable (kernels n entry supported) payoff)
    (limitIntegrable : ∀ entry supported, PayoffIntegrable (kernel entry supported) payoff)
    (converges : ∀ entry (supported : entry ∈ law.support),
      Tendsto (fun n => expect (kernels n entry supported) payoff) atTop
        (nhds (expect (kernel entry supported) payoff))) :
    Tendsto (fun n => expect (law.bindOnSupport (kernels n)) payoff) atTop
      (nhds (expect (law.bindOnSupport kernel) payoff)) := by
  classical
  let value (next : ∀ entry ∈ law.support, PMF β) (entry : α) : ℝ :=
    if supported : entry ∈ law.support then expect (next entry supported) payoff else 0
  have tower (next : ∀ entry ∈ law.support, PMF β)
      (branches : ∀ entry supported, PayoffIntegrable (next entry supported) payoff) :
      expect (law.bindOnSupport next) payoff = expect law (value next) :=
    expect_bindOnSupport_tower_on_support law next payoff
      (payoffIntegrable_bindOnSupport_of_finite_support law next payoff finite branches)
      (value next) fun entry supported => by simp only [value, supported, ↓reduceDIte]
  have sequenceTower (n : ℕ) := tower (kernels n) (integrable n)
  simp_rw [sequenceTower, tower kernel limitIntegrable]
  apply expect_tendsto_of_support_finite law finite
  intro entry supported
  simpa only [value, supported, ↓reduceDIte] using converges entry supported

end GameTheory.Math.Probability
