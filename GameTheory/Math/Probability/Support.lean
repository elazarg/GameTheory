module

/- Portions copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

/-
Copyright (c) 2026 GameTheory contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace GameTheory.Math.Probability

/-- A PMF has full support when every point is possible. -/
def FullSupport {α : Type*} (μ : PMF α) : Prop :=
  ∀ a, a ∈ μ.support

/-- A supported point gives positive mass to every event containing it. -/
theorem outerMeasure_pos_of_mem_support {α : Type*} {μ : PMF α}
    {event : Set α} (a : α) (ha : a ∈ event) (hsupport : a ∈ μ.support) :
    0 < μ.toOuterMeasure event := by
  apply pos_iff_ne_zero.mpr
  intro hzero
  rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hzero
  exact (Set.disjoint_left.mp hzero hsupport ha)

/-- Every event has mass at most one under a PMF. -/
theorem outerMeasure_le_one {α : Type*} (μ : PMF α) (event : Set α) :
    μ.toOuterMeasure event ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc
    ∑' a : α, event.indicator μ a ≤ ∑' a : α, μ a := by
      apply tsum_le_tsum
      intro a
      by_cases ha : a ∈ event <;> simp [Set.indicator, ha]
    _ = 1 := μ.tsum_coe

/-- Event mass under a PMF is finite. -/
theorem outerMeasure_ne_top {α : Type*} (μ : PMF α) (event : Set α) :
    μ.toOuterMeasure event ≠ ⊤ := by
  exact ne_of_lt (lt_of_le_of_lt (outerMeasure_le_one μ event)
    ENNReal.one_lt_top)

/-- Real atom masses are at most one. -/
theorem pmf_toReal_apply_le_one {α : Type*} (μ : PMF α) (a : α) : (μ a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using μ.coe_le_one a)

/-- An atom has positive real mass exactly when it is in the support. -/
theorem pmf_toReal_pos_iff {α : Type*} {μ : PMF α} {a : α} :
    0 < (μ a).toReal ↔ a ∈ μ.support := by
  rw [ENNReal.toReal_pos_iff, PMF.mem_support_iff, pos_iff_ne_zero]
  exact and_iff_left (μ.apply_lt_top a)

/-- Laws with the same real atom masses are equal. -/
theorem pmf_ext_toReal {α : Type*} {μ ν : PMF α} (same : ∀ a, (μ a).toReal = (ν a).toReal) :
    μ = ν :=
  PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top a) (ν.apply_ne_top a)).mp
    (same a)

/-- Real event masses inherit monotonicity from a PMF outer measure. -/
theorem outerMeasure_toReal_mono {α : Type*} (μ : PMF α)
    {smaller larger : Set α} (hsubset : smaller ⊆ larger) :
    (μ.toOuterMeasure smaller).toReal ≤ (μ.toOuterMeasure larger).toReal := by
  apply ENNReal.toReal_mono (outerMeasure_ne_top μ larger)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  apply tsum_le_tsum
  intro a
  by_cases hsmall : a ∈ smaller
  · simp [Set.indicator, hsmall, hsubset hsmall]
  · by_cases hlarge : a ∈ larger <;>
      simp [Set.indicator, hsmall, hlarge]

/-- A subevent of a PMF-null event has zero real mass. -/
theorem outerMeasure_toReal_eq_zero_of_subset {α : Type*} (μ : PMF α)
    {smaller larger : Set α} (hsubset : smaller ⊆ larger)
    (hzero : μ.toOuterMeasure larger = 0) :
    (μ.toOuterMeasure smaller).toReal = 0 := by
  have hsmall : μ.toOuterMeasure smaller = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hzero ⊢
    exact hzero.mono_right hsubset
  simp [hsmall]

/-- Injective relabeling reflects equality of ordinary probability laws. -/
theorem pmf_map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (PMF.map f) := by
  intro first second hequal
  let : Nonempty α := ⟨first.support_nonempty.choose⟩
  have hback := congrArg (PMF.map (Function.invFun f)) hequal
  rw [PMF.map_comp, PMF.map_comp] at hback
  have hleft : Function.invFun f ∘ f = id := by
    funext value
    exact Function.leftInverse_invFun hf value
  simpa only [hleft, PMF.map_id] using hback

/-- An injective relabeling preserves each atom mass at its image. -/
theorem pmf_map_apply_of_injective {α β : Type*} (μ : PMF α)
    {f : α → β} (hf : Function.Injective f) (a : α) :
    (μ.map f) (f a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hba
    have hne : f a ≠ f b := fun heq => hba (hf heq).symm
    simp [hne]

theorem pmf_eq_pure_of_support_subset_singleton {α : Type*}
    (μ : PMF α) (a : α) (h : μ.support ⊆ ({a} : Set α)) :
    μ = PMF.pure a := by
  have hs : μ.support = ({a} : Set α) := by
    apply Set.Subset.antisymm h
    obtain ⟨x, hx⟩ := μ.support_nonempty
    have hxa := Set.mem_singleton_iff.mp (h hx)
    rw [← hxa]
    exact Set.singleton_subset_iff.mpr hx
  apply PMF.ext
  intro x
  by_cases hxa : x = a
  · subst x
    simpa [PMF.pure_apply] using (μ.apply_eq_one_iff a).2 hs
  · simp only [PMF.pure_apply, hxa, ite_false]
    have hx : x ∉ μ.support := by
      intro hp
      exact hxa (Set.mem_singleton_iff.mp (h hp))
    exact μ.apply_eq_zero_iff x |>.2 hx

theorem eq_pure_of_subsingleton {α : Type*} [Subsingleton α]
    (μ : PMF α) (a : α) : μ = PMF.pure a := by
  have hsum : (∑' b, μ b) = μ a :=
    tsum_eq_single a (fun b hb => (hb (Subsingleton.elim b a)).elim)
  have hμ : μ a = 1 := hsum.symm.trans (PMF.tsum_coe μ)
  ext b
  have h : b = a := Subsingleton.elim b a
  subst b
  simp [hμ]

theorem bind_congr_on_support {α β : Type*} (μ : PMF α)
    {f g : α → PMF β} (hfg : ∀ a ∈ μ.support, f a = g a) :
    μ.bind f = μ.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ μ.support
  · rw [hfg a ha]
  · have hzero : μ a = 0 := μ.apply_eq_zero_iff a |>.2 ha
    simp [hzero]

/-- Pushforwards agree when their functions agree everywhere the law can draw. -/
theorem map_congr_on_support {α β : Type*} (μ : PMF α) {f g : α → β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact bind_congr_on_support μ fun a ha => by rw [Function.comp_apply, h a ha]; rfl

/-- Equal summary laws may be composed with continuations agreeing on every
pair of supported inputs with the same summary. -/
theorem bind_eq_of_map_eq {α β γ δ : Type*} (μ : PMF α) (ν : PMF β)
    (f : α → γ) (g : β → γ) (hmap : μ.map f = ν.map g)
    (F : α → PMF δ) (H : β → PMF δ)
    (hagree : ∀ a ∈ μ.support, ∀ b ∈ ν.support, f a = g b → F a = H b) :
    μ.bind F = ν.bind H := by
  classical
  let representative (c : γ) : β :=
    if h : ∃ b ∈ ν.support, g b = c then h.choose else ν.support_nonempty.choose
  let kernel (c : γ) := H (representative c)
  have hrep (c : γ) (hc : c ∈ (ν.map g).support) :
      representative c ∈ ν.support ∧ g (representative c) = c := by
    have hex : ∃ b ∈ ν.support, g b = c := by simpa using hc
    simp only [representative, hex, ↓reduceDIte]
    exact hex.choose_spec
  have hfirst (a : α) (ha : a ∈ μ.support) : F a = kernel (f a) := by
    have hc : f a ∈ (ν.map g).support := by
      rw [← hmap, PMF.support_map]
      exact ⟨a, ha, rfl⟩
    exact hagree a ha _ (hrep _ hc).1 (hrep _ hc).2.symm
  have hsecond (b : β) (hb : b ∈ ν.support) : H b = kernel (g b) := by
    have hc : g b ∈ (μ.map f).support := by
      rw [hmap, PMF.support_map]
      exact ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := (show g b ∈ f '' μ.support by simpa using hc)
    rw [← hagree a ha b hb hab, ← hab]
    exact hfirst a ha
  calc
    μ.bind F = (μ.map f).bind kernel := by
      rw [PMF.bind_map]
      exact bind_congr_on_support μ hfirst
    _ = (ν.map g).bind kernel := congrArg (fun law => law.bind kernel) hmap
    _ = ν.bind H := by
      rw [PMF.bind_map]
      exact bind_congr_on_support ν fun b hb => (hsecond b hb).symm

theorem bindOnSupport_congr {α β : Type*} (μ : PMF α)
    {f g : ∀ a ∈ μ.support, PMF β}
    (hfg : ∀ a ha, f a ha = g a ha) :
    μ.bindOnSupport f = μ.bindOnSupport g := by
  ext b
  rw [PMF.bindOnSupport_apply, PMF.bindOnSupport_apply]
  apply tsum_congr
  intro a
  by_cases hzero : μ a = 0
  · simp [hzero]
  · have ha : a ∈ μ.support := hzero
    simp only [hzero, ↓reduceDIte]
    rw [hfg a ha]

theorem bindOnSupport_eq_bind_of_eq_on_support {α β : Type*} (μ : PMF α)
    {f : ∀ a ∈ μ.support, PMF β} {g : α → PMF β}
    (hfg : ∀ a ha, f a ha = g a) :
    μ.bindOnSupport f = μ.bind g := by
  calc
    μ.bindOnSupport f = μ.bindOnSupport (fun a _ => g a) := by
      apply bindOnSupport_congr
      exact hfg
    _ = μ.bind g := PMF.bindOnSupport_eq_bind μ g

/-- Injectivity on the source support makes a support-indexed pure bind preserve
the point mass of every supported image. -/
theorem bindOnSupport_pure_apply_of_injective {α β : Type*} (μ : PMF α)
    (f : ∀ a ∈ μ.support, β)
    (hf : ∀ a ha b hb, f a ha = f b hb → a = b)
    (a : α) (ha : a ∈ μ.support) :
    (μ.bindOnSupport fun b hb => PMF.pure (f b hb)) (f a ha) = μ a := by
  classical
  obtain ⟨fallback, hfallback⟩ := μ.support_nonempty
  let total : α → β := fun b =>
    if hb : μ b ≠ 0 then f b ((PMF.mem_support_iff μ b).mpr hb)
    else f fallback hfallback
  have hmap : μ.bindOnSupport (fun b hb => PMF.pure (f b hb)) =
      PMF.map total μ := by
    calc
      μ.bindOnSupport (fun b hb => PMF.pure (f b hb)) =
          μ.bindOnSupport (fun b _ => PMF.pure (total b)) := by
        apply bindOnSupport_congr
        intro b hb
        have hnz : μ b ≠ 0 := (PMF.mem_support_iff μ b).mp hb
        simp only [total, dite_eq_left hnz]
      _ = μ.bind (fun b => PMF.pure (total b)) := PMF.bindOnSupport_eq_bind _ _
      _ = PMF.map total μ := PMF.bind_pure_comp _ _
  rw [hmap, PMF.map_apply, tsum_eq_single a]
  · have hnz : μ a ≠ 0 := (PMF.mem_support_iff μ a).mp ha
    simp only [total, dite_eq_left hnz]
    simp
  · intro b hba
    by_cases hnz : μ b ≠ 0
    · have hb : b ∈ μ.support := (PMF.mem_support_iff μ b).mpr hnz
      have hne : f a ha ≠ f b hb := fun heq => hba (hf a ha b hb heq).symm
      simp [total, hnz, hne]
    · have hzero : μ b = 0 := not_ne_iff.mp hnz
      simp [total, hzero]

theorem map_bindOnSupport {α β γ : Type*} (μ : PMF α)
    (f : ∀ a ∈ μ.support, PMF β) (g : β → γ) :
    (μ.bindOnSupport f).map g =
      μ.bindOnSupport (fun a ha => PMF.map g (f a ha)) := by
  calc
    (μ.bindOnSupport f).map g =
        (μ.bindOnSupport f).bindOnSupport (fun b _ => PMF.pure (g b)) := by
      rw [PMF.bindOnSupport_eq_bind, ← PMF.bind_pure_comp]
      rfl
    _ = μ.bindOnSupport (fun a ha =>
        (f a ha).bindOnSupport (fun b _ => PMF.pure (g b))) :=
      PMF.bindOnSupport_bindOnSupport μ f (fun b _ => PMF.pure (g b))
    _ = μ.bindOnSupport (fun a ha => PMF.map g (f a ha)) := by
      apply bindOnSupport_congr
      intro a ha
      rw [PMF.bindOnSupport_eq_bind, ← PMF.bind_pure_comp]
      rfl

theorem map_bindOnSupport_const {α β γ : Type*} {μ : PMF α}
    {f : ∀ a ∈ μ.support, PMF β} {ν : PMF γ} (g : β → γ)
    (h : ∀ a ha, PMF.map g (f a ha) = ν) :
    PMF.map g (μ.bindOnSupport f) = ν := by
  rw [map_bindOnSupport]
  rw [bindOnSupport_eq_bind_of_eq_on_support μ h]
  exact PMF.bind_const μ ν

theorem bindOnSupport_bind {α β γ : Type*} (μ : PMF α)
    (f : ∀ a ∈ μ.support, PMF β) (g : β → PMF γ) :
    (μ.bindOnSupport f).bind g =
      μ.bindOnSupport (fun a ha => (f a ha).bind g) := by
  calc
    (μ.bindOnSupport f).bind g =
        (μ.bindOnSupport f).bindOnSupport (fun b _ => g b) :=
      (PMF.bindOnSupport_eq_bind _ _).symm
    _ = μ.bindOnSupport (fun a ha =>
        (f a ha).bindOnSupport (fun b _ => g b)) :=
      PMF.bindOnSupport_bindOnSupport μ f (fun b _ => g b)
    _ = μ.bindOnSupport (fun a ha => (f a ha).bind g) := by
      apply bindOnSupport_congr
      intro a ha
      exact PMF.bindOnSupport_eq_bind _ _

theorem bind_bindOnSupport_comm {α β γ : Type*} (μ : PMF α) (ν : PMF β)
    (f : α → ∀ b ∈ ν.support, PMF γ) :
    μ.bind (fun a => ν.bindOnSupport (f a)) =
      ν.bindOnSupport (fun b hb => μ.bind (fun a => f a b hb)) := by
  calc
    μ.bind (fun a => ν.bindOnSupport (f a)) =
        μ.bindOnSupport (fun a _ => ν.bindOnSupport (f a)) :=
      (PMF.bindOnSupport_eq_bind μ _).symm
    _ = ν.bindOnSupport (fun b hb =>
        μ.bindOnSupport (fun a _ => f a b hb)) :=
      PMF.bindOnSupport_comm μ ν (fun a _ b hb => f a b hb)
    _ = ν.bindOnSupport (fun b hb => μ.bind (fun a => f a b hb)) := by
      apply bindOnSupport_congr
      intro b hb
      exact PMF.bindOnSupport_eq_bind μ _

variable {α β γ δ : Type*}

open Classical in
/-- The real mass of a point law. -/
theorem toReal_pure_apply (b a : α) : ((PMF.pure b) a).toReal = if a = b then 1 else 0 := by
  rw [PMF.pure_apply]
  split_ifs <;> simp

/-- The real atom masses of a law on a finite carrier sum to one. -/
theorem pmf_sum_toReal_eq_one [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  have total := μ.tsum_coe
  rw [tsum_fintype] at total
  rw [← ENNReal.toReal_sum fun a _ => μ.apply_ne_top a, total, ENNReal.toReal_one]

/-- A constant pushforward is the point law. Mathlib states this for the
constant-function combinator, which `simp` does not match against a literal
`fun _ => b`. -/
theorem pmf_map_fun_const (μ : PMF α) (b : β) : μ.map (fun _ => b) = PMF.pure b :=
  PMF.map_const μ b

/-- Laws that agree on what is read agree on everything that can be told from it. -/
theorem map_congr_of_factors {law law' : PMF α} (read : α → β) (tell : α → γ)
    (same : law.map read = law'.map read) (factors : ∀ {a b}, read a = read b → tell a = tell b) :
    law.map tell = law'.map tell := by
  obtain ⟨a, _⟩ := law.support_nonempty
  have through : Function.extend read tell (fun _ => tell a) ∘ read = tell :=
    funext fun b => Function.FactorsThrough.extend_apply (fun _ _ => factors) _ b
  rw [← through, ← PMF.map_comp, ← PMF.map_comp, same]

/-- An atom has zero real mass exactly when it lies outside the support. -/
theorem pmf_toReal_eq_zero_iff {μ : PMF α} {a : α} : (μ a).toReal = 0 ↔ a ∉ μ.support := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (μ.apply_ne_top a), PMF.apply_eq_zero_iff]

/-- When only one supported branch can produce an outcome, the outcome's mass
is that branch's mass times its conditional mass. -/
theorem bind_apply_of_unique_branch (law : PMF α) (branch : α → PMF β)
    (outcome : β) (selected : α)
    (unique : ∀ value ∈ law.support, outcome ∈ (branch value).support → value = selected) :
    (law.bind branch) outcome = law selected * branch selected outcome := by
  rw [PMF.bind_apply, tsum_eq_single selected]
  intro value different
  by_cases supported : value ∈ law.support
  · have absent : outcome ∉ (branch value).support := fun present =>
      different (unique value supported present)
    rw [(PMF.apply_eq_zero_iff _ _).mpr absent, mul_zero]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr supported, zero_mul]

/-- Support-dependent binds transport across equality of their source laws
when corresponding branches agree. -/
theorem bindOnSupport_congr_measure {μ ν : PMF α} (same : μ = ν)
    (f : ∀ a ∈ μ.support, PMF β) (g : ∀ a ∈ ν.support, PMF β)
    (agree : ∀ a ha hb, f a ha = g a hb) :
    μ.bindOnSupport f = ν.bindOnSupport g := by
  subst ν
  exact bindOnSupport_congr μ fun a ha => agree a ha ha

/-- A support-dependent continuation after a pushforward can instead be
evaluated at each original draw. The pushforward need not be injective. -/
theorem bindOnSupport_map {γ : Type*} (law : PMF α) (f : α → β)
    (next : ∀ value ∈ (law.map f).support, PMF γ) :
    (law.map f).bindOnSupport next = law.bindOnSupport fun value supported =>
      next (f value) (by rw [PMF.support_map]; exact ⟨value, supported, rfl⟩) := by
  classical
  obtain ⟨someValue, someSupported⟩ := (law.map f).support_nonempty
  let total : β → PMF γ := fun value =>
    if supported : value ∈ (law.map f).support then next value supported
    else next someValue someSupported
  have agrees : ∀ value (supported : value ∈ (law.map f).support),
      next value supported = total value := by
    intro value supported
    simp only [total, supported, ↓reduceDIte]
  rw [bindOnSupport_eq_bind_of_eq_on_support _ agrees, PMF.bind_map]
  symm
  apply bindOnSupport_eq_bind_of_eq_on_support
  intro value supported
  exact agrees (f value) (by rw [PMF.support_map]; exact ⟨value, supported, rfl⟩)

/-- Finitely many finitely supported branches from a finitely supported law
give a finitely supported mixture. -/
theorem bind_support_finite {p : PMF α} {f : α → PMF β} (finite : p.support.Finite)
    (branches : ∀ a ∈ p.support, (f a).support.Finite) : (p.bind f).support.Finite := by
  rw [PMF.support_bind]
  exact finite.biUnion branches

/-- Retype a law whose entire support satisfies a predicate. This does not
condition or renormalize the law. -/
noncomputable def pmfToSubtype (law : PMF α) {P : α → Prop}
    (supported : ∀ value ∈ law.support, P value) : PMF {value // P value} :=
  law.bindOnSupport fun value member => PMF.pure ⟨value, supported value member⟩

@[simp] theorem map_val_pmfToSubtype (law : PMF α) {P : α → Prop}
    (supported : ∀ value ∈ law.support, P value) :
    (pmfToSubtype law supported).map Subtype.val = law := by
  rw [pmfToSubtype, map_bindOnSupport,
    bindOnSupport_eq_bind_of_eq_on_support _ (g := PMF.pure) fun _ _ => PMF.pure_map _ _,
    PMF.bind_pure]

theorem map_pmfToSubtype (law : PMF α) {P : α → Prop}
    (supported : ∀ value ∈ law.support, P value) (f : α → β) :
    (pmfToSubtype law supported).map (fun value => f value.1) = law.map f := by
  change (pmfToSubtype law supported).map (f ∘ Subtype.val) = law.map f
  rw [← PMF.map_comp, map_val_pmfToSubtype]

/-- Iterating a kernel after an initial bind is the bind of the iterates. -/
theorem iterate_bind (kernel : β → PMF β) (count : Nat) (law : PMF α)
    (start : α → PMF β) :
    (fun distribution => distribution.bind kernel)^[count] (law.bind start) =
      law.bind (fun value => (fun distribution => distribution.bind kernel)^[count]
        (start value)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [Function.iterate_succ_apply', ih, PMF.bind_bind]

end GameTheory.Math.Probability
