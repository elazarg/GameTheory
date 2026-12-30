module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # Choices drawn from an auxiliary observation

A hidden state is observed through a view and an auxiliary result whose law
depends on the state only through the view. A phase run from each point then
produces a new result and a choice. The phase law may depend on the point only
through the old result, and the new result determines both the old view and
the choice. Then the choice is a behavioral kernel of the old view alone (the
mixture of the phase over the conditional result law), and the new result
again depends on the new state only through its new view.

This is the one-step form of Kuhn's argument that private randomness which is
independent of the hidden state, given what a player knows, can be simulated by
that player.
-/

noncomputable section

namespace GameTheory.Math.Probability

/-- Disintegrating a result law through a result-determined choice. -/
theorem map_result_choice {Choice Result Target : Type*} (law : PMF Result)
    (choose : Result → Choice) (target : Choice → Result → Target) :
    law.map (fun result => target (choose result) result) =
      (law.map choose).bind fun choice =>
        (fiberPosterior law choose choice).map (target choice) := by
  conv_lhs => rw [← fiberPosterior_reconstruct law choose]
  rw [PMF.map_bind]
  apply bind_congr_on_support _
  intro choice chosen
  apply map_congr_on_support _
  intro result member
  rw [fiberPosterior_support law choose choice chosen] at member
  rw [show choose result = choice from member.1]

/-- **A choice read off an observation is a choice of the observer.** A phase runs from a hidden
state; what is observed at its end depends only on what was observed before. The observation at the
end determines a choice, and the new state is the old one advanced by this choice. If the view of
the new state determines the old view and the choice, then the choice has a law that depends only
on the old view, and what is observed at the end depends on the new state only through its view. -/
theorem exists_read_choice_factorization
    {Seed Source View Result Final NextResult Choice NextSource NextView : Type*}
    (prior : PMF Seed) (source : Seed → Source) (read : Seed → Result)
    (view : Source → View) (noise : View → PMF Result)
    (factor : prior.map (fun seed => (source seed, read seed)) =
      (prior.map source).bind fun config =>
        (noise (view config)).map fun extra => (config, extra))
    (phase : Seed → PMF Final) (out : Final → NextResult)
    (coupled : ∀ left ∈ prior.support, ∀ right ∈ prior.support,
      read left = read right → (phase left).map out = (phase right).map out)
    (pick : NextResult → Choice) (advance : Source → Choice → NextSource)
    (nextView : NextSource → NextView)
    (reflects : ∀ left ∈ prior.support, ∀ leftFinal ∈ (phase left).support,
      ∀ right ∈ prior.support, ∀ rightFinal ∈ (phase right).support,
      nextView (advance (source left) (pick (out leftFinal))) =
          nextView (advance (source right) (pick (out rightFinal))) →
        view (source left) = view (source right) ∧
          pick (out leftFinal) = pick (out rightFinal)) :
    ∃ kernel : View → PMF Choice, ∃ nextNoise : NextView → PMF NextResult,
      (∀ seed ∈ prior.support, ∀ choice ∈ (kernel (view (source seed))).support,
        ∃ other ∈ prior.support, source other = source seed ∧
          ∃ final ∈ (phase other).support, pick (out final) = choice) ∧
      (prior.bind fun seed => (phase seed).map fun final =>
          (advance (source seed) (pick (out final)), out final)) =
        ((prior.map source).bind fun config => (kernel (view config)).map (advance config)).bind
          fun next => (nextNoise (nextView next)).map fun extra => (next, extra) := by
  classical
  obtain ⟨result, configLaw⟩ := exists_updated_observation_kernel_of_readout prior source read
    view noise factor (fun _ => PMF.pure Unit.unit) (fun config _ => config) view
    (fun seed _ => (phase seed).map out)
    (fun _ _ _ _ _ _ _ _ same => same)
    (fun left leftSupport _ _ right rightSupport _ _ _ same =>
      coupled left leftSupport right rightSupport same)
  have joint : (prior.bind fun seed => (phase seed).map fun final => (source seed, out final)) =
      (prior.map source).bind fun config =>
        (result (view config)).map fun extra => (config, extra) := by
    simpa only [PMF.pure_bind, PMF.pure_map, PMF.bind_pure, PMF.map_comp,
      Function.comp_def] using configLaw
  have realized (seed : Seed) (supported : seed ∈ prior.support) (choice : Choice)
      (chosen : choice ∈ ((result (view (source seed))).map pick).support) :
      ∃ other ∈ prior.support, source other = source seed ∧
        ∃ final ∈ (phase other).support, pick (out final) = choice := by
    obtain ⟨extra, member, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
    have pair : (source seed, extra) ∈ ((prior.map source).bind fun config =>
        (result (view config)).map fun extra => (config, extra)).support :=
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨source seed,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨seed, supported, rfl⟩,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨extra, member, rfl⟩⟩
    rw [← joint] at pair
    obtain ⟨other, otherSupport, paired⟩ := (PMF.mem_support_bind_iff _ _ _).mp pair
    obtain ⟨final, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp paired
    obtain ⟨sameSource, sameConfig⟩ := Prod.mk.inj same
    exact ⟨other, otherSupport, sameSource, final, reached, congrArg pick sameConfig⟩
  let posterior := fun next : NextView =>
    if present : ∃ seed ∈ prior.support, ∃ final ∈ (phase seed).support,
        nextView (advance (source seed) (pick (out final))) = next then
      fiberPosterior (result (view (source present.choose))) pick
        (pick (out present.choose_spec.2.choose))
    else prior.bind fun seed => (phase seed).map out
  have posterior_eq (seed : Seed) (supported : seed ∈ prior.support) (choice : Choice)
      (chosen : choice ∈ ((result (view (source seed))).map pick).support) :
      posterior (nextView (advance (source seed) choice)) =
        fiberPosterior (result (view (source seed))) pick choice := by
    obtain ⟨other, otherSupport, sameSource, final, reached, rfl⟩ :=
      realized seed supported choice chosen
    have present : ∃ first ∈ prior.support, ∃ last ∈ (phase first).support,
        nextView (advance (source first) (pick (out last))) =
          nextView (advance (source seed) (pick (out final))) :=
      ⟨other, otherSupport, final, reached, by rw [sameSource]⟩
    simp only [posterior, dite_eq_left present]
    obtain ⟨views, choices⟩ := reflects _ present.choose_spec.1 _
      present.choose_spec.2.choose_spec.1 other otherSupport final reached (by
        rw [sameSource]
        exact present.choose_spec.2.choose_spec.2)
    rw [views, choices, sameSource]
  refine ⟨fun observed => (result observed).map pick, posterior, realized, ?_⟩
  calc
    _ = (prior.bind fun seed => (phase seed).map fun final => (source seed, out final)).map
        fun pair => (advance pair.1 (pick pair.2), pair.2) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    _ = (prior.map source).bind fun config => ((result (view config)).map pick).bind
        fun choice => (posterior (nextView (advance config choice))).map fun extra =>
          (advance config choice, extra) := by
      rw [joint, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      apply bind_congr_on_support _
      intro config supported
      obtain ⟨seed, seedSupport, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      refine (map_result_choice (result (view (source seed))) pick
        (fun choice extra => (advance (source seed) choice, extra))).trans
          (bind_congr_on_support _ fun choice chosen => ?_)
      rw [posterior_eq seed seedSupport choice chosen]
    _ = _ := by
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- The same, if the choice is not read off directly: the observation at the end determines the
view of the new state, and this view determines the choice. The state may be decoded into another
type. At a view that does not occur, the choice has a given fallback law. -/
theorem exists_observed_choice_factorization
    {Seed Source View Result Final NextResult Choice NextSource NextView Decoded : Type*}
    [Nonempty Choice]
    (prior : PMF Seed) (source : Seed → Source) (read : Seed → Result)
    (view : Source → View) (noise : View → PMF Result)
    (factor : prior.map (fun seed => (source seed, read seed)) =
      (prior.map source).bind fun config =>
        (noise (view config)).map fun extra => (config, extra))
    (phase : Seed → PMF Final) (out : Final → NextResult)
    (coupled : ∀ left ∈ prior.support, ∀ right ∈ prior.support,
      read left = read right → (phase left).map out = (phase right).map out)
    (advance : Source → Choice → NextSource) (nextView : NextSource → NextView)
    (decode : Seed → Final → Decoded) (embed : NextSource → Decoded)
    (decoded : ∀ seed ∈ prior.support, ∀ final ∈ (phase seed).support,
      ∃ choice, decode seed final = embed (advance (source seed) choice))
    (determined : ∀ left ∈ prior.support, ∀ leftFinal ∈ (phase left).support,
      ∀ right ∈ prior.support, ∀ rightFinal ∈ (phase right).support,
      ∀ leftChoice rightChoice,
        decode left leftFinal = embed (advance (source left) leftChoice) →
        decode right rightFinal = embed (advance (source right) rightChoice) →
        out leftFinal = out rightFinal →
        nextView (advance (source left) leftChoice) =
          nextView (advance (source right) rightChoice))
    (reflects : ∀ left ∈ prior.support, ∀ leftChoice, ∀ right ∈ prior.support, ∀ rightChoice,
      nextView (advance (source left) leftChoice) =
          nextView (advance (source right) rightChoice) →
        view (source left) = view (source right) ∧ leftChoice = rightChoice)
    (fallback : View → PMF Choice) :
    ∃ kernel : View → PMF Choice,
      (∀ observed choice, choice ∈ (kernel observed).support →
        choice ∈ (fallback observed).support ∨
          ∃ seed ∈ prior.support, ∃ final ∈ (phase seed).support,
            decode seed final = embed (advance (source seed) choice)) ∧
      ∃ nextNoise : NextView → PMF NextResult,
        (prior.bind fun seed => (phase seed).map fun final => (decode seed final, out final)) =
          ((prior.map source).bind fun config =>
            (kernel (view config)).map (advance config)).bind fun next =>
              (nextNoise (nextView next)).map fun extra => (embed next, extra) := by
  classical
  -- The choice is a function of the new result on realized points.
  let Realized := fun extra : NextResult =>
    ∃ seed ∈ prior.support, ∃ final ∈ (phase seed).support, out final = extra
  let readChoice : NextResult → Choice := fun extra =>
    if present : Realized extra then
      (decoded present.choose present.choose_spec.1 present.choose_spec.2.choose
        present.choose_spec.2.choose_spec.1).choose
    else Classical.arbitrary Choice
  have readChoice_spec : ∀ seed ∈ prior.support, ∀ final ∈ (phase seed).support,
      ∀ choice, decode seed final = embed (advance (source seed) choice) →
        readChoice (out final) = choice := by
    intro seed supported final reached choice same
    have present : Realized (out final) := ⟨seed, supported, final, reached, rfl⟩
    simp only [readChoice, dite_eq_left present]
    have witness := (decoded present.choose present.choose_spec.1 present.choose_spec.2.choose
      present.choose_spec.2.choose_spec.1).choose_spec
    have views := determined _ present.choose_spec.1 _ present.choose_spec.2.choose_spec.1
      seed supported final reached _ choice witness same
      present.choose_spec.2.choose_spec.2
    exact (reflects _ present.choose_spec.1 _ _ supported _ views).2
  have read_eq (seed : Seed) (supported : seed ∈ prior.support) (final : Final)
      (reached : final ∈ (phase seed).support) :
      decode seed final = embed (advance (source seed) (readChoice (out final))) := by
    obtain ⟨choice, same⟩ := decoded seed supported final reached
    rw [readChoice_spec seed supported final reached choice same, same]
  obtain ⟨kernel, nextNoise, realized, law⟩ := exists_read_choice_factorization prior source read
    view noise factor phase out coupled readChoice advance nextView
    (fun left leftSupport _ _ right rightSupport _ _ same =>
      reflects left leftSupport _ right rightSupport _ same)
  refine ⟨fun observed => if ∃ seed ∈ prior.support, view (source seed) = observed then
    kernel observed else fallback observed, ?_, nextNoise, ?_⟩
  · intro observed choice member
    by_cases present : ∃ seed ∈ prior.support, view (source seed) = observed
    · right
      simp only [ite_eq_left present] at member
      obtain ⟨seed, supported, rfl⟩ := present
      obtain ⟨other, otherSupport, _, final, reached, rfl⟩ := realized seed supported choice member
      exact ⟨other, otherSupport, final, reached, read_eq other otherSupport final reached⟩
    · left
      simpa only [ite_eq_right present] using member
  · calc
      _ = (prior.bind fun seed => (phase seed).map fun final =>
            (advance (source seed) (readChoice (out final)), out final)).map
              (fun pair => (embed pair.1, pair.2)) := by
        rw [PMF.map_bind]
        apply bind_congr_on_support _
        intro seed supported
        rw [PMF.map_comp]
        apply map_congr_on_support _
        intro final reached
        rw [read_eq seed supported final reached]
        rfl
      _ = _ := by
        rw [law, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (fun next => PMF.bind next _) (bind_congr_on_support _ ?_)
        intro config supported
        obtain ⟨seed, seedSupport, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
        rw [ite_eq_left ⟨seed, seedSupport, rfl⟩]

theorem fiberPosterior_observation_channel
    {Source View Noise Flag : Type} (prior : PMF Source) (view : Source → View)
    (noise : View → PMF Noise) (flag : Noise → Flag) (selected : Flag)
    (present : selected ∈ ((prior.bind fun source =>
      (noise (view source)).map fun extra => (source, extra)).map
        (fun pair => flag pair.2)).support) :
    let joint := prior.bind fun source => (noise (view source)).map fun extra => (source, extra)
    let accepted := fiberPosterior joint (fun pair => flag pair.2) selected
    accepted = (accepted.map Prod.fst).bind fun source =>
      (fiberPosterior (noise (view source)) flag selected).map fun extra => (source, extra) := by
  intro joint accepted
  let choices := prior.bind fun source =>
    ((noise (view source)).map flag).map fun chosen => (source, chosen)
  let channel := fun pair : Source × Flag =>
    (fiberPosterior (noise (view pair.1)) flag pair.2).map fun extra => (pair.1, extra)
  have reconstructed : choices.bind channel = joint := by
    simp only [choices, channel, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    apply bind_congr_on_support _
    intro source _
    rw [← PMF.map_bind]
    apply congrArg (PMF.map (fun extra => (source, extra)))
    exact (PMF.bind_map _ _ _).symm.trans (fiberPosterior_reconstruct _ _)
  have observes : ∀ pair ∈ choices.support, ∀ outcome ∈ (channel pair).support,
      flag outcome.2 = pair.2 := by
    intro pair supported outcome reached
    obtain ⟨source, _sourceSupported, picked⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    obtain ⟨chosen, chosenSupport, same⟩ := (PMF.mem_support_map_iff _ _ _).mp picked
    cases same
    obtain ⟨extra, extraSupport, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    cases same
    exact (mem_support_fiberPosterior chosenSupport extraSupport).1
  have choicesPresent : selected ∈ (choices.map Prod.snd).support := by
    have finalPresent := present
    change selected ∈ (joint.map (fun pair => flag pair.2)).support at finalPresent
    rw [← reconstructed, PMF.mem_support_map_iff] at finalPresent
    obtain ⟨outcome, supported, same⟩ := finalPresent
    obtain ⟨pair, pairSupported, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨pair, pairSupported, (observes pair pairSupported outcome reached).symm.trans same⟩
  have posterior := fiberPosterior_bind_of_observation choices channel Prod.snd
    (fun pair => flag pair.2) observes selected choicesPresent
  rw [reconstructed] at posterior
  change accepted = _ at posterior
  have rebind : (fiberPosterior choices Prod.snd selected).bind channel =
      ((fiberPosterior choices Prod.snd selected).map Prod.fst).bind fun source =>
        (fiberPosterior (noise (view source)) flag selected).map fun extra => (source, extra) := by
    rw [PMF.bind_map]
    apply bind_congr_on_support _
    intro pair supported
    have picked := (mem_support_fiberPosterior choicesPresent supported).1
    simp only [channel, picked, Function.comp_def]
  have marginal : accepted.map Prod.fst =
      (fiberPosterior choices Prod.snd selected).map Prod.fst := by
    rw [posterior, PMF.map_bind]
    calc
      _ = (fiberPosterior choices Prod.snd selected).bind (fun pair => PMF.pure pair.1) := by
        apply bind_congr_on_support _
        intro pair _
        dsimp only [channel]
        rw [PMF.map_comp]
        exact PMF.map_const _ pair.1
      _ = _ := PMF.bind_pure_comp Prod.fst _
  rw [marginal]
  exact posterior.trans rebind

/-- Conditioning on a property of the hidden state does not change how the result depends on
the hidden state. -/
theorem fiberPosterior_channel {Sample Source Result Flag : Type*} (law : PMF Sample)
    (source : Sample → Source) (read : Sample → Result) (channel : Source → PMF Result)
    (flag : Source → Flag) (selected : Flag)
    (joint : law.map (fun point => (source point, read point)) =
      (law.map source).bind fun hidden => (channel hidden).map fun extra => (hidden, extra))
    (present : selected ∈ (law.map (flag ∘ source)).support) :
    let accepted := fiberPosterior law (flag ∘ source) selected
    accepted.map (fun point => (source point, read point)) =
      (accepted.map source).bind fun hidden =>
        (channel hidden).map fun extra => (hidden, extra) := by
  intro accepted
  have paired := map_fiberPosterior_readout law (fun point => (source point, read point))
    (flag ∘ Prod.fst) selected present
  have projected := map_fiberPosterior_readout law source flag selected present
  change accepted.map _ = _ at paired projected
  rw [paired, joint, projected]
  refine fiberPosterior_bind_of_observation (law.map source) _ flag (flag ∘ Prod.fst) ?_ selected
    (by rwa [PMF.map_comp])
  intro hidden _ outcome reached
  obtain ⟨extra, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  rfl

/-- A surviving optional result remains ancillary after conditioning on survival.
The hidden source coordinate is retained jointly, including correlated latent data. -/
theorem surviving_channel_posterior
    {Sample Source View Traffic : Type} (law : PMF Sample) (reference : PMF Source)
    (source : Sample → Source) (traffic : Sample → Traffic) (good : Sample → Bool)
    (view : Source → View) (noise : View → PMF (Option Traffic)) (fallback : Traffic)
    (joint : law.map (fun point =>
      (source point, if good point then some (traffic point) else none)) =
      reference.bind fun current => (noise (view current)).map fun extra => (current, extra))
    (present : true ∈ (law.map good).support) :
    let accepted := fiberPosterior law good true
    accepted.map (fun point => (source point, traffic point)) =
      (accepted.map source).bind fun current =>
        ((fiberPosterior (noise (view current)) Option.isSome true).map
          (fun extra => extra.getD fallback)).map fun observed => (current, observed) := by
  classical
  intro accepted
  let read := fun point => (source point, if good point then some (traffic point) else none)
  let flag := fun pair : Source × Option Traffic => pair.2.isSome
  have actualFlag : flag ∘ read = good := by
    funext point
    cases selected : good point <;>
      simp only [Function.comp_def, read, selected, Bool.false_eq_true,
      ↓reduceIte, flag, Option.isSome_none, Option.isSome_some]
  have mapped := map_fiberPosterior_readout law read flag true (by rw [actualFlag]; exact present)
  rw [actualFlag, joint] at mapped
  change accepted.map read = _ at mapped
  let next := reference.bind fun current =>
    (noise (view current)).map fun extra => (current, extra)
  have nextPresent : true ∈ (next.map flag).support := by
    rw [show next = law.map read from joint.symm, PMF.map_comp, actualFlag]
    exact present
  have factors := fiberPosterior_observation_channel reference view noise Option.isSome true
    nextPresent
  change fiberPosterior next flag true = _ at factors
  have marginal : (fiberPosterior next flag true).map Prod.fst = accepted.map source := by
    rw [← mapped, PMF.map_comp]
    rfl
  have erased := congrArg (PMF.map (fun pair : Source × Option Traffic =>
    (pair.1, pair.2.getD fallback))) (mapped.trans factors)
  rw [marginal] at erased
  have actual : (accepted.map read).map (fun pair : Source × Option Traffic =>
      (pair.1, pair.2.getD fallback)) =
        accepted.map (fun point => (source point, traffic point)) := by
    rw [PMF.map_comp]
    apply map_congr_on_support _
    intro point supported
    have chosen := (mem_support_fiberPosterior present supported).1
    simp only [Function.comp_def, read, chosen, ↓reduceIte, Option.getD_some]
  rw [actual] at erased
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using erased

end GameTheory.Math.Probability
