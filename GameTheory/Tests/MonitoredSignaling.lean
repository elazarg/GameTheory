module

/- Copyright (c) 2026 VegasCore contributors. Released under MIT, see NOTICE. -/

public import GameTheory.Math.Probability.Support
public import GameTheory.Math.Probability.ExpectationMixture
public import GameTheory.Math.Probability.ExpectationComposition

@[expose] public section

/-! # Undetectable signaling through an allowed public field

Alice and Bob initially share a fair private bit, independently of the secret.
The allowed message has a free Boolean field. Honest use samples that field
independently; signaling writes the secret XOR the shared bit. Every message
is public and uses the same allowed alphabet.

For each secret, both uses induce exactly the same public-message law. Any
randomized monitor seeing the message and even the eventual secret therefore
has the same output law. Bob, who additionally knows the shared bit, recovers
the secret perfectly from the signaling message.

After Bob's guess becomes public the transcript laws differ. Nevertheless,
every signaling transcript also occurs under honest independent guessing. A
randomized monitor with zero false positives on honest complete transcripts
therefore cannot sanction the signaling transcripts either.

The matched observation excludes the shared bit. This is an observation-bound
counterexample for shared initial information and allowed message variation,
not an impossibility of every disclosure policy or conformance mechanism. It
uses no cryptographic computation, private channel, or commitment ownership
restriction. A common public authentication wrapper preserves the law equality.
-/

noncomputable section

namespace GameTheory.Tests.MonitoredSignaling

open GameTheory.Math.Probability

def fairBit : PMF Bool :=
  mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure false) (PMF.pure true)

/-- The pair records the private shared bit and the public message field. -/
def honest : PMF (Bool × Bool) := bindPairLaw fairBit (fun _ => fairBit)

def signaling (secret : Bool) : PMF (Bool × Bool) :=
  fairBit.map fun pad => (pad, xor secret pad)

def decode (packet : Bool × Bool) : Bool := xor packet.2 packet.1

theorem honest_public_distribution : honest.map Prod.snd = fairBit := by
  rw [honest, bindPairLaw_map_snd, PMF.bind_const]

theorem signaling_public_distribution (secret : Bool) :
    (signaling secret).map Prod.snd = fairBit := by
  apply pmf_ext_toReal
  intro message
  cases secret <;> cases message <;>
    norm_num [signaling, fairBit, ← PMF.bind_pure_comp, Function.comp_def, mix_bind,
      mix_apply_toReal, toReal_pure_apply]

def honestTranscript (prior : PMF Bool) : PMF (Bool × Bool) :=
  prior.bind fun secret => honest.map fun packet => (secret, packet.2)

def signalingTranscript (prior : PMF Bool) : PMF (Bool × Bool) :=
  prior.bind fun secret => (signaling secret).map fun packet => (secret, packet.2)

/-- The public law agrees jointly with any prior on the eventual disclosed
secret, not merely after forgetting that secret. The shared bit stays private. -/
theorem public_transcript_distribution (prior : PMF Bool) :
    signalingTranscript prior = honestTranscript prior := by
  apply bind_congr_on_support _
  intro secret _
  change (signaling secret).map ((fun message => (secret, message)) ∘ Prod.snd) =
    honest.map ((fun message => (secret, message)) ∘ Prod.snd)
  rw [← PMF.map_comp, ← PMF.map_comp, signaling_public_distribution, honest_public_distribution]

/-- Any randomized monitor of the entire matched observation has the same
output distribution, including monitors that wait until the secret is public. -/
theorem monitor_distribution {Report : Type*} (prior : PMF Bool)
    (monitor : Bool × Bool → PMF Report) :
    (signalingTranscript prior).bind monitor = (honestTranscript prior).bind monitor := by
  rw [public_transcript_distribution]

theorem monitor_expectation {Report : Type*} (prior : PMF Bool)
    (monitor : Bool × Bool → PMF Report) (sanction : Report → ℝ) :
    expect ((signalingTranscript prior).bind monitor) sanction =
      expect ((honestTranscript prior).bind monitor) sanction := by
  rw [monitor_distribution]

/-- A zero-false-positive monitor cannot impose positive expected sanctions
on this signaling use through the specified public observation. -/
theorem sanction_expectation_zero {Report : Type*} (prior : PMF Bool)
    (monitor : Bool × Bool → PMF Report) (sanction : Report → ℝ)
    (honest_zero : expect ((honestTranscript prior).bind monitor) sanction = 0) :
    expect ((signalingTranscript prior).bind monitor) sanction = 0 := by
  rw [monitor_expectation, honest_zero]

theorem decode_signaling (secret pad : Bool) : decode (pad, xor secret pad) = secret := by
  cases secret <;> cases pad <;> rfl

/-- Knowledge of the shared bit changes the receiver's information even though
the monitor's complete observation law is unchanged. -/
theorem signaling_decoded_distribution (secret : Bool) :
    (signaling secret).map decode = PMF.pure secret := by
  rw [signaling, PMF.map_comp]
  change fairBit.map (fun pad => decode (pad, xor secret pad)) = PMF.pure secret
  simp_rw [decode_signaling]
  exact PMF.map_const _ _

theorem honest_decoded_distribution : honest.map decode = fairBit := by
  apply pmf_ext_toReal
  intro guess
  cases guess <;>
    norm_num [honest, decode, fairBit, bindPairLaw, ← PMF.bind_pure_comp, Function.comp_def,
      mix_bind, mix_apply_toReal, toReal_pure_apply]
  all_goals
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num

theorem signaling_correct (secret : Bool) :
    expect (signaling secret) (fun packet => if decode packet = secret then (1 : ℝ) else 0) =
      1 := by
  have decoded := congrArg (fun law : PMF Bool =>
    expect law (fun guess => if guess = secret then (1 : ℝ) else 0))
    (signaling_decoded_distribution secret)
  simpa only [expect_map, Function.comp_def, expect_pure, ite_true] using decoded

theorem honest_correct (secret : Bool) :
    expect honest (fun packet => if decode packet = secret then (1 : ℝ) else 0) = 1 / 2 := by
  have decoded := congrArg (fun law : PMF Bool =>
    expect law (fun guess => if guess = secret then (1 : ℝ) else 0)) honest_decoded_distribution
  simp only [expect_map, Function.comp_def] at decoded
  rw [decoded]
  cases secret <;> norm_num [fairBit, expect_mix_of_finite, expect_pure]

/-- Public secret, allowed message field, and Bob's independent honest guess. -/
def honestInteraction (secret : Bool) : PMF (Bool × Bool × Bool) :=
  (bindPairLaw fairBit (fun _ => fairBit)).map fun pair => (secret, pair.1, pair.2)

/-- Bob publicly uses the answer decoded from the message and his private pad. -/
def signalingInteraction (secret : Bool) : PMF (Bool × Bool × Bool) :=
  (signaling secret).map fun packet => (secret, packet.2, decode packet)

theorem honest_interaction_support (secret message guess : Bool) :
    (secret, message, guess) ∈ (honestInteraction secret).support := by
  rw [honestInteraction, PMF.support_map]
  refine ⟨(message, guess), ?_, rfl⟩
  rw [← pmf_toReal_pos_iff, bindPairLaw_apply, ENNReal.toReal_mul]
  cases message <;> cases guess <;>
    norm_num [fairBit, mix_apply_toReal, toReal_pure_apply]

theorem signaling_interaction_support_subset (secret : Bool) :
    (signalingInteraction secret).support ⊆ (honestInteraction secret).support := by
  intro transcript supported
  rw [signalingInteraction, PMF.support_map] at supported
  obtain ⟨packet, _, rfl⟩ := supported
  exact honest_interaction_support secret packet.2 (decode packet)

/-- The receiver's public action can statistically distinguish the two laws:
honest guessing succeeds half the time, whereas signaling always succeeds. -/
theorem interaction_distributions_differ (secret : Bool) :
    signalingInteraction secret ≠ honestInteraction secret := by
  intro same
  let score : Bool × Bool × Bool → ℝ := fun transcript =>
    if transcript.1 = transcript.2.2 then 1 else 0
  have signaling_score : expect (signalingInteraction secret) score = 1 := by
    simpa only [signalingInteraction, expect_map, Function.comp_def, score, eq_comm] using
      signaling_correct secret
  have honest_score : expect (honestInteraction secret) score = 1 / 2 := by
    rw [honestInteraction, expect_map,
      expect_bindPairLaw_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    cases secret <;>
      norm_num [Function.comp_def, fairBit, expect_mix_of_finite, expect_pure, score]
  rw [same, honest_score] at signaling_score
  norm_num at signaling_score

/-- Every monitor report possible after signaling is also possible after honest
complete public interaction. This is support inclusion, not equality of laws. -/
theorem interaction_monitor_support_subset {Report : Type*} (secret : Bool)
    (monitor : Bool × Bool × Bool → PMF Report) :
    ((signalingInteraction secret).bind monitor).support ⊆
      ((honestInteraction secret).bind monitor).support := by
  intro report supported
  simp only [PMF.support_bind, Set.mem_iUnion] at supported ⊢
  obtain ⟨transcript, transcript_supported, reported⟩ := supported
  exact ⟨transcript, signaling_interaction_support_subset secret transcript_supported, reported⟩

/-- Honest guesses split equally between the correct and opposite answers;
the correct-answer branch has exactly the signaling public transcript law. -/
theorem honest_interaction_mixture (secret : Bool) :
    honestInteraction secret =
      mix (1 / 2) (by norm_num) (by norm_num) (signalingInteraction secret)
        (fairBit.map fun message => (secret, message, !secret)) := by
  apply pmf_ext_toReal
  rintro ⟨actualSecret, message, guess⟩
  cases secret <;> cases actualSecret <;> cases message <;> cases guess <;>
    norm_num [honestInteraction, signalingInteraction, signaling, decode, fairBit,
      bindPairLaw, ← PMF.bind_pure_comp, Function.comp_def, mix_bind, mix_apply_toReal,
      toReal_pure_apply]

/-- With the receiver's action visible, detecting signaling requires accepting
false positives: any nonnegative expected sanction is at most twice its honest
expectation, when that expectation is finite. The monitor may randomize and see
the eventual secret as well. -/
theorem interaction_sanction_le_twice_honest {Report : Type*} (secret : Bool)
    (monitor : Bool × Bool × Bool → PMF Report) (sanction : Report → ℝ)
    (nonnegative : ∀ report, 0 ≤ sanction report)
    (integrable : PayoffIntegrable ((honestInteraction secret).bind monitor) sanction) :
    expect ((signalingInteraction secret).bind monitor) sanction ≤
      2 * expect ((honestInteraction secret).bind monitor) sanction := by
  let signaled := (signalingInteraction secret).bind monitor
  let opposite := (fairBit.map fun message => (secret, message, !secret)).bind monitor
  rw [honest_interaction_mixture, mix_bind] at integrable ⊢
  have signaledIntegrable : PayoffIntegrable signaled sanction :=
    payoffIntegrable_of_scaled_weight_le _ _ _ (1 / 2) (by norm_num) (fun report => by
      rw [mix_apply_toReal]
      exact le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (ENNReal.toReal_nonneg (a := opposite report))))
      integrable
  have oppositeIntegrable : PayoffIntegrable opposite sanction :=
    payoffIntegrable_of_scaled_weight_le _ _ _ (1 / 2) (by norm_num) (fun report => by
      rw [mix_apply_toReal]
      have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (ENNReal.toReal_nonneg (a := signaled report))
      linarith)
      integrable
  have opposite_nonnegative : 0 ≤ expect opposite sanction :=
    (expect_constant opposite 0).symm.trans_le
      (expect_mono (fun report _ => nonnegative report) (payoffIntegrable_constant _ _)
        oppositeIntegrable)
  rw [expect_mix _ _ _ _ _ _ signaledIntegrable oppositeIntegrable]
  linarith

end GameTheory.Tests.MonitoredSignaling
