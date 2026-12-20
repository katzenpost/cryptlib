/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Ratchet
import VCVio.CryptoFoundations.PRF
import VCVio.CryptoFoundations.PRG
import VCVio.CryptoFoundations.KeyEncapMech

/-! # KDR's assumptions as VCVio games

The security theorems reduce to these VCVio notions, each a game with an explicit advantage:

* the KEM, as a VCVio `KEMScheme` whose key generation and encapsulation draw a uniform seed
  (`kemScheme`), is IND-CPA (`KEMScheme.IND_CPA_Advantage`). Healing is against a passive
  adversary, which needs no decapsulation oracle;
* `RATCHET_KEYS`'s hedge is a PRF keyed by the randomness drawn (`hedgePRF`);
* `KDF_RK` is a dual PRF: a PRF keyed by the KEM secret (`rootPRF`, for healing) and one keyed by
  the root key (`rootPRF'`, for forward secrecy);
* `KDF_CK` is a PRG (`chainPRG`);
* the AEAD, keyed by `KDF_MK` of a uniform message key, has one-time ciphertext integrity
  (`IntAdversary.advantage`).

Also the generic lemmas the reductions use: a one-query PRF distinguisher's two experiments
(`prfReal_oneQuery`, `prfIdeal_oneQuery`), an IND-CPA advantage as the distance of its two
fixed-bit experiments (`IND_CPA_Advantage_eq`), and game hops (`boolDist_eq_of_evalDistEq`). -/

open OracleComp OracleSpec ENNReal MeasureTheory
open Cryptlib.Primitives.KEM.KEM (KEM)

namespace Cryptlib.Protocols.KDR

/-- A KEM seed. -/
abbrev Seed := Vector UInt8 32

/-! ## Seeded KEM operations -/

/-- Key generation from a seed (`RATCHET_KEYS`'s `K.DeriveKey`), with the interface's default
values if it fails. -/
def keygenSeeded (K : KEM) (s : Seed) : K.PublicKey × K.PrivateKey :=
  match K.generate (K.stateFromSeed s) with
  | .ok v _ => (v.1, v.2.1)
  | .error _ _ => (K.pubI.default, K.privI.default)

/-- Encapsulation from a seed, with the interface's default values if it fails. -/
def encapSeeded (K : KEM) (pk : K.PublicKey) (s : Seed) : K.Ciphertext × K.Plaintext :=
  match K.encap pk (K.stateFromSeed s) with
  | .ok r _ => r
  | .error _ _ => (K.ctI.default, K.ptI.default)

/-- Decapsulation, `none` if it fails. -/
def decapOpt (K : KEM) (sk : K.PrivateKey) (c : K.Ciphertext) : Option K.Plaintext :=
  match K.decap sk c (K.stateFromSeed (Vector.replicate 32 0)) with
  | .ok k _ => some k
  | .error _ _ => none

/-- The KEM as a VCVio `KEMScheme`: key generation and encapsulation draw a uniform seed. -/
def kemScheme (K : KEM) : KEMScheme ProbComp K.Plaintext K.PublicKey K.PrivateKey K.Ciphertext where
  keygen := do let s ← $ᵗ Seed; return keygenSeeded K s
  encaps pk := do let s ← $ᵗ Seed; return encapSeeded K pk s
  decaps sk c := return decapOpt K sk c

variable {S : Suite}

/-- A successful `RATCHET_KEYS` is seeded key generation and encapsulation with the hedge's two
seeds. -/
theorem ratchetKeys_seeded {rk : S.RootKey} {peer : S.kem.PublicKey} {r : S.Rand}
    {own : OwnKey S.kem} {ct : S.kem.Ciphertext} {ss : S.kem.Plaintext}
    (h : ratchetKeys rk peer r = .ok (own, ct, ss)) :
    own.pk = (keygenSeeded S.kem (S.hedge r rk).1).1 ∧
      (ct, ss) = encapSeeded S.kem peer (S.hedge r rk).2 := by
  unfold ratchetKeys at h
  unfold keygenSeeded encapSeeded
  revert h
  cases S.kem.generate (S.kem.stateFromSeed (S.hedge r rk).1) with
  | error e s => intro h; cases h
  | ok v s =>
    obtain ⟨pk, sk, hv⟩ := v
    cases S.kem.encap peer (S.kem.stateFromSeed (S.hedge r rk).2) with
    | error e s' => intro h; cases h
    | ok v' s' =>
      obtain ⟨ct', ss'⟩ := v'
      intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩

/-- One KEM ratchet step from root key `rk` to the peer key `peer`, with key-generation and
encapsulation seeds `s`: the new public key, the ciphertext, and `KDF_RK`'s new root and chain
keys. -/
def turnOut (rk : S.RootKey) (peer : S.kem.PublicKey) (s : Seed × Seed) :
    S.kem.PublicKey × S.kem.Ciphertext × (S.RootKey × S.ChainKey) :=
  ((keygenSeeded S.kem s.1).1, (encapSeeded S.kem peer s.2).1,
    S.kdfRK rk (encapSeeded S.kem peer s.2).2)

/-- `turnOut` with the hedge's seeds is exactly a successful step of the protocol: `RATCHET_KEYS`,
then `KDF_RK`. -/
theorem turnOut_hedge {rk : S.RootKey} {peer : S.kem.PublicKey} {r : S.Rand}
    {own : OwnKey S.kem} {ct : S.kem.Ciphertext} {ss : S.kem.Plaintext}
    (h : ratchetKeys rk peer r = .ok (own, ct, ss)) :
    turnOut rk peer (S.hedge r rk) = (own.pk, ct, S.kdfRK rk ss) := by
  obtain ⟨h1, h2⟩ := ratchetKeys_seeded h
  simp only [turnOut, ← h1, ← h2]

/-! ## The primitives as VCVio schemes -/

/-- `RATCHET_KEYS`'s hedge as a PRF keyed by the drawn randomness, evaluated at the root key. -/
def hedgePRF (S : Suite) [SampleableType S.Rand] : PRFScheme S.Rand S.RootKey (Seed × Seed) :=
  ⟨$ᵗ S.Rand, S.hedge⟩

/-- `KDF_RK` as a PRF keyed by the KEM secret, evaluated at the root key. -/
def rootPRF (S : Suite) [SampleableType S.kem.Plaintext] :
    PRFScheme S.kem.Plaintext S.RootKey (S.RootKey × S.ChainKey) :=
  ⟨$ᵗ S.kem.Plaintext, fun ss rk => S.kdfRK rk ss⟩

/-- `KDF_RK` as a PRF keyed by the root key, evaluated at the KEM secret. -/
def rootPRF' (S : Suite) [SampleableType S.RootKey] :
    PRFScheme S.RootKey S.kem.Plaintext (S.RootKey × S.ChainKey) :=
  ⟨$ᵗ S.RootKey, S.kdfRK⟩

/-- `KDF_CK` as a PRG. -/
def chainPRG (S : Suite) : PRGScheme S.ChainKey (S.ChainKey × S.MsgKey) := ⟨S.kdfCK⟩

/-- Whether `(ad', ct')` opens under message key `mk` and is not the one message `(ad, ct)` sealed
under it. -/
def forged (S : Suite) (mk : S.MsgKey) (ad ct ad' ct' : ByteArray) : Bool :=
  (S.aead.decrypt (S.kdfMK mk).1 (S.kdfMK mk).2 ad' ct').isSome && !decide (ad' = ad ∧ ct' = ct)

/-- An adversary against the one-time ciphertext integrity of the AEAD keyed by `KDF_MK`. -/
structure IntAdversary (S : Suite) where
  State : Type
  /-- The associated data and plaintext of the one message sealed. -/
  choose : ProbComp (ByteArray × ByteArray × State)
  /-- From its ciphertext, a forgery: associated data and a ciphertext. -/
  forge : State → ByteArray → ProbComp (ByteArray × ByteArray)

/-- The integrity game: one message sealed under `KDF_MK` of a uniform message key; the adversary
wins with a different message that opens. -/
def IntAdversary.exp [SampleableType S.MsgKey] (B : IntAdversary S) : ProbComp Bool := do
  let mk ← $ᵗ S.MsgKey
  let x ← B.choose
  let ct := S.aead.encrypt (S.kdfMK mk).1 (S.kdfMK mk).2 x.1 x.2.1
  let y ← B.forge x.2.2 ct
  return forged S mk x.1 ct y.1 y.2

/-- The probability of a forgery. -/
noncomputable def IntAdversary.advantage [SampleableType S.MsgKey] (B : IntAdversary S) : ℝ≥0∞ :=
  𝒟[B.exp] {true}

/-! ## Game hops -/

/-- A game hop: games equal in distribution to an assumption's two experiments are as far apart
as those experiments. -/
theorem boolDist_eq_of_evalDistEq {mx my mx' my' : ProbComp Bool} (hx : mx =ᵈ mx')
    (hy : my =ᵈ my') : 𝒟[mx].boolDist 𝒟[my] = 𝒟[mx'].boolDist 𝒟[my'] := by
  rw [hx.evalDist_eq, hy.evalDist_eq]

section OneQuery

variable {K D R α : Type}

/-- A PRF distinguisher that runs `pre`, queries its function once, at `q x`, and runs `post`. -/
def oneQuery (pre : ProbComp α) (q : α → D) (post : α → R → ProbComp Bool) :
    OracleComp (PRFScheme.PRFOracleSpec D R) Bool := do
  let x ← liftComp pre (PRFScheme.PRFOracleSpec D R)
  let y ← PRFScheme.functionQuery (q x)
  liftComp (post x y) (PRFScheme.PRFOracleSpec D R)

/-- A one-query distinguisher's real experiment evaluates the PRF under a fresh key. -/
theorem prfReal_oneQuery (prf : PRFScheme K D R) (pre : ProbComp α) (q : α → D)
    (post : α → R → ProbComp Bool) :
    prf.prfRealExperiment (oneQuery pre q post) = (do
      let k ← prf.keygen
      let x ← pre
      post x (prf.eval k (q x))) := by
  simp only [PRFScheme.prfRealExperiment, oneQuery, simulateQ_bind,
    PRFScheme.simulateQ_prfRealQueryImpl_liftComp,
    PRFScheme.simulateQ_prfRealQueryImpl_functionQuery, pure_bind]

/-- A one-query distinguisher's ideal experiment answers with a uniform value. -/
theorem prfIdeal_oneQuery [DecidableEq D] [SampleableType R] (pre : ProbComp α) (q : α → D)
    (post : α → R → ProbComp Bool) :
    PRFScheme.prfIdealExperiment (oneQuery pre q post) = (do
      let x ← pre
      let y ← $ᵗ R
      post x y) := by
  simp only [PRFScheme.prfIdealExperiment, oneQuery, simulateQ_bind,
    PRFScheme.simulateQ_prfIdealQueryImpl_liftComp,
    PRFScheme.simulateQ_prfIdealQueryImpl_functionQuery]
  simp only [StateT.run'_eq, StateT.run_bind]
  simp only [StateT.run_monadLift, randomOracle.run_eq]
  simp [map_bind]

end OneQuery

/-! ## IND-CPA as a distance -/

theorem coin_half (b : Bool) : 𝒟[$ᵗ Bool] {b} = 1 / 2 := by
  rw [← prEvent_eq_evalDist_singleton, SampleableType.prEvent_uniformSample_eq_singleton]
  simp

theorem total_bool (mx : ProbComp Bool) : 𝒟[mx] {true} + 𝒟[mx] {false} = 1 :=
  Measure.apply_true_add_apply_false_eq_one _

section CPA

variable {K PK SK C : Type} [SampleableType K]

/-- The IND-CPA advantage, the bias of the guessing game, is the distance between the experiment
with the real key and the one with a uniform key. -/
theorem IND_CPA_Advantage_eq (kem : KEMScheme ProbComp K PK SK C) (adv : kem.IND_CPA_Adversary) :
    kem.IND_CPA_Advantage ProbCompRuntime.probComp adv =
      𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true].boolDist
        𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false] := by
  have hl : ∀ {β : Type} (x : ProbComp β),
      ProbCompRuntime.probComp.liftProbComp.toFun β x = x := fun _ => rfl
  have h : KEMScheme.IND_CPA_Game ProbCompRuntime.probComp adv =ᵈ (do
      let b ← $ᵗ Bool
      let z ← KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv b
      return (b == z)) := by
    simp only [KEMScheme.IND_CPA_Game, KEMScheme.IND_CPA_Experiment, hl, bind_assoc]
    refine (EvalDistEq.bind_right _ fun kp => ?_).trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  rw [KEMScheme.IND_CPA_Advantage, ProbCompRuntime.probComp_evalDist, h.evalDist_eq]
  simp only [evalDist_bind_of_discrete, evalDist_pure]
  have key := Measure.boolBias_bind_coin (𝒟[$ᵗ Bool])
    𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true]
    𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false]
    (coin_half true) (coin_half false) (total_bool _) (total_bool _)
  rw [← key]
  have hfun : (fun b : Bool =>
      𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv b].bind
        fun z => Measure.dirac (b == z)) = fun b =>
      (if b = true then 𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv true]
        else 𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp adv false]).bind
      fun z => Measure.dirac (b == z) := by
    funext b; cases b <;> rfl
  rw [hfun]

end CPA

end Cryptlib.Protocols.KDR
