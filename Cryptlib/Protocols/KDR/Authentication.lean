/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Healing

/-! # Authentication after healing

Right after a full state compromise the adversary can forge (it holds every key), and no
protocol can prevent that. Once the session has healed it cannot: in the healing setting of
`Healing.lean`, the adversary, now active, has the sender seal one message of its choice with the
first message key of the healed chain, and wins if it produces a different message (associated
data or ciphertext) that opens under that key.

`auth_le` bounds its winning probability by the advantage of a healing distinguisher built from
it, one advantage against `KDF_CK` as a PRG, and one against the one-time ciphertext integrity of
the message AEAD; `auth_le'` expands the first term with `pcs_advantage_le`. Authentication is
proved as a composition of the healing theorem with the AEAD's integrity: the message key is
pseudorandom, and a uniform key's AEAD resists forgery. -/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Cryptlib.Protocols.KDR

variable {S : Suite} [SampleableType S.Rand] [SampleableType S.kem.Plaintext]
  [SampleableType S.RootKey] [SampleableType S.ChainKey] [SampleableType S.MsgKey]
  [DecidableEq S.RootKey]

/-- An adversary against authentication after healing. -/
structure AuthAdversary (S : Suite) where
  State : Type
  /-- The compromised state, as for `PCSAdversary`. -/
  compromise : ProbComp (S.RootKey × S.kem.PublicKey × State)
  /-- Given the next two steps' public values, the associated data and plaintext of the first
  message of the healed chain. -/
  choose : State → Transcript S → ProbComp (ByteArray × ByteArray × State)
  /-- From that message's ciphertext, a forgery: associated data and a ciphertext. -/
  forge : State → ByteArray → ProbComp (ByteArray × ByteArray)

namespace AuthAdversary

variable (A : AuthAdversary S)

/-- Seal the adversary's message under message key `mk` and check its forgery. -/
def attack (st : A.State) (tr : Transcript S) (mk : S.MsgKey) : ProbComp Bool := do
  let x ← A.choose st tr
  let ct := S.aead.encrypt (S.kdfMK mk).1 (S.kdfMK mk).2 x.1 x.2.1
  let y ← A.forge x.2.2 ct
  return forged S mk x.1 ct y.1 y.2

/-- **The authentication game**: the key is the first message key of the chain the second step
after the compromise starts. -/
def exp : ProbComp Bool := do
  let r₁ ← $ᵗ S.Rand
  let r₂ ← $ᵗ S.Rand
  let c ← A.compromise
  let o₁ := turnOut c.1 c.2.1 (S.hedge r₁ c.1)
  let o₂ := turnOut o₁.2.2.1 o₁.1 (S.hedge r₂ o₁.2.2.1)
  A.attack c.2.2 (o₁.1, o₁.2.1, o₂.1, o₂.2.1) (S.kdfCK o₂.2.2.2).2

/-- The healing distinguisher: it plays the authentication game with the challenge chain key. -/
def toPCS : PCSAdversary S where
  State := A.State
  compromise := A.compromise
  guess st tr k := A.attack st tr (S.kdfCK k.2).2

/-- Everything the game draws before the message key. -/
def pre : ProbComp ((S.RootKey × S.kem.PublicKey × A.State) × Transcript S) := do
  let r₁ ← $ᵗ S.Rand
  let r₂ ← $ᵗ S.Rand
  let c ← A.compromise
  let o₁ := turnOut c.1 c.2.1 (S.hedge r₁ c.1)
  let o₂ := turnOut o₁.2.2.1 o₁.1 (S.hedge r₂ o₁.2.2.1)
  return (c, (o₁.1, o₁.2.1, o₂.1, o₂.2.1))

/-- The `KDF_CK` PRG distinguisher. -/
def prgAdv : PRGScheme.PRGAdversary (S.ChainKey × S.MsgKey) := fun y => do
  let x ← A.pre
  A.attack x.1.2.2 x.2 y.2

/-- The AEAD integrity adversary. -/
def intAdv : IntAdversary S where
  State := A.State
  choose := do
    let x ← A.pre
    A.choose x.1.2.2 x.2
  forge := A.forge

omit [SampleableType S.kem.Plaintext] [SampleableType S.MsgKey] [DecidableEq S.RootKey] in
theorem exp_eq : A.exp = A.toPCS.exp true := by
  simp only [exp, PCSAdversary.exp, PCSAdversary.finish, toPCS, ↓reduceIte, pure_bind]

omit [SampleableType S.kem.Plaintext] [SampleableType S.MsgKey] [DecidableEq S.RootKey] in
theorem prg_real : A.toPCS.exp false =ᵈ (chainPRG S).prgRealExperiment A.prgAdv := by
  have h : A.toPCS.exp false = (do
      let x ← A.pre
      let rk ← $ᵗ S.RootKey
      let ck ← $ᵗ S.ChainKey
      A.attack x.1.2.2 x.2 (S.kdfCK ck).2) := by
    simp only [PCSAdversary.exp, PCSAdversary.finish, toPCS, pre, Bool.false_eq_true, ↓reduceIte,
      SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  rw [h]
  simp only [PRGScheme.prgRealExperiment, chainPRG, prgAdv]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun x => OracleComp.EvalDistEq.bind_const _ _) ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

omit [SampleableType S.kem.Plaintext] [SampleableType S.RootKey] [DecidableEq S.RootKey] in
theorem prg_ideal : PRGScheme.prgIdealExperiment A.prgAdv =ᵈ A.intAdv.exp := by
  simp only [PRGScheme.prgIdealExperiment, prgAdv, IntAdversary.exp, intAdv, attack,
    SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.bind_right _ fun mk => ?_
  exact .rfl

omit [SampleableType S.kem.Plaintext] [DecidableEq S.RootKey] in
/-- **Authentication after healing.** The adversary forges a message under the healed chain's
first message key only with the advantage of a healing distinguisher (`toPCS`), of a `KDF_CK`
PRG distinguisher, and of an AEAD integrity adversary. -/
theorem auth_le :
    𝒟[A.exp] {true} ≤
      A.toPCS.advantage + (chainPRG S).prgAdvantage A.prgAdv + A.intAdv.advantage := by
  calc 𝒟[A.exp] {true} = 𝒟[A.toPCS.exp true] {true} := by rw [exp_eq]
    _ ≤ 𝒟[A.toPCS.exp false] {true} + A.toPCS.advantage :=
        Measure.apply_true_le_add_boolDist _ _
    _ = 𝒟[(chainPRG S).prgRealExperiment A.prgAdv] {true} + A.toPCS.advantage := by
        rw [A.prg_real.evalDist_eq]
    _ ≤ (𝒟[PRGScheme.prgIdealExperiment A.prgAdv] {true} + (chainPRG S).prgAdvantage A.prgAdv) +
          A.toPCS.advantage := by
        gcongr
        exact Measure.apply_true_le_add_boolDist _ _
    _ = A.toPCS.advantage + (chainPRG S).prgAdvantage A.prgAdv + A.intAdv.advantage := by
        rw [IntAdversary.advantage, ← A.prg_ideal.evalDist_eq]
        ring

/-- `auth_le` with the healing advantage expanded by `pcs_advantage_le`. -/
theorem auth_le' :
    𝒟[A.exp] {true} ≤
      ((hedgePRF S).prfAdvantage (A.toPCS.hedgeAdv₁ true) +
        (hedgePRF S).prfAdvantage (A.toPCS.hedgeAdv₂ true) +
        (kemScheme S.kem).IND_CPA_Advantage ProbCompRuntime.probComp A.toPCS.kemAdv +
        (rootPRF S).prfAdvantage A.toPCS.rootAdv +
        (hedgePRF S).prfAdvantage (A.toPCS.hedgeAdv₂ false) +
        (hedgePRF S).prfAdvantage (A.toPCS.hedgeAdv₁ false)) +
      (chainPRG S).prgAdvantage A.prgAdv + A.intAdv.advantage :=
  A.auth_le.trans (by gcongr; exact A.toPCS.pcs_advantage_le)

end AuthAdversary

end Cryptlib.Protocols.KDR
