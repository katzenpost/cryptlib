/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Games

/-! # Healing after a state compromise

Post-compromise security for a passive adversary. The adversary compromises both parties'
entire state, which it may choose outright: the root key `rk` and the public key `pkT` the next
ratchet step encapsulates to, whose private key it holds. It then only watches the next two KEM
ratchet steps. The first encapsulates to `pkT`, so the adversary learns its secret and the root key
after it. The second encapsulates to the key pair the first step generated, from the first
step's fresh randomness, and that heals the session: `pcs_advantage_le` bounds the adversary's
advantage in telling the second step's root and chain keys from uniform, given both steps'
public keys and ciphertexts, by

* twice two advantages against the hedge as a PRF (one hop per step, in each of the two worlds),
* the KEM's IND-CPA advantage, and
* one advantage against `KDF_RK` as a PRF keyed by the KEM secret,

each of an explicit reduction. Every later root, chain and message key is computed from that
root and chain key with the parties' fresh randomness and public values, so it heals with them.

`turnOut_hedge` (in `Games.lean`) shows that a game step with the hedge's seeds is the protocol's
ratchet step. -/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Cryptlib.Protocols.KDR

variable {S : Suite} [SampleableType S.Rand] [SampleableType S.kem.Plaintext]
  [SampleableType S.RootKey] [SampleableType S.ChainKey] [DecidableEq S.RootKey]

/-- The public values of two ratchet steps: each step's new public key and its ciphertext. -/
abbrev Transcript (S : Suite) :=
  S.kem.PublicKey × S.kem.Ciphertext × S.kem.PublicKey × S.kem.Ciphertext

/-- A passive adversary against healing. -/
structure PCSAdversary (S : Suite) where
  State : Type
  /-- The compromised state: the root key, and the public key the next ratchet step encapsulates
  to (the adversary may hold its private key). -/
  compromise : ProbComp (S.RootKey × S.kem.PublicKey × State)
  /-- Given the next two steps' public values and a challenge root and chain key, guess whether
  the challenge is the second step's. -/
  guess : State → Transcript S → S.RootKey × S.ChainKey → ProbComp Bool

namespace PCSAdversary

variable (A : PCSAdversary S)

/-- The game from the second step on, given the compromise `c`, the first step's output `o₁`, and
the second step's seeds `u₂`. -/
def finish (real : Bool) (c : S.RootKey × S.kem.PublicKey × A.State)
    (o₁ : S.kem.PublicKey × S.kem.Ciphertext × (S.RootKey × S.ChainKey)) (u₂ : Seed × Seed) :
    ProbComp Bool := do
  let o₂ := turnOut o₁.2.2.1 o₁.1 u₂
  let k ← if real then pure o₂.2.2 else $ᵗ (S.RootKey × S.ChainKey)
  A.guess c.2.2 (o₁.1, o₁.2.1, o₂.1, o₂.2.1) k

/-- **The healing game.** Each step draws fresh randomness and hedges it with the root key; the
challenge is the second step's root and chain key (`real`) or uniform keys. -/
def exp (real : Bool) : ProbComp Bool := do
  let r₁ ← $ᵗ S.Rand
  let r₂ ← $ᵗ S.Rand
  let c ← A.compromise
  let o₁ := turnOut c.1 c.2.1 (S.hedge r₁ c.1)
  A.finish real c o₁ (S.hedge r₂ o₁.2.2.1)

/-- The adversary's advantage. -/
noncomputable def advantage : ℝ≥0∞ := 𝒟[A.exp true].boolDist 𝒟[A.exp false]

/-- The first step's seeds are uniform. -/
def game₁ (real : Bool) : ProbComp Bool := do
  let r₂ ← $ᵗ S.Rand
  let c ← A.compromise
  let u₁ ← $ᵗ (Seed × Seed)
  let o₁ := turnOut c.1 c.2.1 u₁
  A.finish real c o₁ (S.hedge r₂ o₁.2.2.1)

/-- Both steps' seeds are uniform. -/
def game₂ (real : Bool) : ProbComp Bool := do
  let c ← A.compromise
  let u₁ ← $ᵗ (Seed × Seed)
  let u₂ ← $ᵗ (Seed × Seed)
  A.finish real c (turnOut c.1 c.2.1 u₁) u₂

/-! ### The reductions -/

/-- The hedge PRF distinguisher for the first step. -/
def hedgeAdv₁ (real : Bool) : OracleComp (PRFScheme.PRFOracleSpec S.RootKey (Seed × Seed)) Bool :=
  oneQuery (do let r₂ ← $ᵗ S.Rand; let c ← A.compromise; return (r₂, c)) (fun x => x.2.1)
    (fun x u₁ => A.finish real x.2 (turnOut x.2.1 x.2.2.1 u₁)
      (S.hedge x.1 (turnOut x.2.1 x.2.2.1 u₁).2.2.1))

/-- The hedge PRF distinguisher for the second step. -/
def hedgeAdv₂ (real : Bool) : OracleComp (PRFScheme.PRFOracleSpec S.RootKey (Seed × Seed)) Bool :=
  oneQuery (do let c ← A.compromise; let u₁ ← $ᵗ (Seed × Seed); return (c, u₁))
    (fun x => (turnOut x.1.1 x.1.2.1 x.2).2.2.1)
    (fun x u₂ => A.finish real x.1 (turnOut x.1.1 x.1.2.1 x.2) u₂)

/-- The IND-CPA adversary: the challenge public key is the first step's new key, the challenge
ciphertext the second step's, and the challenge key its secret. -/
def kemAdv : (kemScheme S.kem).IND_CPA_Adversary where
  State := (S.RootKey × S.kem.PublicKey × A.State) × Seed × Seed × S.kem.PublicKey
  preChallenge pk := do
    let c ← A.compromise
    let v ← $ᵗ Seed
    let w ← $ᵗ Seed
    return (c, v, w, pk)
  postChallenge st ct k :=
    A.guess st.1.2.2
      (st.2.2.2, (encapSeeded S.kem st.1.2.1 st.2.1).1, (keygenSeeded S.kem st.2.2.1).1, ct)
      (S.kdfRK (S.kdfRK st.1.1 (encapSeeded S.kem st.1.2.1 st.2.1).2).1 k)

/-- The everything-but-the-key part of the IND-CPA adversary's view, drawn in its order. -/
def kdfPre : ProbComp (Seed × (S.RootKey × S.kem.PublicKey × A.State) × Seed × Seed × Seed) := do
  let s₁ ← $ᵗ Seed
  let c ← A.compromise
  let v ← $ᵗ Seed
  let w ← $ᵗ Seed
  let s₂ ← $ᵗ Seed
  return (s₁, c, v, w, s₂)

/-- The `KDF_RK` PRF distinguisher: queries the root key after the first step. -/
def rootAdv : OracleComp (PRFScheme.PRFOracleSpec S.RootKey (S.RootKey × S.ChainKey)) Bool :=
  oneQuery A.kdfPre
    (fun x => (S.kdfRK x.2.1.1 (encapSeeded S.kem x.2.1.2.1 x.2.2.1).2).1)
    (fun x k => A.guess x.2.1.2.2
      ((keygenSeeded S.kem x.1).1, (encapSeeded S.kem x.2.1.2.1 x.2.2.1).1,
        (keygenSeeded S.kem x.2.2.2.1).1,
        (encapSeeded S.kem (keygenSeeded S.kem x.1).1 x.2.2.2.2).1) k)

/-- The last game: everything uniform but the transcript. -/
def game₄ : ProbComp Bool := do
  let x ← A.kdfPre
  let k ← $ᵗ (S.RootKey × S.ChainKey)
  A.guess x.2.1.2.2
    ((keygenSeeded S.kem x.1).1, (encapSeeded S.kem x.2.1.2.1 x.2.2.1).1,
      (keygenSeeded S.kem x.2.2.2.1).1, (encapSeeded S.kem (keygenSeeded S.kem x.1).1 x.2.2.2.2).1) k

/-! ### The hops -/

omit [SampleableType S.kem.Plaintext] [DecidableEq S.RootKey] in
theorem hedge₁_real (real : Bool) :
    (hedgePRF S).prfRealExperiment (A.hedgeAdv₁ real) = A.exp real := by
  rw [hedgeAdv₁, prfReal_oneQuery]
  simp only [exp, hedgePRF, bind_assoc, pure_bind]

omit [SampleableType S.kem.Plaintext] in
theorem hedge₁_ideal (real : Bool) :
    PRFScheme.prfIdealExperiment (A.hedgeAdv₁ real) = A.game₁ real := by
  rw [hedgeAdv₁, prfIdeal_oneQuery]
  simp only [game₁, bind_assoc, pure_bind]

omit [SampleableType S.kem.Plaintext] [DecidableEq S.RootKey] in
theorem hedge₂_real (real : Bool) :
    (hedgePRF S).prfRealExperiment (A.hedgeAdv₂ real) = A.game₁ real := by
  rw [hedgeAdv₂, prfReal_oneQuery]
  simp only [game₁, hedgePRF, bind_assoc, pure_bind]

omit [SampleableType S.Rand] [SampleableType S.kem.Plaintext] in
theorem hedge₂_ideal (real : Bool) :
    PRFScheme.prfIdealExperiment (A.hedgeAdv₂ real) = A.game₂ real := by
  rw [hedgeAdv₂, prfIdeal_oneQuery]
  simp only [game₂, bind_assoc, pure_bind]

omit [SampleableType S.Rand] [DecidableEq S.RootKey] in
theorem kem_real :
    A.game₂ true =ᵈ KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv true := by
  have hl : ∀ {β : Type} (x : ProbComp β),
      ProbCompRuntime.probComp.liftProbComp.toFun β x = x := fun _ => rfl
  simp only [game₂, finish, KEMScheme.IND_CPA_Experiment, kemScheme, kemAdv, hl,
    SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, ↓reduceIte]
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun s₁ => EvalDistEq.bind_right _ fun c =>
    EvalDistEq.bind_right _ fun v => EvalDistEq.bind_right _ fun w =>
    EvalDistEq.bind_right _ fun s₂ => ?_
  exact (OracleComp.EvalDistEq.bind_const _ _).symm

omit [SampleableType S.Rand] [SampleableType S.RootKey] [SampleableType S.ChainKey]
  [DecidableEq S.RootKey] in
theorem kdf_real :
    KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false =ᵈ
      (rootPRF S).prfRealExperiment A.rootAdv := by
  have hl : ∀ {β : Type} (x : ProbComp β),
      ProbCompRuntime.probComp.liftProbComp.toFun β x = x := fun _ => rfl
  rw [rootAdv, prfReal_oneQuery]
  have : KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false = (do
      let x ← A.kdfPre
      let k ← $ᵗ S.kem.Plaintext
      A.guess x.2.1.2.2
        ((keygenSeeded S.kem x.1).1, (encapSeeded S.kem x.2.1.2.1 x.2.2.1).1,
          (keygenSeeded S.kem x.2.2.2.1).1,
          (encapSeeded S.kem (keygenSeeded S.kem x.1).1 x.2.2.2.2).1)
        (S.kdfRK (S.kdfRK x.2.1.1 (encapSeeded S.kem x.2.1.2.1 x.2.2.1).2).1 k)) := by
    simp only [KEMScheme.IND_CPA_Experiment, kemScheme, kemAdv, kdfPre, hl, bind_assoc,
      pure_bind, Bool.false_eq_true, ↓reduceIte]
  rw [this]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

omit [SampleableType S.Rand] [SampleableType S.kem.Plaintext] in
theorem kdf_ideal : PRFScheme.prfIdealExperiment A.rootAdv = A.game₄ := by
  rw [rootAdv, prfIdeal_oneQuery]
  rfl

omit [SampleableType S.Rand] [SampleableType S.kem.Plaintext] [DecidableEq S.RootKey] in
theorem game₄_eq : A.game₄ =ᵈ A.game₂ false := by
  simp only [game₄, game₂, finish, kdfPre, SampleableType.uniformSample_prod_eq_bind, bind_assoc,
    pure_bind, Bool.false_eq_true, ↓reduceIte]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- **Healing.** A passive adversary that compromises both parties' entire state cannot tell the
root and chain keys of the second ratchet step after the compromise from uniform keys, except
with the advantages of explicit reductions to the hedge as a PRF, the KEM's IND-CPA security, and
`KDF_RK` as a PRF keyed by the KEM secret. -/
theorem pcs_advantage_le :
    A.advantage ≤
      (hedgePRF S).prfAdvantage (A.hedgeAdv₁ true) + (hedgePRF S).prfAdvantage (A.hedgeAdv₂ true) +
      (kemScheme S.kem).IND_CPA_Advantage ProbCompRuntime.probComp A.kemAdv +
      (rootPRF S).prfAdvantage A.rootAdv +
      (hedgePRF S).prfAdvantage (A.hedgeAdv₂ false) +
      (hedgePRF S).prfAdvantage (A.hedgeAdv₁ false) := by
  have e1 : ∀ real, 𝒟[A.exp real].boolDist 𝒟[A.game₁ real] =
      (hedgePRF S).prfAdvantage (A.hedgeAdv₁ real) := fun real => by
    rw [PRFScheme.prfAdvantage, hedge₁_real, hedge₁_ideal]
  have e2 : ∀ real, 𝒟[A.game₁ real].boolDist 𝒟[A.game₂ real] =
      (hedgePRF S).prfAdvantage (A.hedgeAdv₂ real) := fun real => by
    rw [PRFScheme.prfAdvantage, hedge₂_real, hedge₂_ideal]
  have e3 : 𝒟[A.game₂ true].boolDist
      𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false] =
      (kemScheme S.kem).IND_CPA_Advantage ProbCompRuntime.probComp A.kemAdv := by
    rw [IND_CPA_Advantage_eq, A.kem_real.evalDist_eq]
  have e4 : 𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false].boolDist
      𝒟[A.game₄] = (rootPRF S).prfAdvantage A.rootAdv := by
    rw [PRFScheme.prfAdvantage, A.kdf_real.evalDist_eq, kdf_ideal]
  have e5 : 𝒟[A.game₄] = 𝒟[A.game₂ false] := A.game₄_eq.evalDist_eq
  unfold advantage
  calc 𝒟[A.exp true].boolDist 𝒟[A.exp false]
      ≤ 𝒟[A.exp true].boolDist 𝒟[A.game₁ true] + 𝒟[A.game₁ true].boolDist 𝒟[A.exp false] :=
        Measure.boolDist_triangle _ _ _
    _ ≤ 𝒟[A.exp true].boolDist 𝒟[A.game₁ true] + (𝒟[A.game₁ true].boolDist 𝒟[A.game₂ true] +
          𝒟[A.game₂ true].boolDist 𝒟[A.exp false]) := by
        gcongr; exact Measure.boolDist_triangle _ _ _
    _ ≤ 𝒟[A.exp true].boolDist 𝒟[A.game₁ true] + (𝒟[A.game₁ true].boolDist 𝒟[A.game₂ true] +
          (𝒟[A.game₂ true].boolDist
            𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false] +
          𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false].boolDist
            𝒟[A.exp false])) := by
        gcongr; exact Measure.boolDist_triangle _ _ _
    _ ≤ 𝒟[A.exp true].boolDist 𝒟[A.game₁ true] + (𝒟[A.game₁ true].boolDist 𝒟[A.game₂ true] +
          (𝒟[A.game₂ true].boolDist
            𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false] +
          (𝒟[KEMScheme.IND_CPA_Experiment ProbCompRuntime.probComp A.kemAdv false].boolDist
            𝒟[A.game₄] +
          (𝒟[A.game₂ false].boolDist 𝒟[A.game₁ false] +
            𝒟[A.game₁ false].boolDist 𝒟[A.exp false])))) := by
        gcongr
        refine (Measure.boolDist_triangle _ 𝒟[A.game₄] _).trans ?_
        gcongr
        rw [e5]
        exact Measure.boolDist_triangle _ _ _
    _ = _ := by
        rw [e1, e2, e3, e4, Measure.boolDist_comm 𝒟[A.game₂ false], e2,
          Measure.boolDist_comm 𝒟[A.game₁ false], e1]
        ring

end PCSAdversary

end Cryptlib.Protocols.KDR
