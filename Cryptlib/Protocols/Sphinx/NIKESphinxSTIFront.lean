/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTIBack

namespace Cryptlib.Protocols.Sphinx.NIKESphinx

open OracleComp OracleSpec ENNReal
open Cryptlib.Protocols.Sphinx.Geometry (Geometry)
open Cryptlib.Protocols.Sphinx.Types
open Cryptlib.Protocols.Sphinx.Commands
open Cryptlib.Protocols.Sphinx.Constants
open Cryptlib.Protocols.Sphinx.Common (commandsToBytes zeroPadTo toVec32 xorBytes)
open Cryptlib.Protocols.Sphinx.KEMSphinx (procSpec ProcResult relayImpl keysKs keysTag keysEnc)
open Cryptlib.Protocols.Sphinx.Common (v0AD)
open Cryptlib.Protocols.Sphinx.KEMSphinx.RSOR (Name Msg Onion split join stepOf replyOf)
open Cryptlib.Primitives.WideBlockCipher (WideBlockCipher)
open Cryptlib.Primitives.MAC (MAC)
open Cryptlib.Primitives.KDF (KDF)
open Cryptlib.Primitives.StreamCipher (StreamCipher)
open Cryptlib.Primitives.NIKE.NIKE (NIKE)
open Cryptlib.Protocols.RSOR (Role)

/-! # STI↔ for NIKE Sphinx: the relay before the shown layer

The first half of STI↔: world 0, which shows the layer of the adversary's onion at forward
position `pos`, against the world in the middle, which shows the first layer of an onion over
the rest of the forward path. The relay before the shown layer may have either honest role, so
the two are compared through a hybrid, one role at a time. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The hop before the shown layer needs no further step: there is none, or it is the honest
relay with a role in `done`. -/
def tailDone {hon : Protocols.RSOR.Honest 𝒮} (done : Role → Bool)
    (c : Protocols.RSOR.TailChallenge hon) : Prop :=
  c.pos.val = 0
    ∨ ∃ ρ, done ρ = true ∧ ∃ k, k + 1 = c.pos.val ∧ c.req.fwd.hops[k]? = some (hon ρ)

open Classical in
/-- **A world between world 0 and the world in the middle**, from its draws: the middle world
when the hop before the shown layer needs no further step, and world 0 otherwise. -/
noncomputable def tailHybWorld (done : Role → Bool) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike
        geom) :
    Protocols.RSOR.World 𝒮 :=
  if tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 done c then tailMidWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 c r d
  else Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back

/-- That world with its draws. -/
noncomputable def tailHyb (done : Role → Bool) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) : ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  let d ← $ᵗ (RSOR.Draw nike geom)
  return tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 done c r d

/-- With both roles the relay before the shown layer can have handled, the hybrid is the world
in the middle. -/
theorem tailHyb_all {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay || ρ ==
        .back) c = tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c := by
  have hd : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay ||
      ρ == .back) c := by
    by_cases hp : c.pos.val = 0
    · exact Or.inl hp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rcases c.relay k hk.symm with h | h
      · exact Or.inr ⟨.relay, rfl, k, hk.symm, h⟩
      · exact Or.inr ⟨.back, rfl, k, hk.symm, h⟩
  unfold tailHyb tailHybWorld tailMid
  simp only [hd, ite_true]

/-- The middle world reads the challenger's randomness through its backward part only. -/
theorem tailMidWorld_congr {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r r' : RSOR.Randomness nike geom) (d : RSOR.Draw nike
        geom)
    (h : r.2 = r'.2) :
    tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d = tailMidWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 c r' d := by
  obtain ⟨a, b⟩ := r
  obtain ⟨a', b'⟩ := r'
  obtain rfl : b = b' := h
  rfl

/-- When the shown layer is the first, world 0 is the middle world with the challenger's own
forward draw. -/
theorem tailWorld_zero {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    (r : RSOR.Randomness nike geom) (hp : c.pos.val = 0) :
    Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back
      = tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r r.1 := by
  unfold Protocols.RSOR.tailWorld tailMidWorld
  congr 1
  show RSOR.form nike cipher macS kdfS streamS geom c.req r c.pos = _
  unfold RSOR.form
  rw [hp]
  rfl

set_option maxHeartbeats 2000000 in
/-- **World 0 is the hybrid with no role handled.** When the shown layer is the first there is
no relay before it, and world 0 is the middle world after renaming the forward draw. -/
theorem tailWorld_evalDistEq_tailHyb {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c false
      =ᵈ tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c := by
  have hw : (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c false
      = ($ᵗ (RSOR.Randomness nike geom) >>= fun r =>
        pure (Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back)) := by
    simp [Protocols.RSOR.tailIndistinguishable]
    rfl
  rw [hw]
  unfold tailHyb tailHybWorld
  by_cases hp : c.pos.val = 0
  · have hd : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c :=
      Or.inl hp
    simp only [hd, ite_true]
    have e : ∀ (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike geom),
        tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d = tailMidWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 c (default, r.2) d :=
      fun r d => tailMidWorld_congr nike cipher macS kdfS streamS geom hvalid hmactag h16 c r _ d
          rfl
    simp only [tailWorld_zero nike cipher macS kdfS streamS geom hvalid hmactag h16 c _ hp]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => by rw [e r r.1]) ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun r =>
      EvalDistEq.bind_right _ fun d => by rw [e r d]).symm
    refine EvalDistEq.trans (KEMSphinx.evalDistEq_pair_of_bijective
      (g := fun (x : RSOR.Draw nike geom) (y : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8
          16) =>
        (x, y)) Function.bijective_id
      (fun r : RSOR.Randomness nike geom =>
        (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (default, r.2)
            r.1) :
          ProbComp (Protocols.RSOR.World 𝒮)))).symm ?_
    refine EvalDistEq.trans ?_ (KEMSphinx.evalDistEq_snd (α := RSOR.Draw nike geom)
      (fun b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16 =>
        $ᵗ (RSOR.Draw nike geom) >>= fun d =>
          (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (default, b)
              d) :
            ProbComp (Protocols.RSOR.World 𝒮)))).symm
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · have hd : ¬ tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c :=
      fun h => by
      rcases h with h | ⟨ρ, h, -⟩
      · exact hp h
      · cases h
    simp only [hd, ite_false]
    exact (EvalDistEq.bind_right _ fun r =>
      OracleComp.EvalDistEq.bind_const ($ᵗ (RSOR.Draw nike geom)) _).symm

/-- **The first half of STI↔ through the hybrid.** The advantage in telling world 0 from the
world in the middle is at most the advantage in telling the hybrid with the role `.relay`
handled from the hybrid with both roles handled, and the advantage in telling the hybrid with
no role handled from the hybrid with the role `.relay` handled. -/
theorem tailFirst_le_steps (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world
        c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
        tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world
        c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
        tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).advantage names A).toReal
      ≤ ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
              : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).toReal
        + ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay) c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay) c) A)).toReal := by
  have h := Protocols.RSOR.tailPair_play_congr (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)
    (fun c => tailWorld_evalDistEq_tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 c)
    (fun c => Eq.mpr (congrArg (_ =ᵈ ·) (tailHyb_all nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c)) EvalDistEq.rfl) names A
  have e : ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).advantage names A).toReal
      = ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)).advantage names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).toReal :=
    (Protocols.RSOR.Property.advantage_toReal
        (P := Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
            𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
            hmactag h16 c)) names A).trans
      ((congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
        ((h true).prEvent_eq (fun b => b = true)) ((h false).prEvent_eq (fun b => b = true))).trans
      (Protocols.RSOR.Property.advantage_toReal (P := Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)) names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).symm)
  refine e.le.trans ?_
  exact Protocols.RSOR.tailPair_advantage_le (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) names
    (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)

/-! ## One step of the hybrid: the key game at the relay before the shown layer -/

/-- The hop before the shown layer is the honest relay with the role `ρ`. -/
def tailRho {hon : Protocols.RSOR.Honest 𝒮} (ρ : Role) (c : Protocols.RSOR.TailChallenge hon) :
    Prop :=
  ∃ k, k + 1 = c.pos.val ∧ c.req.fwd.hops[k]? = some (hon ρ)

/-- The relay `ρ` before the shown layer still waits for its step in the hybrid `dnv`: there
the hybrid shows world 0, whose shown layer reads that relay's keys. -/
def tailFrontOn (dnv : Role → Bool) (ρ : Role) {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) : Prop :=
  tailRho nike cipher macS kdfS streamS geom hvalid hmactag h16 ρ c ∧ ¬ tailDone nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dnv c

open Classical in
/-- The challenger's randomness with the secret `d` on the forward path, where the relay `ρ`
still waits for its step. -/
noncomputable def tailFrontKey (dnv : Role → Bool) (ρ : Role) {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) (r : (RSOR.Randomness nike geom))
    (d : Vector UInt8 nike.privateKeySize) : (RSOR.Randomness nike geom) :=
  if (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c) then setKey r d
      else r

/-- Drawing the randomness and a secret, and putting the secret on the forward path there, is
drawing the randomness. -/
theorem evalDistEq_tailFrontKey {δ : Type} (dnv : Role → Bool) (ρ : Role) {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    (K : (RSOR.Randomness nike geom) → ProbComp δ) :
    (do
      let r ← $ᵗ (RSOR.Randomness nike geom)
      let d ← $ᵗ (Vector UInt8 nike.privateKeySize)
      K (tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c r d)) =ᵈ ($ᵗ
          (RSOR.Randomness nike geom) >>= K) := by
  unfold tailFrontKey
  by_cases h : (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c)
  · simp only [h, ite_true]
    exact evalDistEq_setKey nike geom K
  · simp only [h, ite_false]
    exact EvalDistEq.bind_right _ fun r => OracleComp.EvalDistEq.bind_const _ (K r)

open Classical in
/-- The path whose keys the key game replaces for a step of the hybrid, and the relay's place
on it: the forward path and the hop before the shown layer, where the relay `ρ` still waits for
its step in the hybrid `dn`, whichever of the two hybrids of the step is shown: the two games
then have the relay refuse the same element. Elsewhere neither hybrid reads that relay's keys,
and the place is a path of one hop with the relay's own key. -/
noncomputable def tailFrontPlace (dn : Role → Bool) (ρ : Role) (_dnv : Role → Bool)
    (names : Role → Name) {pk : RSOR.Key nike} (ch : PropCh nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names pk) :
    Array PathHop × ℕ :=
  if (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ ch.c) then (RSOR.path
      nike ch.c.req.fwd [], ch.c.pos.val - 1)
  else (#[⟨default, Util.Bytes.ofVector (nike.encodePublicKey pk.1), []⟩], 0)

open Classical in
/-- **A hybrid world around the keys of the relay before the shown layer.** Where that relay
still waits for its step the shown layer is the layer of the adversary's onion from the hop
keys of the forward path; elsewhere the world does not read them. -/
noncomputable def tailFrontView (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (names : Role → Name) {pk : RSOR.Key nike} (ch : PropCh nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names pk)
    (o : (RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) (a : ByteArray) (ks : List HopKeys) :
        Protocols.RSOR.World 𝒮 :=
  if (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ ch.c) then
    { onion := onionOfKeys nike cipher macS kdfS streamS geom ch.c.pos ch.c.req o.1 a ks
      patch := (Protocols.RSOR.tailWorld (S := 𝒮) ch.c.req o.1 ch.c.pos ch.c.back).patch }
  else tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ch.c o.1 o.2

set_option maxHeartbeats 2000000 in
/-- **On the sender's own keys, the view is the hybrid world**, from the randomness with the
secret of the forward path replaced, when the adversary's onion builds. -/
theorem tailFrontView_real (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (names : Role → Name) {pk : RSOR.Key nike} (ch : PropCh nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names pk)
    (o : (RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) (d : Vector UInt8
        nike.privateKeySize) (pkt : ByteArray)
    (hon : (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ ch.c))
    (h : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike ch.c.req.fwd [.recipient
        ch.c.req.receiver]) (setKey o.1 d).1
      (RSOR.body nike macS kdfS streamS geom ch.c.req (setKey o.1 d)) 0 = .ok pkt) :
    tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike ch.c.req.fwd [.recipient
            ch.c.req.receiver]) (RSOR.path nike ch.c.req.fwd [.recipient
            ch.c.req.receiver]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            ch.c.req.fwd [.recipient ch.c.req.receiver]) (RSOR.path nike ch.c.req.fwd [.recipient
            ch.c.req.receiver]).size)
      = tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ch.c (setKey o.1 d)
          o.2 := by
  unfold tailFrontView tailHybWorld
  rw [ite_pos_inst _ hon, ite_neg_inst _ hon.2,
    onionOfKeys_real nike cipher macS kdfS streamS geom ch.c.req o.1 d pkt ch.c.pos h]
  rfl

/-- The challenger's draws for a hybrid world: its randomness, and the forward draw of the
world in the middle. -/
def tailFrontDraw : ProbComp ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  let dm ← $ᵗ (RSOR.Draw nike geom)
  return (r, dm)

/-- The draws of a hybrid world that the exact step does not cover: the relay `ρ` still waits
for its step, and the adversary's onion cannot be built. -/
def tailFrontBad (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) : Prop :=
  (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c) ∧ ¬ ∃ pkt,
      RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike D.c.req.fwd [.recipient
      D.c.req.receiver]) (setKey D.o.1 D.d).1
    (RSOR.body nike macS kdfS streamS geom D.c.req (setKey D.o.1 D.d)) 0 = .ok pkt

set_option maxHeartbeats 2000000 in
/-- **A hybrid world as its draws**, with the secret of the forward path drawn apart where the
relay `ρ` still waits for its step, and then the adversary's guess against the honest relays.
The key pair drawn first is that relay's. -/
theorem tailFront_play_evalDistEq (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) (b : Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).world c b = tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    Protocols.RSOR.Property.play names A b
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _
          (tailFrontDraw nike geom) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 ρ names D.k.1 D.keys)
            (fun h => if h = ρ then D.k.2 else (D.keys h).2)
            (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv D.c
                (tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c D.o.1
                D.d) D.o.2).patch)
          (A.guess D.st
            (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv D.c
                (tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c D.o.1
                D.d) D.o.2).onion)).run'
              D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names A b).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (hw out.1.1)).trans ?_
  unfold tailHyb tailFrontDraw
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact evalDistEq_tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ out.1.1
      fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm =>
    (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
        ρ names k.1 (keysOf nike ρ k₁ k₂)) (fun h => if h = ρ then k.2 else ((keysOf nike ρ k₁ k₂)
        h).2) (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv out.1.1 r
        dm).patch)
      (A.guess out.1.2 (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv
          out.1.1 r dm).onion)).run' out.2

/-- With the role `ρ` handled, the relay `ρ` does not wait for its step. -/
theorem tailFrontOn_done (dn : Role → Bool) (ρ : Role) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) :
    ¬ tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) ρ
        c := by
  intro h
  exact h.2 (Or.inr ⟨ρ, by simp, h.1⟩)

/-- The relay's place is on the path whose keys are replaced. -/
theorem tailFrontPos_lt (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name} {A
    : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) : (drawPos nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ
    names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) D)
    < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
    macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom
    hvalid hmactag h16 dn ρ dnv names) D).size := by
  have hsz : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) D).size = (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      dnv names (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1)).1.size := by
    unfold drawHops
    exact Array.size_modify
  rw [hsz]
  by_cases hon : (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c)
  · obtain ⟨k, hk, -⟩ := hon.1
    have hkl : k < D.c.req.fwd.hops.length :=
      lt_trans (Nat.lt_succ_self k) (lt_of_eq_of_lt hk D.c.pos.isLt)
    have hpos1 : D.c.pos.val - 1 = k :=
      (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
    have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
      unfold tailFrontPlace
      rw [ite_pos_inst _ hon, hpos1]
    exact lt_of_eq_of_lt (congrArg Prod.snd hpl) (lt_of_lt_of_eq hkl
      ((congrArg (fun pl : Array PathHop × ℕ => pl.1.size) hpl).trans
        (RSOR.path_size nike _ _)).symm)
  · have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1)
        = (#[⟨default, Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1), []⟩], 0) := by
      unfold tailFrontPlace
      exact ite_neg_inst _ hon
    exact lt_of_eq_of_lt (congrArg Prod.snd hpl) (lt_of_lt_of_eq Nat.zero_lt_one
      (congrArg (fun pl : Array PathHop × ℕ => pl.1.size) hpl).symm)

set_option maxHeartbeats 4000000 in
/-- **A hybrid world is the key game's real world, off the bad draws.** -/
theorem tailFront_sub_keyGame_le (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c) (b : Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).world c b = tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A b}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) _
              (tailFrontDraw nike geom)
          (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) A)
              true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[tailFrontBad
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv D]).toReal := by
  have e1 := (tailFront_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      dnv b hw names A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ ρ
      names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) _
    (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16
        dn ρ dnv names) A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (tailFrontBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dnv)
    (fun D hD => ?_) (fun x => x = true)
  by_cases hon : (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c)
  · obtain ⟨pkt, hpkt⟩ := Classical.not_not.mp (fun h => hD ⟨hon, h⟩)
    obtain ⟨k, hk, hhop⟩ := hon.1
    have hkl : k < D.c.req.fwd.hops.length :=
      lt_trans (Nat.lt_succ_self k) (lt_of_eq_of_lt hk D.c.pos.isLt)
    have hkey : (D.c.req.fwd.hops[k]'hkl).key = D.k.1 := by
      have h1 : D.c.req.fwd.hops[k]'hkl = honAt nike cipher macS kdfS streamS geom hvalid hmactag
          h16 ρ names D.k.1 D.keys ρ :=
        Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hhop)
      rw [h1]
      exact ite_pos_inst _ rfl
    have hpos1 : D.c.pos.val - 1 = k :=
      (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
    have hsz := RSOR.path_size nike D.c.req.fwd ([] : List RoutingCommand)
    have hmod := modify_publicKey_self (RSOR.path nike D.c.req.fwd []) k
      (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
      (lt_of_lt_of_eq hkl hsz.symm) (by
        rw [RSOR.path_getElem! nike _ _ _ hkl]
        exact congrArg (fun key : RSOR.Key nike =>
          Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
    have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
        D.c.req.fwd []) (RSOR.path nike D.c.req.fwd []).size
        = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
            D.c.req.fwd [.recipient D.c.req.receiver]) (RSOR.path nike D.c.req.fwd [.recipient
            D.c.req.receiver]).size :=
      (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
          D.c.req.fwd [])) hsz).trans
        ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike D.c.req.fwd [] i hi)).trans
            (congrArg PathHop.publicKey (RSOR.path_getElem! nike D.c.req.fwd
              [.recipient D.c.req.receiver] i hi)).symm).trans
          (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
              nike D.c.req.fwd [.recipient D.c.req.receiver])) (RSOR.path_size nike D.c.req.fwd
            [.recipient D.c.req.receiver]).symm))
    have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
      unfold tailFrontPlace
      rw [ite_pos_inst _ (hsub _ hon), hpos1]
    have hkeyF : tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c D.o.1
        D.d = setKey D.o.1 D.d := by
      unfold tailFrontKey
      exact ite_pos_inst _ hon
    rw [hkeyF]
    unfold propRealOf
    simp only [hpl]
    rw [hmod, hK]
    refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hkl hsz.symm)).symm
    rw [tailFrontView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) D.o D.d pkt hon hpkt]
  · have hview : ∀ (a : ByteArray) (ks : List HopKeys),
        tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
            (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D.k.1) D.o a ks = tailHybWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dnv D.c D.o.1 D.o.2 :=
      fun a ks => by
        unfold tailFrontView
        exact ite_neg_inst _ hon
    have hkeyF : tailFrontKey nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c D.o.1
        D.d = D.o.1 := by
      unfold tailFrontKey
      exact ite_neg_inst _ hon
    rw [hkeyF]
    unfold propRealOf
    simp only [hview]
    exact (ite_eq_left (tailFrontPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
        dnv D)).symm

/-! ## The layer after the relay, from its keystream -/

omit cipher hvalid hmactag h16 in
set_option maxHeartbeats 4000000 in
/-- **The layer after hop `j`, from the hops' functions, does not read hop `j`'s tagging
function or encryption**, nor those of the hops in front: its header is of the layers after
`j`, and its payload is what the hops after `j` left. -/
theorem layerFn_succ_congr (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (kf : ℕ → ByteArray) (tg tg' en en' : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (j : ℕ) (hj : j + 1 < (RSOR.path nike q.fwd [.recipient q.receiver]).size)
    (htg : ∀ i, j < i → tg i = tg' i) (hen : ∀ i, j < i → en i = en' i) :
    layerFn nike macS kdfS streamS geom q r kf tg en ge (j + 1)
      = layerFn nike macS kdfS streamS geom q r kf tg' en' ge (j + 1) := by
  unfold layerFn
  have hiso := nikeHdrTrace_isSome geom kf kf tg tg' ge ge (RSOR.filler nike geom (RSOR.path nike
      q.fwd [.recipient q.receiver]) r.1) (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient
      q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (RSOR.path nike q.fwd
      [.recipient q.receiver]).size
  have hL : layerHdr geom kf tg ge (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient
      q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (j + 1)
      = layerHdr geom kf tg' ge (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient
          q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (j + 1) :=
    layerHdr_congr_tail geom _ _ _ _ _ _ _ _ j hj (fun i hi => ⟨rfl, htg i hi, rfl⟩) rfl
  have hE : encTrace en (RSOR.path nike q.fwd [.recipient q.receiver]).size ((⟨Array.replicate
      geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body nike macS kdfS streamS geom q r)
      ((RSOR.path nike q.fwd [.recipient q.receiver]).size - (j + 1))
      = encTrace en' (RSOR.path nike q.fwd [.recipient q.receiver]).size ((⟨Array.replicate
          geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body nike macS kdfS streamS geom q r)
          ((RSOR.path nike q.fwd [.recipient q.receiver]).size - (j + 1)) :=
    encTrace_congr _ _ _ _ _ (Nat.sub_le _ _) (fun i hi _ => hen i (by omega))
  by_cases hb : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength
  · rw [ite_eq_left hb, ite_eq_left hb]
    cases h1 : nikeHdrTrace geom kf tg ge (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient
        q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (RSOR.path nike q.fwd
        [.recipient q.receiver]).size with
    | none =>
      cases h2 : nikeHdrTrace geom kf tg' ge (RSOR.filler nike geom (RSOR.path nike q.fwd
          [.recipient q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (RSOR.path
          nike q.fwd [.recipient q.receiver]).size with
      | none => rfl
      | some s' =>
        rw [h1, h2] at hiso
        cases hiso
    | some s =>
      cases h2 : nikeHdrTrace geom kf tg' ge (RSOR.filler nike geom (RSOR.path nike q.fwd
          [.recipient q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) (RSOR.path
          nike q.fwd [.recipient q.receiver]).size with
      | none =>
        rw [h1, h2] at hiso
        cases hiso
      | some s' =>
        dsimp only
        rw [hL, hE]
  · rw [ite_eq_right hb, ite_eq_right hb]

omit h16 in
include hvalid hmactag in
set_option maxHeartbeats 4000000 in
/-- **The layer after hop `j`, its keystream given, reads hop `j`'s keys through its blinding
factor only.** The hop's MAC key and payload key are not read: its tag and its encryption are
of the layer before. -/
theorem nextOfStream_keys (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (a : ByteArray) (ks ks' : List HopKeys) (j : ℕ) (U : ByteArray)
    (hj : j + 1 < (RSOR.path nike q.fwd [.recipient q.receiver]).size) (hjk : j < ks.length) (hjk'
        : j < ks'.length)
    (hU : U.size = geom.routingInfoLength + geom.perHopRoutingInfoLength)
    (ha : a.size = nike.publicKeySize)
    (hne : ∀ i, i ≠ j → ks.toArray[i]! = ks'.toArray[i]!)
    (hbf : (ks.toArray[j]!).blindingFactor = (ks'.toArray[j]!).blindingFactor) :
    nextOfStream nike cipher macS kdfS streamS geom q r a ks j U = nextOfStream nike cipher macS
        kdfS streamS geom q r a ks' j U := by
  have hksf : (Function.update (keysKs geom streamS ks.toArray) j U) = (Function.update (keysKs
      geom streamS ks'.toArray) j U) := funext fun i => by
    by_cases hi : i = j
    · rw [hi, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      unfold keysKs
      rw [hne i hi]
  have hge : blindElem nike a ks.toArray = blindElem nike a ks'.toArray := funext fun i =>
    blindElem_congr nike a _ _ (fun n => by
      by_cases hn : n = j
      · rw [hn]
        exact hbf
      · rw [hne n hn]) i
  rw [nextOfStream_eq_layerFn nike cipher macS kdfS streamS geom q r a ks j U hvalid hmactag hj hjk
      hU ha,
    nextOfStream_eq_layerFn nike cipher macS kdfS streamS geom q r a ks' j U hvalid hmactag hj hjk'
        hU ha, hksf, hge]
  exact layerFn_succ_congr nike macS kdfS streamS geom q r _ _ _ _ _ _ j hj
    (fun i hi => by
      funext M
      unfold keysTag
      rw [hne i (Nat.ne_of_gt hi)])
    (fun i hi => by
      funext b
      unfold keysEnc
      rw [hne i (Nat.ne_of_gt hi)])

open Classical in
/-- **A hybrid world from the keystream of the relay before the shown layer.** Where that
relay still waits for its step the shown layer is the layer after it, from its keystream `U`
and the hops' keys `ks`; elsewhere the world does not read them. -/
noncomputable def tailFrontViewU (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (names : Role → Name) {pk : RSOR.Key nike} (ch : PropCh nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names pk)
    (o : (RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) (a : ByteArray) (ks : List HopKeys)
        (U : ByteArray) :
    Protocols.RSOR.World 𝒮 :=
  if (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ ch.c) then
    { onion := nextOfStream nike cipher macS kdfS streamS geom ch.c.req o.1 a ks (ch.c.pos.val - 1)
        U
      patch := (Protocols.RSOR.tailWorld (S := 𝒮) ch.c.req o.1 ch.c.pos ch.c.back).patch }
  else tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ch.c o.1 o.2

set_option maxHeartbeats 4000000 in
/-- **A hybrid world with the relay's keys replaced reads them through its header keystream
and its blinding seed only.** The view on the hops' keys with the relay's from the draws `rx`
and the MAC key `km` is the view from the keystream of those keys, on the hops' keys with the
relay's from any draws with the same blinding seed. -/
theorem tailFrontView_stream (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c)
    {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (rx rx' : Rest)
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A) (km km' : Vector UInt8 32)
    (hs : rx.2 = rx'.2) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) km
      = tailFrontViewU nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
          (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D.k.1) D.o (Util.Bytes.ofVector (nike.encodePublicKey
          (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D)))) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km') (keysKs
          geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names)
            D)) := by
  unfold drawView tailFrontView tailFrontViewU
  dsimp only
  by_cases hon : (tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ D.c)
  · rw [ite_pos_inst _ hon, ite_pos_inst _ hon]
    obtain ⟨k, hk, hhop⟩ := hon.1
    have hkl : k < D.c.req.fwd.hops.length :=
      lt_trans (Nat.lt_succ_self k) (lt_of_eq_of_lt hk D.c.pos.isLt)
    have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
    have hpos1 : D.c.pos.val - 1 = k :=
      (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
    have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
      unfold tailFrontPlace
      rw [ite_pos_inst _ (hsub _ hon), hpos1]
    have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D) = k := congrArg Prod.snd hpl
    have hsize : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D).size = D.c.req.fwd.hops.length := by
      unfold drawHops
      simp only [Array.size_modify]
      exact (congrArg (fun pl : Array PathHop × ℕ => pl.1.size) hpl).trans
        (RSOR.path_size nike _ _)
    have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
        D.c.req.fwd.hops.length := RSOR.path_size nike _ _
    have hlen1 : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).length =
        D.c.req.fwd.hops.length := by
      unfold drawKeys
      rw [hopKeysWith_length]
      exact hsize
    have hlen2 : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km').length =
        D.c.req.fwd.hops.length := by
      unfold drawKeys
      rw [hopKeysWith_length]
      exact hsize
    have hposlt : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D) < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D).size := by
      rw [hJ, hsize]
      exact hkl
    have hKj1 : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A))
        km).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D)]! = restKeys rx km := by
      unfold drawKeys
      exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _ hposlt)
    have hKj2 : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A))
        km').toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) D)]! = restKeys rx' km' := by
      unfold drawKeys
      exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _ hposlt)
    have hfac : RSOR.factor nike (restKeys rx km) = RSOR.factor nike (restKeys rx' km') :=
      congrArg (fun sd : Vector UInt8 32 => (nike.decodePrivateKey (Util.Bytes.toVecN
        nike.privateKeySize (blindingFactorPrivKey sd))).getD default) hs
    have hne : ∀ i, i ≠ k → (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray[i]!
        = (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) km').toArray[i]! := fun i hi => by
      unfold drawKeys
      exact toArray_getElem!_congr _ _ i ((hopKeysWith_congr nike kdfS _ _ _ _ _ hfac _).2 i
        (fun h => hi (h.trans hJ)))
    have hbf : ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A))
        km).toArray[k]!).blindingFactor = ((drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A))
        km').toArray[k]!).blindingFactor := by
      rw [← hJ, hKj1, hKj2]
      exact congrArg blindingFactorPrivKey hs
    have e1 := onionOfKeys_succ nike cipher macS kdfS streamS geom D.c.req D.o.1 (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) km).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km) k
      (lt_of_lt_of_eq hkl hszF.symm) (lt_of_lt_of_eq hkl hlen1.symm) h16
      (fun st hst => keysHdr_size nike macS streamS geom hvalid
        hmactag D.c.req D.o.1 (drawKey nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) km) st
        (lt_of_lt_of_eq (Nat.zero_lt_of_lt hkl) hszF.symm) hst)
    rw [hk] at e1
    have e2 := nextOfStream_keys nike cipher macS kdfS streamS geom hvalid hmactag D.c.req D.o.1
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray
          0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km) (drawKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) km') k (keysKs geom streamS (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) km).toArray k)
      (lt_of_lt_of_eq hk1 hszF.symm) (lt_of_lt_of_eq hkl hlen1.symm)
      (lt_of_lt_of_eq hkl hlen2.symm) (streamS.keystream_size _ _ _)
      (Util.Bytes.size_ofVector _) hne hbf
    have hidx : nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
        (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx', D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km') k (keysKs
        geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray
          k)
        = nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
            (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx', D) : (Rest × PropDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km') (D.c.pos.val - 1)
          (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
              macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) ((rx, D) : (Rest × PropDraw
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
              {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
              nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ
              names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray (drawPos
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
              {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
              nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ
              names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
              names) D)) := by
      rw [hpos1, hJ]
    exact congrArg (fun on : Onion geom =>
      ({ onion := on
         patch := (Protocols.RSOR.tailWorld (S := 𝒮) D.c.req D.o.1 D.c.pos D.c.back).patch } :
        Protocols.RSOR.World 𝒮)) (e1.trans (e2.trans hidx))
  · rw [ite_neg_inst _ hon, ite_neg_inst _ hon]

/-! ## One step of the hybrid: the MAC, payload cipher and keystream steps -/

/-- The keystream of the relay's replaced keys. -/
theorem tailFront_keysKs (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name} {A
    : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (rx : Rest) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (km : Vector UInt8 32) :
    keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) D)
      = streamS.keystream (Util.Bytes.ofVector (restKeys rx km).headerEncryption)
        (Util.Bytes.ofVector (restKeys rx km).headerEncryptionIV) (geom.routingInfoLength +
            geom.perHopRoutingInfoLength) := by
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) ((rx, D) : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) km).toArray[(drawPos
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dnv names) D)]!
      = restKeys rx km := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _
      (hopKeysWith_getElem nike kdfS _ _ _ _ _ (tailFrontPos_lt nike cipher macS kdfS streamS geom
          hvalid hmactag h16 dn ρ dnv D))
  unfold keysKs
  rw [hKj]

/-- The bytes the relay's tag is over in the game after the MAC step: they carry the element
that reaches the relay. No tag under the relay's MAC key is shown, so nothing else is read; the
bytes begin with a version no relay accepts, so the relay answers nothing under them. -/
noncomputable def tailFrontM (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role →
    Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (x : (Rest ×
    PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
    macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) : ByteArray :=
  (⟨#[1, 1]⟩ : ByteArray) ++ drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) x.2
    ++ KEMSphinx.zeroBytes geom.routingInfoLength

/-- The element that reaches the relay has an element's length. -/
theorem tailFrontElem_size (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) :
    (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) D).size = nike.publicKeySize := by
  unfold drawElem
  rw [groupElem_eq_blindElem, blindElem_size]
  exact Util.Bytes.size_ofVector _

theorem tailFrontM_size (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name} {A
    : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) :
    (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x).size = 2 +
        nike.publicKeySize + geom.routingInfoLength := by
  unfold tailFrontM
  rw [ByteArray.size_append, ByteArray.size_append, KEMSphinx.zeroBytes_size,
    tailFrontElem_size nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x.2]
  rfl

theorem tailFrontM_extract (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) :
    (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x).extract 2 (2 +
        nike.publicKeySize)
      = drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) x.2
          := by
  have h2 : (⟨#[1, 1]⟩ : ByteArray).size = 2 := rfl
  have he := tailFrontElem_size nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x.2
  unfold tailFrontM
  rw [Util.Bytes.extract_append_of_le _ _ (by rw [ByteArray.size_append, h2, he])]
  have h := Util.Bytes.extract_append_right (⟨#[1, 1]⟩ : ByteArray)
    (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) x.2)
  rw [h2, he] at h
  exact h

/-- The hybrid's view does not read the relay's MAC key. -/
theorem tailFrontView_km (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c) {names : Role → Name} {A
    : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) x km = drawView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) x default := by
  obtain ⟨rx, D⟩ := x
  rw [tailFrontView_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub rx
      rx D
      km default rfl,
    tailFrontView_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub rx rx D
        default default rfl, tailFront_keysKs nike cipher macS kdfS streamS geom hvalid hmactag h16
        dn ρ dnv rx D km,
    tailFront_keysKs nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv rx D default]
  rfl

/-- A hybrid world from the relay's tag, which it does not show. -/
noncomputable def tailFrontViewT (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role →
    Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (_ : Vector UInt8 macS.tagSize) :
    Protocols.RSOR.World 𝒮 :=
  drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
      : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dnv names) x default

/-- **The MAC step for a hybrid world.** With the keys of the relay before the shown layer
replaced, the relay may refuse the element of its place but under one header, up to a MAC
forgery. The hybrid shows no tag under that relay's MAC key. -/
theorem tailFront_keyGame_sub_macOnly_le (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) _ (tailFrontDraw nike geom)
        (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) A)
            false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS
          geom hvalid hmactag h16 dn ρ dnv names) A
          (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv))}[b =
              true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) _ (tailFrontDraw nike geom) A
        (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewT
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ : (Rest × PropDraw nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A) => True) x]).toReal
      := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) _ _ (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) A (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
    (tailFrontViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (fun _ => True)
        (fun x _ => tailFrontM_size nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
        x)
    (fun x km _ => ?_)
  exact tailFrontView_km nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub x km

/-- The sender encrypts no block under that relay's payload key that the hybrid shows. -/
def tailFrontPlain (_dn : Role → Bool) (ρ : Role) (_dnv : Role → Bool) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 _dn c)
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => _dn r || r == ρ) c)).Adversary}
    (_ : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 _dn c)
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => _dn r || r == ρ) c)) ρ names
          ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) : (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)) :=
  default

/-- A hybrid world from the encrypted block, which it does not use. -/
noncomputable def tailFrontViewE (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role →
    Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (_ : (Vector UInt8 (geom.payloadTagLength +
    geom.forwardPayloadLength))) : Protocols.RSOR.World 𝒮 :=
  drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
      : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dnv names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x default) x.2.1

set_option maxHeartbeats 4000000 in
/-- **The payload cipher step for a hybrid world.** The hybrid does not read the payload key
of the relay before the shown layer. -/
theorem tailFront_macOnly_sub_pay_le (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    |(Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dnv names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ dnv names) A
        (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv))}[b =
            true]).toReal
      - (Pr{let b ← ((propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS
          geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlain nike cipher macS kdfS streamS geom
          hvalid hmactag h16 dn ρ dnv) (tailFrontViewE nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn ρ dnv)).exp cipher false)}[b = true]).toReal|
    ≤ (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ : (PropPayX nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A) => True)
        z.2]).toReal
      + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dnv names) _ (tailFrontDraw nike geom) A (tailFrontM
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlain nike
          cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewE nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)).adv
          true)}[b = true]).toReal
        - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) _ (tailFrontDraw nike geom) A
            (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
            (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
            (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)).adv
            false)}[b = true]).toReal| := by
  refine macOnly_sub_propPay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) _ _ (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) A (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
    (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewE
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (fun _ => True)
    (fun D => tailFrontPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv D)
        (fun x _ => tailFrontM_size nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
        _)
    (fun x _ => tailFrontM_extract nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
        _) (fun x kp _ => rfl) (fun x kp _ => ?_)
  unfold tailFrontViewE
  show drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dnv names)
      ((((kp, x.1, x.2.2.1), x.2.2.2.1), x.2.2.2.2) : (Rest × PropDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) x.2.1
    = drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names)
      ((((default, x.1, x.2.2.1), x.2.2.2.1), x.2.2.2.2) : (Rest × PropDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) x.2.1
  rw [tailFrontView_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub ((kp,
      x.1, x.2.2.1), x.2.2.2.1)
      ((default, x.1, x.2.2.1), x.2.2.2.1) x.2.2.2.2 x.2.1 x.2.1 rfl,
    tailFrontView_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub
        ((default,
        x.1, x.2.2.1), x.2.2.2.1)
      ((default, x.1, x.2.2.1), x.2.2.2.1) x.2.2.2.2 x.2.1 x.2.1 rfl,
    tailFront_keysKs nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv _ x.2.2.2.2
        x.2.1, tailFront_keysKs nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv _
        x.2.2.2.2 x.2.1]
  rfl

/-- The bytes after the MAC step, in the game played from the relay's keystream: they do not
read it. -/
noncomputable def tailFrontMS (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role →
    Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (x : (PropStrX
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (_ : KEMSphinx.Keystream geom) : ByteArray :=
  tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x) default)

/-- No block of the sender's under that relay's payload key. -/
def tailFrontPlainS (_dn : Role → Bool) (ρ : Role) (_dnv : Role → Bool) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 _dn c)
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => _dn r || r == ρ) c)).Adversary}
    (_ : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 _dn c)
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => _dn r || r == ρ) c)) ρ names
          ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)
    (_ : KEMSphinx.Keystream geom) : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) :=
  default

/-- **A hybrid world from the header keystream of the relay before the shown layer.** -/
noncomputable def tailFrontViewS (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool) {names : Role →
    Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
    c)).Adversary} (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (U : KEMSphinx.Keystream geom) (_ : (Vector UInt8
    (geom.payloadTagLength + geom.forwardPayloadLength))) :
    Protocols.RSOR.World 𝒮 :=
  tailFrontViewU nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names (⟨x.2.2.keys,
      x.2.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x.2.2.k.1)
    x.2.2.o
    (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
          {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
          cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest
          𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names x.2.2))))
    (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names)
      (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names x) default) default)
    (Util.Bytes.ofVector U)

set_option maxHeartbeats 4000000 in
/-- **A hybrid world: the payload game with the ideal cipher reads the relay's header key and
IV through its keystream only.** -/
theorem tailFrontPay_ideal_eq (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) (iv : Vector UInt8 16)
    (km he seed : Vector UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (u v : (Vector
        UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
    propPayIdealRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) _ (tailFrontDraw nike geom) A (tailFrontM
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlain nike cipher
        macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
        (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) ((iv, km,
            he, seed, D) : (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A)) u v
      = (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv names) A
          (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
          (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
          (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)) ((km,
          seed, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A))
          ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u v := by
  have hU : Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) =
      streamS.keystream (Util.Bytes.ofVector he)
      (Util.Bytes.ofVector iv) (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    Util.Bytes.ofVector_toVecN _ (streamS.keystream_size _ _ _)
  have hview : tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv ((iv,
      km, he, seed, D) : (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) u = tailFrontViewS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv ((km, seed, D) : (PropStrX nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
      nike geom)) A)) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u := by
    unfold tailFrontViewE tailFrontViewS
    show drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) (tailFrontView nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) ((((default, iv, he), seed), D) : (Rest ×
        PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) km = _
    rw [tailFrontView_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv hsub
        ((default, iv, he), seed) ((default, default, default), seed)
        D km default rfl, tailFront_keysKs nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
            ρ dnv _ D km]
    exact congrArg (tailFrontViewU nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
        names (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) D.o _ _) hU.symm
  exact propPayIdealRun_eq_strRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dnv)
    (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewE
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontMS nike cipher
        macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
    (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv)
        (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) iv km he
        seed D u v rfl rfl hview

/-- **The keystream step for a hybrid world.** -/
theorem tailFront_pay_evalDistEq_prg (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    (hsub : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dnv ρ c → tailFrontOn
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) _ (tailFrontDraw nike geom) A (tailFrontM
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlain nike cipher
        macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewE nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv)).exp cipher false
      =ᵈ PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
        (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dnv names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlainS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dnv))) :=
  propPay_exp_false_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv
      names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dnv)
    (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewE
        nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) (propStrRun nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) A (tailFrontMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlainS nike cipher macS kdfS streamS
        geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ dnv))
    (fun iv km he seed D u v => tailFrontPay_ideal_eq nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ dnv hsub names A iv km he seed D u v)

/-! ## One step of the hybrid, down to a uniform keystream -/

/-- **One step of the hybrid with the relay's keys replaced.** The advantage in telling the
hybrid `dn` from the hybrid with the role `ρ` handled too is at most the chance of a bad draw
for each, the advantage of each world's adversary in the key game, and the distance between
the two key games with the keys of the relay `ρ` replaced. -/
theorem tailFront_le_keyGame (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[tailFrontBad nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom)
            A)}[tailFrontBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
            D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw
            nike geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
            (fun r => dn r || r == ρ) names) A)
        + keyAdvantage cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom)
            (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) A)
        + |(Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _
            (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A) false)}[x = true]).toReal -
            (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom)
            (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) A)
            false)}[x = true]).toReal| := by
  refine (Protocols.RSOR.Property.advantage_toReal (P := (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c))) names A).le.trans ?_
  refine (abs_sub_le_five _ _ (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw nike
      geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn
      r || r == ρ) names) A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ dn names) A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher
        macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A)
        false)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ dn names) A) false)}[x = true]).toReal).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tailFront_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
        dn r || r == ρ) (fun c h => absurd h (tailFrontOn_done nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ c)) true (fun _ => rfl) names A)
    (tailFront_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn (fun _
        h => h) false
        (fun _ => rfl) names A))
    (le_of_eq rfl)) (le_of_eq rfl)) le_rfl

set_option maxHeartbeats 4000000 in
/-- **One step of the hybrid, down to a uniform keystream at the relay before the shown
layer.** The advantage in telling the hybrid `dn` from the hybrid with the role `ρ` handled
too is at most, for each of the two: the chance of a bad draw, the key game advantage, a MAC
forgery, a one-query advantage against the payload cipher, the advantage against the
keystream generator; and then the distance between the two games played from a uniform
keystream. The two chances of the form `¬ True` are zero. -/
theorem tailFront_le_stream (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[tailFrontBad nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom)
            A)}[tailFrontBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
            D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw
            nike geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
            (fun r => dn r || r == ρ) names) A)
        + keyAdvantage cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom)
            (tailFrontView nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) A)
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom) A
            (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)))}[b =
            true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬
            (fun _ : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A) => True) x]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw
            nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
            (fun r => dn r || r == ρ)) (tailFrontViewT nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn ρ (fun r => dn r || r == ρ))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬
            (fun _ : (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A) => True) x]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬
            (fun _ : (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A) => True) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom) A
            (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)).adv
            true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
            (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) _
            (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn ρ dn) (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16 dn ρ dn) (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
            dn)).adv false)}[b = true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬
            (fun _ : (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A) => True) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _
            (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlain nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewE nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))).adv
            true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
            (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn
            r || r == ρ) names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlain nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
            (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn
            r || r == ρ))).adv false)}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A (tailFrontMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
            (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
            dn r || r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16
            dn ρ (fun r => dn r || r == ρ)))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A (tailFrontMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
            (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
            dn r || r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16
            dn ρ (fun r => dn r || r == ρ)))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A (tailFrontMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
            (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
            dn r || r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16
            dn ρ (fun r => dn r || r == ρ)))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn))))}[b = true]).toReal| := by
  have key : ∀ (adv b0 b1 k0 k1 g1 g0 m1 m0 e1 e0 i1 i0 f0 s0 f1 s1 gd0 o0 gd1 o1 : ℝ),
      adv ≤ b0 + b1 + k0 + k1 + |g1 - g0| → |g0 - m0| ≤ f0 + s0 → |g1 - m1| ≤ f1 + s1 →
      |m0 - e0| ≤ gd0 + o0 → |m1 - e1| ≤ gd1 + o1 →
      adv ≤ b0 + b1 + k0 + k1 + f0 + s0 + f1 + s1 + gd0 + o0 + gd1 + o1
        + |e1 - i1| + |e0 - i0| + |i1 - i0| := by
    intro adv b0 b1 k0 k1 g1 g0 m1 m0 e1 e0 i1 i0 f0 s0 f1 s1 gd0 o0 gd1 o1 h hm0 hm1 hp0 hp1
    have t1 := abs_sub_le g1 m1 g0
    have t2 := abs_sub_le m1 e1 g0
    have t3 := abs_sub_le e1 i1 g0
    have t4 := abs_sub_le i1 i0 g0
    have t5 := abs_sub_le i0 e0 g0
    have t6 := abs_sub_le e0 m0 g0
    rw [abs_sub_comm i0 e0] at t5
    rw [abs_sub_comm e0 m0] at t6
    have t7 := abs_sub_comm m0 g0
    linarith
  have hk := tailFront_le_keyGame nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ names A
  have m0 := tailFront_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ dn (fun _ h => h) names A
  have m1 := tailFront_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ (fun r => dn r || r == ρ) (fun c h => absurd h (tailFrontOn_done nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ c)) names A
  have p0 := tailFront_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ dn (fun _ h => h) names A
  have p1 := tailFront_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ (fun r => dn r || r == ρ) (fun c h => absurd h (tailFrontOn_done nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ c)) names A
  rw [(tailFront_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      (fun _ h => h)
      names A).prEvent_eq (fun b => b = true)] at p0
  rw [(tailFront_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun
      r => dn r || r == ρ) (fun c h => absurd h (tailFrontOn_done nike cipher macS kdfS streamS
          geom hvalid hmactag h16 dn ρ c)) names A).prEvent_eq (fun b => b = true)]
    at p1
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk m0 m1 p0 p1

/-! ## One step of the hybrid: the game from a uniform keystream reads it through the world -/

/-- **A relay answers nothing to a packet of another version.** -/
theorem procD_badVersion (M' : MAC) (S' : StreamCipher) {L : ℕ}
    (keysOf : ByteArray → Except String HopKeys)
    (Dc : HopKeys → Vector UInt8 L → Vector UInt8 L) (pkt : ByteArray)
    (h : (pkt.extract 0 2).data ≠ v0AD.data) :
    procD nike M' S' geom keysOf Dc pkt = none := by
  unfold procD unwrapNIKEDec
  by_cases h1 : pkt.size < 2 + nike.publicKeySize + geom.routingInfoLength + macLength
  · rw [dite_eq_left h1]
    rfl
  · rw [dite_eq_right h1]
    simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, bind, Except.bind]
    rfl

include hvalid hmactag in
/-- **The one header the relay answers in a hybrid's game is of another version**: so is every
onion with that header. -/
theorem tailFrontH_version (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (U :
        KEMSphinx.Keystream geom)
    (o : Onion geom) (ho : o.1 = (Util.Bytes.toVecN geom.headerLength ((Util.Bytes.ofVector
        (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (tailFrontMS nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x U))) ++ Util.Bytes.ofVector
        (propStrTag nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv) x U)))) :
    ((join o).extract 0 2).data ≠ v0AD.data := by
  obtain ⟨-, -, -, hhdr, -⟩ := id hvalid
  have had : adLength = 2 := rfl
  have hM : (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv (propPayRest
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x) default)).size = 2 + nike.publicKeySize + geom.routingInfoLength :=
    tailFrontM_size nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv _
  have hMS : (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x U) =
      (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x) default)) := rfl
  have hB : ((Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize
      + geom.routingInfoLength) (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dnv x U))) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
          dnv) x U)).size
      = geom.headerLength := by
    rw [ByteArray.size_append, Util.Bytes.size_ofVector, Util.Bytes.size_ofVector, hmactag,
      hhdr, had]
  have h1 : Util.Bytes.ofVector o.1 = (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag
      h16 dn ρ dnv (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names x) default)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv) x U)
      := by
    rw [ho, Util.Bytes.ofVector_toVecN _ hB, hMS, Util.Bytes.ofVector_toVecN _ hM]
  have hA : (⟨#[1, 1]⟩ : ByteArray).size = 2 := rfl
  have h2 : (join o).extract 0 2 = (⟨#[1, 1]⟩ : ByteArray) := by
    unfold join
    rw [h1, Util.Bytes.extract_append_of_le _ _ (by
        rw [ByteArray.size_append, hM]
        omega),
      Util.Bytes.extract_append_of_le _ _ (by
        rw [hM]
        omega)]
    unfold tailFrontM
    rw [Util.Bytes.extract_append_of_le _ _ (by
        rw [ByteArray.size_append, hA]
        omega)]
    exact Util.Bytes.extract_append_left (⟨#[1, 1]⟩ : ByteArray) _
  rw [h2]
  decide

/-- **A hybrid's game from a uniform keystream, on the world it shows.** -/
noncomputable def tailFrontRunW (dn : Role → Bool) (ρ : Role) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (km : Vector UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (W :
        Protocols.RSOR.World 𝒮) :
    ProbComp Bool :=
  propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dn)
    (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn) (fun _ _ _ =>
        W) ((km, default, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) default default
    default

set_option maxHeartbeats 4000000 in
/-- **A hybrid's game from a uniform keystream reads the keystream, the two blocks and the
relay's blinding seed through the world it shows.** The relay answers nothing under the one
header of the game, which is of another version; the relay's place, and so the element it
refuses, is the same for the two hybrids of a step. -/
theorem tailFrontRun_world (dn : Role → Bool) (ρ : Role) (dnv : Role → Bool)
    {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (U :
        KEMSphinx.Keystream geom)
    (u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
    (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv names) A (tailFrontMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dnv) (tailFrontPlainS nike cipher macS kdfS streamS
        geom hvalid hmactag h16 dn ρ dnv) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ dnv)) x U u v
      = tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ x.1 x.2.2
          (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x U u) :=
          by
  unfold tailFrontRunW propStrRun
  refine congrArg (fun (impl : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp)) => (simulateQ impl (A.guess x.2.2.st
    (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x U
        u).onion)).run' x.2.2.log) ?_
  refine withDec_eq_of_patch ρ _ _ _ _ _ _ _ _ _ _ _ (fun o ho => ?_) (fun msg o ho => ?_)
  · have hv := tailFrontH_version nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x
      U o ho
    exact congrArg (fun res : ProcResult => (tailFrontViewS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ dnv x U u).patch.proc ρ o
        (stepOf geom res))
      ((procD_badVersion nike geom _ _ _ _ _ hv).trans
        (procD_badVersion nike geom _ _ _ _ _ hv).symm)
  · have hv := tailFrontH_version nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dnv x
      U o ho
    exact congrArg (fun res : ProcResult => (tailFrontViewS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ dnv x U u).patch.reply ρ
        msg o (replyOf cipher geom msg res))
      ((procD_badVersion nike geom _ _ _ _ _ hv).trans
        (procD_badVersion nike geom _ _ _ _ _ hv).symm)

open Classical in
/-- **With the role `ρ` handled, the hybrid shows the world in the middle where the relay `ρ`
waited for its step**, and what the hybrid before it shows elsewhere. -/
theorem tailHybWorld_step (dn : Role → Bool) (ρ : Role) {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) (r : RSOR.Randomness nike geom)
    (d : RSOR.Draw nike geom) :
    tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c
        r d
      = if tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c then
          tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d
        else tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c r d := by
  by_cases hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ c
  · rw [ite_pos_inst _ hon]
    unfold tailHybWorld
    exact ite_pos_inst _ (Or.inr ⟨ρ, by simp, hon.1⟩)
  · rw [ite_neg_inst _ hon]
    unfold tailHybWorld
    by_cases hd : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c
    · have hd' : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c := by
        rcases hd with h0 | ⟨ρ', hρ', hk⟩
        · exact Or.inl h0
        · exact Or.inr ⟨ρ', by simp [hρ'], hk⟩
      rw [ite_pos_inst _ hd, ite_pos_inst _ hd']
    · have hd' : ¬ tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r ||
        r == ρ) c := by
        rintro (h0 | ⟨ρ', hρ', hk⟩)
        · exact hd (Or.inl h0)
        · by_cases he : ρ' = ρ
          · exact hon ⟨he ▸ hk, hd⟩
          · refine hd (Or.inr ⟨ρ', ?_, hk⟩)
            simpa [he] using hρ'
      rw [ite_neg_inst _ hd, ite_neg_inst _ hd']

/-- **The world the hybrid with the role `ρ` handled shows in its game from a uniform
keystream** reads neither the keystream nor the relay's keys. -/
theorem tailFrontViewS_done (dn : Role → Bool) (ρ : Role) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (U :
        KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r
        == ρ) x U u
      = tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r ==
          ρ) x.2.2.c x.2.2.o.1 x.2.2.o.2 := by
  unfold tailFrontViewS tailFrontViewU
  exact ite_neg_inst _ (tailFrontOn_done nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      x.2.2.c)

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
