/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUSender
import Cryptlib.Protocols.Sphinx.KEMSphinxSTI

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

/-! # STI↔ for NIKE Sphinx

World 0 shows the layer of the adversary's onion at forward position `pos`; world 1 shows the
first layer of an onion with the same message over the rest of the forward path and the
backward path up to its honest relay. As for KEM Sphinx, the two are compared through a world
in the middle: the first layer over the rest of the forward path, around the payload of the
adversary's onion. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The first layer of an onion over the rest of the forward path, with the forward draw `d`,
around the payload of the adversary's onion. The honest backward relay answers nothing to the
reply's layer, as in world 0. -/
def tailMidWorld {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike geom) : Protocols.RSOR.World 𝒮 where
  onion :=
    (match RSOR.layer nike cipher macS kdfS streamS geom
        (RSOR.path nike (c.req.fwd.drop c.pos) [.recipient c.req.receiver]) d
        (RSOR.body nike macS kdfS streamS geom c.req r) 0 with
    | .ok pkt => split geom pkt
    | .error _ => (default : Onion geom))
  patch := (Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back).patch

/-- **The world in the middle of STI↔**: `tailMidWorld` with its draws. The payload still
carries the SURB over the whole backward path. -/
def tailMid {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  let d ← $ᵗ (RSOR.Draw nike geom)
  return tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d

/-- **STI↔ for NIKE Sphinx through the world in the middle.** The advantage is at most the
advantage in telling the middle world from world 1 (the honest relay on the backward path) and
the advantage in telling world 0 from the middle world (the relay before the shown layer). -/
theorem tailIndistinguishable_le_mid (names : Role → Name) (A :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).Adversary) :
    ((Protocols.RSOR.tailIndistinguishable (S := 𝒮)).advantage names A).toReal
      ≤ ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom
              hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
              𝒮)).world c true) (Protocols.RSOR.tailPair.ofTail A))).toReal
        + ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
            𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
            hmactag h16 c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
              𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom
              hvalid hmactag h16 c) (Protocols.RSOR.tailPair.ofTail A))).toReal := by
  exact Protocols.RSOR.tailPair_advantage_le (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
      𝒮)).world c true) names
    (Protocols.RSOR.tailPair.ofTail A)

/-! ## The second half: the honest relay on the backward path -/

/-- The request of the middle world: the adversary's, over the rest of the forward path. -/
def midReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (q : RSOR.Request nike geom) × Fin q.back.hops.length :=
  ⟨{ c.req with fwd := c.req.fwd.drop c.pos, fwd_ne := c.req.fwd.drop_ne c.pos.isLt }, c.back⟩

/-- The request of world 1: over the rest of the forward path, and the backward path up to
its honest relay. -/
def cutReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (q : RSOR.Request nike geom) × Fin q.back.hops.length :=
  ⟨{ c.req with fwd := c.req.fwd.drop c.pos, back := c.req.back.take (c.back + 1),
                fwd_ne := c.req.fwd.drop_ne c.pos.isLt },
    ⟨c.back, lt_of_lt_of_eq (lt_min (Nat.lt_succ_self _) c.back.isLt)
      List.length_take.symm⟩⟩

/-- The first layer of a request's onion, with the honest backward relay answering nothing to
the reply's layer at its position. -/
def backWorldOf (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r : RSOR.Randomness nike geom) :
    Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.tailWorld (S := 𝒮) (Q c).1 r (Q c).1.first (Q c).2

/-- That world with its draw. -/
def backWorld (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) : ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  return backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q c r

/-- World 1 of STI↔ is that world for the cut request. -/
theorem tailWorld_true {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true
      = backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
          kdfS streamS geom hvalid hmactag h16) c := by
  unfold Protocols.RSOR.tailIndistinguishable backWorld backWorldOf
  simp only [ite_true]
  rfl

set_option maxHeartbeats 2000000 in
/-- The world in the middle is that world for the request over the rest of the forward path,
after renaming the forward draw. -/
theorem tailMid_evalDistEq {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) :
    tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c =ᵈ backWorld nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c := by
  have hid : Function.Bijective (Function.uncurry fun (a : RSOR.Draw nike geom)
      (b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16) =>
      ((a, b) : RSOR.Randomness nike geom)) := Function.bijective_id
  have hpt : ∀ (a d : RSOR.Draw nike geom)
      (b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16),
      tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (a, b) d = backWorldOf
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c (d, b) :=
    fun _ _ _ => rfl
  unfold tailMid backWorld
  refine EvalDistEq.trans (KEMSphinx.evalDistEq_pair_of_bijective hid fun r =>
    $ᵗ (RSOR.Draw nike geom) >>= fun d =>
      (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d) : ProbComp
          _)).symm ?_
  simp only [hpt]
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact KEMSphinx.evalDistEq_pair_of_bijective hid fun r =>
    (pure (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) c r) : ProbComp _)

/-- **The second half of STI↔ is the game of the two requests' worlds**: the middle world is
the world of the request with the whole backward path, world 1 that of the request with the
backward path cut at its honest relay. -/
theorem tailSecond_advantage_eq (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).advantage names A).toReal
      = ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)).advantage names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A)).toReal := by
  have h := Protocols.RSOR.tailPair_play_congr (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
      hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
      (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)
    (fun c => tailMid_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 c)
    (fun c => Eq.mpr (congrArg (· =ᵈ _) (tailWorld_true nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c)) EvalDistEq.rfl) names A
  exact (Protocols.RSOR.Property.advantage_toReal
      (P := Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)) names A).trans
    ((congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
      ((h true).prEvent_eq (fun b => b = true)) ((h false).prEvent_eq (fun b => b = true))).trans
    (Protocols.RSOR.Property.advantage_toReal (P := Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) names
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) A)).symm)

/-! ### The key game at the honest backward relay -/

/-- The path whose keys the key game replaces for the second half, and the honest backward
relay's place on it: the request's backward path, and the relay's position. -/
def tailBackPlace (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) : Array PathHop × ℕ :=
  (RSOR.path nike (Q ch.c).1.back [], (Q ch.c).2)

/-- **The world of a request around the honest backward relay's keys.** They enter through
the header of the reply's first layer, which the payload carries, and through the header that
the relay answers nothing to. -/
def tailBackView (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (a : ByteArray) (ks : List HopKeys) :
    Protocols.RSOR.World 𝒮 where
  onion := backOnionOfKeys nike cipher macS kdfS streamS geom (Q ch.c).1 o (Nat.zero_lt_of_lt (Q
      ch.c).2.isLt) a ks
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = (backLayerOfKeys nike cipher macS streamS geom (Q ch.c).2 (Q ch.c).1
            o a
            ks).1
        then pure none
        else pure out }

set_option maxHeartbeats 2000000 in
/-- **On the sender's own keys, the view is the world**, from the randomness with the secret
of the backward path replaced, when the reply's packet builds. -/
theorem tailBackView_real (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon
    → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key
    nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (d : Vector UInt8 nike.privateKeySize)
    (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (Q ch.c).1.back
        [.surbReply o.2.2.2]) (relayKey ((Q ch.c).2 + 1) o d).2.1 (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0) :
    tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply o.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q
            ch.c).1.back [.surbReply o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]).size)
      = backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q ch.c (relayKey ((Q
          ch.c).2 + 1) o d) := by
  have hfst : ∀ e : Except String ByteArray,
      (match e with
        | .ok pkt => split geom pkt
        | .error _ => (default : Onion geom)).1
      = match e with
        | .ok pkt => (split geom pkt).1
        | .error _ => (default : Onion geom).1 := fun e => by
    cases e <;> rfl
  have honion := backOnionOfKeys_real nike cipher macS kdfS streamS geom hvalid hmactag (Q ch.c).1
      o d (Q ch.c).2
    (Nat.zero_lt_of_lt (Q ch.c).2.isLt) x0 hx0
  have hhdr : (backLayerOfKeys nike cipher macS streamS geom (Q ch.c).2 (Q ch.c).1 o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply o.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q
            ch.c).1.back [.surbReply o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]).size)).1
      = (RSOR.formBack nike cipher macS kdfS streamS geom (Q ch.c).1 (relayKey ((Q ch.c).2 + 1) o
          d) (Q ch.c).1.msg (Q ch.c).2).1 := by
    rw [backLayerOfKeys_real nike cipher macS kdfS streamS geom (Q ch.c).2 (Q ch.c).1 o d (Q
        ch.c).2 x0
      (by rw [RSOR.path_size]; exact le_of_lt (Q ch.c).2.isLt) hx0]
    refine (hfst _).trans ?_
    exact (formBack_hdr nike cipher macS kdfS streamS geom hvalid hmactag h16 (Q ch.c).1 (relayKey
        ((Q ch.c).2 + 1) o d) (Q ch.c).1.msg (Q ch.c).2 x0 hx0).symm
  unfold tailBackView backWorldOf Protocols.RSOR.tailWorld
  rw [honion, hhdr]
  rfl

/-- The draws of the second half that the exact step does not cover: the reply's packet
cannot be built. -/
def tailBackBad (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) : Prop :=
  ¬ ∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (Q D.c).1.back [.surbReply
      D.o.2.2.2]) (relayKey ((Q D.c).2 + 1) D.o D.d).2.1 (⟨Array.replicate
      geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0

set_option maxHeartbeats 1000000 in
/-- **A world of the second half as its draws**, with the secret of the backward path drawn
apart, and then the adversary's guess against the honest relays. The key pair drawn first is
the honest backward relay's. -/
theorem tailBack_play_evalDistEq (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (b :
    Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).world c b = backWorld nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).Adversary) :
    Protocols.RSOR.Property.play names A b
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names _ ($ᵗ (RSOR.Randomness nike geom)) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .back names D.k.1 D.keys)
            (fun h => if h = .back then D.k.2 else (D.keys h).2)
            (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q D.c (relayKey ((Q
                D.c).2 + 1) D.o D.d)).patch)
          (A.guess D.st (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q D.c
              (relayKey ((Q D.c).2 + 1) D.o D.d)).onion)).run'
            D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names A b).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (hw out.1.1)).trans ?_
  unfold backWorld
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  exact evalDistEq_relayKey nike geom ((Q out.1.1).2 + 1) fun r =>
    (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
        .back names k.1 (keysOf nike .back k₁ k₂)) (fun h => if h = .back then k.2 else ((keysOf
        nike .back k₁ k₂) h).2) (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        Q out.1.1 r).patch)
      (A.guess out.1.2 (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q out.1.1
          r).onion)).run' out.2

set_option maxHeartbeats 4000000 in
/-- **A world of the second half is the key game's real world, off the bad draws.** -/
theorem tailBack_sub_keyGame_le (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (b :
    Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).world c b = backWorld nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q c)
    (hrel : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon), (Q
        c).1.back.hops[(Q c).2] = hon .back)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A b}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
          {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16) c)) .back names
          (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
              (RSOR.Randomness nike geom)) (tailBackView nike cipher macS kdfS streamS geom hvalid
              hmactag h16 Q names) A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[tailBackBad nike cipher
        macS kdfS streamS geom hvalid hmactag h16 Q
        D]).toReal := by
  have e1 := (tailBack_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 Q b hw
      names A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .back
      names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _
    ($ᵗ (RSOR.Randomness nike geom)) (tailBackView nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (tailBackBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨x0, hx0⟩ := Classical.not_not.mp hD
  have hlast : ((Q D.c).2 : ℕ) < (Q D.c).1.back.hops.length := (Q D.c).2.isLt
  have hkey : ((Q D.c).1.back.hops[((Q D.c).2 : ℕ)]'hlast).key = D.k.1 := by
    have h1 : (Q D.c).1.back.hops[((Q D.c).2 : ℕ)]'hlast = honAt nike cipher macS kdfS streamS geom
        hvalid hmactag h16 .back names D.k.1 D.keys .back :=
      hrel D.c
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (Q D.c).1.back ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (Q D.c).1.back []) (Q D.c).2
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
      D.c).1.back []) (RSOR.path nike (Q D.c).1.back []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
          D.c).1.back [.surbReply D.o.2.2.2]) (RSOR.path nike (Q D.c).1.back [.surbReply
          D.o.2.2.2]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
        D.c).1.back [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (Q D.c).1.back [] i hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (Q D.c).1.back
            [.surbReply D.o.2.2.2] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (Q D.c).1.back [.surbReply D.o.2.2.2])) (RSOR.path_size nike (Q D.c).1.back
          [.surbReply D.o.2.2.2]).symm))
  have hpl : tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨D.keys,
      D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names D.k.1) = ((RSOR.path nike (Q
      D.c).1.back []), ((Q D.c).2 : ℕ)) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [tailBackView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨D.keys,
      D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names D.k.1) D.o D.d x0 hx0]

/-- The adversary on the key game for a world of the second half. -/
abbrev tailBackAdv (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) (A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom))
    (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A

/-- **The second half of STI↔ with the honest backward relay's keys replaced.** The advantage
is at most the chance that the reply's packet does not build for either request, the advantage
of each world's adversary in the key game, and the distance between the two key games with the
relay's keys replaced. -/
theorem tailBack_le_keyGame (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[tailBackBad
          nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[tailBackBad nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + |(Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) names A) false)}[x = true]).toReal
          - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names A) false)}[x = true]).toReal| := by
  refine (Protocols.RSOR.Property.advantage_toReal (P := (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c))) names A).le.trans ?_
  refine (abs_sub_le_five _ _ (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) false)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) false)}[x = true]).toReal).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tailBack_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) true (fun _ => rfl)
      (fun c => (List.getElem_take (xs := c.req.back.hops)).trans c.backRelay) names A)
    (tailBack_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) false (fun _ => rfl) (fun c =>
        c.backRelay)
      names A))
    (le_of_eq rfl)) (le_of_eq rfl)) le_rfl

/-! ### The MAC step at the honest backward relay -/

/-- The honest backward relay's place is on the path whose keys are replaced. -/
theorem tailBackPos_lt (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon →
    (q : RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {Oth : Type} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        Oth A) :
    drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D
      < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          D).size := by
  have h : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) D).size
      = (Q D.c).1.back.hops.length := by
    unfold drawHops
    simp only [Array.size_modify]
    exact RSOR.path_size nike _ _
  exact lt_of_lt_of_eq (Q D.c).2.isLt h.symm

/-- `tailBackView`, with the tag of hop `j` of the backward path given. -/
def tailBackViewTAt (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (a : ByteArray) (ks : List HopKeys)
    (j : ℕ) (tag : ByteArray) : Protocols.RSOR.World 𝒮 where
  onion := backOnionOfTag nike cipher macS kdfS streamS geom (Q ch.c).1 o (Nat.zero_lt_of_lt (Q
      ch.c).2.isLt) a ks j tag
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = (backLayerOfTag nike cipher macS streamS geom (Q ch.c).2 (Q ch.c).1 o
            a
            ks j tag).1
        then pure none
        else pure out }

/-- **A world of the second half uses the replaced hop's MAC key for one tag only.** -/
theorem tailBackView_tag (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon →
    (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key
    nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (a : ByteArray) (c : nike.PrivateKey)
    (hops : Array PathHop) (j : ℕ) (x : Rest) (km : Vector UInt8 32) (n : ℕ) (hj : j < n)
    (hjp : j < (RSOR.path nike (Q ch.c).1.back [.surbReply o.2.2.2]).size) :
    tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o a (hopKeysWith
        nike kdfS c hops j (restKeys x km) n)
      = tailBackViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o a
          (hopKeysWith nike kdfS c hops j (restKeys x default) n) j
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km)
          (backMsg nike macS streamS geom (Q ch.c).1 o a (hopKeysWith nike kdfS c hops j (restKeys
              x default) n) j))) := by
  unfold tailBackView tailBackViewTAt
  rw [backOnionOfKeys_tag nike cipher macS kdfS streamS geom (Q ch.c).1 o _ a c hops j x km n hj
      hjp,
    backLayerOfKeys_tag nike cipher macS kdfS streamS geom (Q ch.c).2 (Q ch.c).1 o a c hops j x km
        n hj hjp]

/-- The bytes of the reply's packet that the honest backward relay's tag covers. -/
def tailBackM (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : ByteArray :=
  backMsg nike macS streamS geom (Q x.2.c).1 x.2.o (groupElem nike (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) x.2)

/-- A world of the second half, from the honest backward relay's tag. -/
def tailBackViewT (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
    (tag : Vector UInt8 macS.tagSize) : Protocols.RSOR.World 𝒮 :=
  tailBackViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨x.2.keys, x.2.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.k.1) x.2.o (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names x.2) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) x default).toArray 0) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) x default) (drawPos nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) x.2) (Util.Bytes.ofVector tag)

/-- **A world of the second half with the relay's keys replaced, from the relay's tag.** -/
theorem tailBackView_draw_tag (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge
    hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) (tailBackView
        nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) x km
      = tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x (macS.mac
          (Util.Bytes.ofVector km) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
          Q x)) := by
  unfold drawView tailBackViewT tailBackM
  exact tailBackView_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨x.2.keys,
      x.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x.2.k.1) x.2.o _ (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x.2)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) x.2) (drawPos
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) x.2) x.1 km _
    (tailBackPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x.2)
    (lt_of_lt_of_eq (Q x.2.c).2.isLt (RSOR.path_size nike _ _).symm)

/-- **The MAC step for a world of the second half.** With the honest backward relay's keys
replaced, the relay may answer the element of its place under one header only, up to a MAC
forgery and the chance that the bytes under its tag do not have a header's length. -/
theorem tailBack_keyGame_sub_macOnly_le (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length))
    (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 Q names A)
        false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom))
          (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackM
              nike cipher macS kdfS streamS geom hvalid hmactag h16 Q))}[b = true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
            (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 Q)
        (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 Q)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[¬
          (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).size = (2 +
              nike.publicKeySize + geom.routingInfoLength)]).toReal
      := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) _ _
    (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackM nike
        cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackViewT nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q)
    (fun x => (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).size = (2 +
        nike.publicKeySize + geom.routingInfoLength))
    (fun x hg => hg) (fun x km _ => ?_)
  exact tailBackView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x km

/-! ### The payload cipher step at the honest backward relay -/

/-- The hops' keys with and without the honest backward relay's payload key differ in that key
only. -/
theorem tailBackPay_keys (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon →
    (q : RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {Oth : Type} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        Oth A) (kp : Vector UInt8 48) :
    (∀ m : ℕ, ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x kp) default)[m]?).map (fun k : HopKeys => (k.headerMAC,
        k.headerEncryption, k.headerEncryptionIV, k.blindingFactor)) = ((drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x default) default)[m]?).map (fun k : HopKeys => (k.headerMAC,
        k.headerEncryption, k.headerEncryptionIV, k.blindingFactor)))
      ∧ (∀ i, i ≠ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) x.2.2.2.2) → (drawKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names x kp) default).toArray[i]! = (drawKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names x default) default).toArray[i]!)
      ∧ (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names x kp) default).toArray[(drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          x.2.2.2.2)]! = { (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names x default) default).toArray[(drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          x.2.2.2.2)]! with
        payloadEncryption := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names x kp) default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) x.2.2.2.2)]!).payloadEncryption } :=
            by
  unfold drawKeys
  exact hopKeysWith_payKey nike kdfS _ _ _ (restKeys (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x kp).1 default)
    (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x default).1 default) rfl _ (tailBackPos_lt nike cipher macS
        kdfS streamS geom hvalid hmactag h16 Q x.2.2.2.2)

/-- **A world of the second half does not read the honest backward relay's payload key.** -/
theorem tailBackViewTAt_congr (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge
    hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk :
    RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (a : ByteArray) (K K' : List HopKeys)
    (j : ℕ) (tag : ByteArray)
    (hK : ∀ m : ℕ, (K[m]?).map (fun k : HopKeys => (k.headerMAC, k.headerEncryption,
        k.headerEncryptionIV, k.blindingFactor)) = (K'[m]?).map (fun k : HopKeys => (k.headerMAC,
        k.headerEncryption, k.headerEncryptionIV, k.blindingFactor)))
    (hl : (Q ch.c).1.back.hops.length ≤ K.length) (hl' : (Q ch.c).1.back.hops.length ≤ K'.length)
    (ha : a.size = nike.publicKeySize) (ht : tag.size = macLength) :
    tailBackViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o a K j tag =
        tailBackViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o a K' j
        tag := by
  have hb : 0 < (Q ch.c).1.back.hops.length := Nat.zero_lt_of_lt (Q ch.c).2.isLt
  have hkl : ((Q ch.c).2 : ℕ) ≤ (Q ch.c).1.back.hops.length := le_of_lt (Q ch.c).2.isLt
  unfold tailBackViewTAt
  rw [backOnionOfTag_congr nike cipher macS kdfS streamS geom hvalid hmactag (Q ch.c).1 o hb a K K'
      j tag hK ha ht,
    backLayerOfTag_fst_congr nike cipher macS streamS geom hvalid hmactag h16 (Q ch.c).2 (Q
        ch.c).1 o a K K' j tag hK (hkl.trans hl)
      (hkl.trans hl') hb ha ht]

/-- The block the sender encrypts under the honest backward relay's payload key: none. -/
def tailBackPlain (_Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (_ : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) :=
  default

/-- A world of the second half from the encrypted block, which it does not use. -/
def tailBackViewE (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) (_ : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) : Protocols.RSOR.World 𝒮 :=
  tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x default) (macS.mac
      (Util.Bytes.ofVector x.2.1) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
      Q (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names x default)))

/-- The draws of the second half on which the payload game is exact: the bytes under the
honest backward relay's tag have a header's length and carry the element that reaches it. -/
def tailBackGoodP (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) : Prop :=
  (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x default)).size = (2 +
      nike.publicKeySize + geom.routingInfoLength) ∧
    (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names x default)).extract 2 (2 +
        nike.publicKeySize)
      = drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          x.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- **The payload cipher step for a world of the second half.** After its MAC step, the game
differs from its payload game with an ideal cipher by a one-query advantage against the
payload cipher and the chance of a draw that is not good. -/
theorem tailBack_macOnly_sub_pay_le (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length))
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)).Adversary) :
    |(Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom))
        (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackM
            nike cipher macS kdfS streamS geom hvalid hmactag h16 Q))}[b = true]).toReal
      - (Pr{let b ← ((propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher
          macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackPlain nike cipher macS kdfS streamS
          geom hvalid hmactag h16 Q) (tailBackViewE nike cipher macS kdfS streamS geom hvalid
          hmactag h16 Q)).exp cipher false)}[b = true]).toReal|
    ≤ (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[¬
        tailBackGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16 Q z.2]).toReal
      + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
          (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid
          hmactag h16 Q) (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q)
          (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 Q)).adv
          true)}[b = true]).toReal
        - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
            names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS
            geom hvalid hmactag h16 Q) (tailBackPlain nike cipher macS kdfS streamS geom hvalid
            hmactag h16 Q) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16
            Q)).adv
            false)}[b = true]).toReal| := by
  have hMkp : ∀ (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) (kp : Vector UInt8 48),
      tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names x kp) = tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names x default) := fun x kp => by
    obtain ⟨hG, -, -⟩ := tailBackPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x
        kp
    unfold tailBackM
    exact backMsg_congr nike macS streamS geom _ _ _ _ _ _ hG
  refine macOnly_sub_propPay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) _ _
    (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackM nike
        cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackPlain nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q)
    (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackGoodP nike
        cipher macS kdfS streamS geom hvalid hmactag h16 Q) (fun D => tailBackPos_lt nike cipher
        macS kdfS streamS geom hvalid hmactag h16 Q D)
    (fun x hg => hg.1) (fun x hg => hg.2) (fun x kp _ => hMkp x kp) (fun x kp _ => ?_)
  obtain ⟨hG, -, -⟩ := tailBackPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x kp
  have hl : ∀ kp : Vector UInt8 48, (Q x.2.2.2.2.c).1.back.hops.length ≤ (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x kp) default).length :=
    fun kp => by
      have hh : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) x.2.2.2.2).size
          = (Q x.2.2.2.2.c).1.back.hops.length := by
        unfold drawHops
        simp only [Array.size_modify]
        exact RSOR.path_size nike _ _
      unfold drawKeys
      rw [hopKeysWith_length]
      exact hh.ge
  rw [tailBackView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x kp) x.2.1, hMkp x kp]
  unfold tailBackViewE tailBackViewT
  exact tailBackViewTAt_congr nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names _ _ _ _
      _ _ _ hG (hl kp) (hl default)
    (Util.Bytes.size_ofVector _) ((Util.Bytes.size_ofVector _).trans hmactag)

/-! ### The keystream step at the honest backward relay -/

/-- The bytes of the reply's packet under the honest backward relay's tag, from the relay's
header keystream. -/
def tailBackMS (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) (U : KEMSphinx.Keystream geom) : ByteArray :=
  hdrMsg geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) x.2.2) (Util.Bytes.ofVector U)) (keysTag macS (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default) default).toArray) (blindElem nike (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default) default).toArray)
    (RSOR.filler nike geom (RSOR.path nike (Q x.2.2.c).1.back [.surbReply x.2.2.o.2.2.2])
        x.2.2.o.2.1) (RSOR.path nike (Q x.2.2.c).1.back [.surbReply x.2.2.o.2.2.2]) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) x.2.2)

/-- The sender encrypts no block under the honest backward relay's payload key. -/
def tailBackPlainS (_Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (_ : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) (_ : KEMSphinx.Keystream geom) : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) :=
  default

/-- **A world of the second half, from the honest backward relay's header keystream**: the
first layer around the reply block's header, and the relay answering nothing to the header of
the reply's layer at its position, both in closed form. -/
def tailBackViewS (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) (U : KEMSphinx.Keystream geom) (_ : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) :
    Protocols.RSOR.World 𝒮 where
  onion := backOnionOfHdr nike cipher macS kdfS streamS geom (Q x.2.2.c).1 x.2.2.o
      (Nat.zero_lt_of_lt (Q x.2.2.c).2.isLt)
    (backHdrBytes nike geom (Q x.2.2.c).1 x.2.2.o (Function.update (keysKs geom streamS (drawKeys
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x) default) default).toArray) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 Q names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x) default) default).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac
        (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
        Q x U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x) default) default).toArray 0) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x) default) default).toArray))
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = backHdrFn nike geom (Q x.2.2.c).1 x.2.2.o (Function.update (keysKs
            geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default)
            default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) x.2.2) (Util.Bytes.ofVector U))
            (Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default)
            default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) x.2.2) fun _ => (Util.Bytes.ofVector
            (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 Q x U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default) default).toArray
            0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default)
            default).toArray) (Q x.2.2.c).2
        then pure none
        else pure out }

set_option maxHeartbeats 4000000 in
/-- **A world of the second half: the payload game with the ideal cipher reads the honest
backward relay's header key and IV through its keystream only.** -/
theorem tailBackPay_ideal_eq (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge
    hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) (A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary)
    (iv : Vector UInt8 16) (km he seed : Vector UInt8 32)
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    propPayIdealRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
        (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q)
        (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackViewE nike
            cipher macS kdfS streamS geom hvalid hmactag h16 Q) ((iv, km, he, seed, D) : PropPayX
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (RSOR.Randomness nike geom) A) u v
      = (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A
          (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackPlainS nike
          cipher macS kdfS streamS geom hvalid hmactag h16 Q)
          (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q)) ((km, seed, D) :
              PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike
              geom) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u v := by
  have hposD := tailBackPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 Q D
  have hall : (∀ i, i ≠ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) D) → (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray[i]! =
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)) default) default).toArray[i]!)
      ∧ (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray[(drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)]!
          = { (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray[(drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)]!
          with
        headerEncryption := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom)
            A) default) default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) D)]!).headerEncryption
        headerEncryptionIV := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom)
            A) default) default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) D)]!).headerEncryptionIV }
      ∧ keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray = Function.update (keysKs
          geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
            names) D) (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom)
            A) default) default).toArray (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) D))
      ∧ keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray = keysTag macS (drawKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray
      ∧ ∀ a, blindElem nike a (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray = blindElem nike a
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray := by
    unfold drawKeys
    exact hopKeysWith_streamKey nike macS kdfS streamS geom _ _ _ (restKeys (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
        default).1 default)
      (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default).1 default) rfl _ hposD
  obtain ⟨hne, hK, hks, htg, hge⟩ := hall
  have hU : Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) =
      streamS.keystream (Util.Bytes.ofVector he)
      (Util.Bytes.ofVector iv) (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    Util.Bytes.ofVector_toVecN _ (streamS.keystream_size _ _ _)
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default)
      default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) D)]! = restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default).1 default := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _ hposD)
  have hKS : keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) D) = Util.Bytes.ofVector
      ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) := by
    unfold keysKs
    rw [hKj]
    exact hU.symm
  have hb : 0 < (Q D.c).1.back.hops.length := Nat.zero_lt_of_lt (Q D.c).2.isLt
  have hA : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray 0) =
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)) default) default).toArray 0) :=
      rfl
  have hM : tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default)
      = tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q ((km, seed, D) :
      PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
      ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) :=
    (show backMsg nike macS streamS geom (Q D.c).1 D.o (groupElem nike (drawKey nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
        = hdrMsg geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (RSOR.Randomness nike geom) A)) default) default).toArray) (drawPos nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
            names) D) (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))
          (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
              macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
              {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (RSOR.Randomness nike geom) A)) default) default).toArray) (blindElem
              nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
              names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike
              geom) A)) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
              macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
              {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (RSOR.Randomness nike geom) A)) default) default).toArray)
          (RSOR.filler nike geom (RSOR.path nike (Q D.c).1.back [.surbReply D.o.2.2.2]) D.o.2.1)
              (RSOR.path nike (Q D.c).1.back [.surbReply D.o.2.2.2]) (drawPos nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
              names) D) from by
      unfold backMsg
      rw [hks, hKS, htg, hge (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray 0), hA])
  have hplain : tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) = tailBackPlainS nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q ((km, seed, D) : PropStrX nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) ((KEMSphinx.keystreamPRG streamS
      geom).gen (he, iv)) := rfl
  have ha : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray 0).size
      = nike.publicKeySize := Util.Bytes.size_ofVector _
  have ht : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (tailBackM nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q (propPayRest nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default)))).size = macLength :=
      (Util.Bytes.size_ofVector _).trans hmactag
  have hlK : (Q D.c).1.back.hops.length ≤ (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).length := by
    have hh : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) D).size = (Q D.c).1.back.hops.length := by
      unfold drawHops
      simp only [Array.size_modify]
      exact RSOR.path_size nike _ _
    unfold drawKeys
    rw [hopKeysWith_length]
    exact hh.ge
  have h1 : backHdrOfTag nike cipher macS streamS geom (Q D.c).1 D.o (groupElem nike (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray 0)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) D) (Util.Bytes.ofVector (macS.mac
      (Util.Bytes.ofVector km) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
      (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
      default))))
      = backHdrBytes nike geom (Q D.c).1 D.o (Function.update (keysKs geom streamS (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
          (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))
          (Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
          fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (tailBackMS nike cipher
          macS kdfS streamS geom hvalid hmactag h16 Q ((km, seed, D) : PropStrX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he,
          iv)))))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray 0) (drawKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) :=
    (backHdrOfTag_eq nike cipher macS streamS geom hvalid hmactag (Q D.c).1 D.o (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
        default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (tailBackM nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q (propPayRest nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default))))
      hb ha ht).trans (by rw [hks, hKS, htg, hge (groupElem nike (drawKey nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default) default).toArray 0), hM, hA])
  have h2 : (backLayerOfTag nike cipher macS streamS geom (Q D.c).2 (Q D.c).1 D.o (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default).toArray 0)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) D) (Util.Bytes.ofVector (macS.mac
      (Util.Bytes.ofVector km) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
      (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A)
      default))))).1
      = backHdrFn nike geom (Q D.c).1 D.o (Function.update (keysKs geom streamS (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
          (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))
          (Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
          fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (tailBackMS nike cipher
          macS kdfS streamS geom hvalid hmactag h16 Q ((km, seed, D) : PropStrX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he,
          iv)))))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
          hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray 0) (drawKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A)) default) default).toArray) (Q D.c).2 :=
    (backLayerOfTag_fst nike cipher macS streamS geom hvalid hmactag h16 (Q D.c).2 (Q D.c).1 D.o
        (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
          {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) D)
          (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (tailBackM nike cipher macS kdfS
          streamS geom hvalid hmactag h16 Q (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) : PropPayX nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (RSOR.Randomness nike geom) A) default)))) (Q D.c).2.isLt ((le_of_lt (Q
          D.c).2.isLt).trans hlK) ha ht).trans (by
        rw [hks, hKS, htg, hge (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names D) (drawKeys nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q
            names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names ((iv, km, he, seed, D) :
            PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (RSOR.Randomness nike geom) A) default) default).toArray 0), hM, hA])
  have hview : tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 Q ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) u = tailBackViewS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 Q ((km, seed, D) : PropStrX nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) ((KEMSphinx.keystreamPRG streamS
      geom).gen (he, iv)) u :=
    congrArg₂ (fun (hd : ByteArray) (ls : Vector UInt8 geom.headerLength) =>
      ({ onion := backOnionOfHdr nike cipher macS kdfS streamS geom (Q D.c).1 D.o hb hd
         patch := { proc := fun (h : Role) (o' : Onion geom) out =>
           if h = .back ∧ o'.1 = ls then pure none else pure out } } :
        Protocols.RSOR.World 𝒮)) h1 h2
  exact propPayIdealRun_eq_strRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS
      geom hvalid hmactag h16 Q)
    (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackViewE nike
        cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 Q) (tailBackPlainS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 Q)
    (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) iv km he seed D u v hM
        hplain hview

/-- **The keystream step for a world of the second half.** Its payload game with the ideal
cipher is the real experiment of the keystream generator, for the adversary that plays the
world from the keystream it is given. -/
theorem tailBack_pay_evalDistEq_prg (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length))
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)).Adversary) :
    (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
        (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q)
        (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackViewE nike
            cipher macS kdfS streamS geom hvalid hmactag h16 Q)).exp cipher false
      =ᵈ PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
        (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A
          (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
              (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
              backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
              macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
              macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackMS nike cipher macS
              kdfS streamS geom hvalid hmactag h16 Q) (tailBackPlainS nike cipher macS kdfS streamS
              geom hvalid hmactag h16 Q)
            (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q))) :=
  propPay_exp_false_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS
      geom hvalid hmactag h16 Q)
    (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackViewE nike
        cipher macS kdfS streamS geom hvalid hmactag h16 Q)
    (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A (tailBackMS
        nike cipher macS kdfS streamS geom hvalid hmactag h16 Q) (tailBackPlainS nike cipher macS
        kdfS streamS geom hvalid hmactag h16 Q)
      (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 Q))
    (fun iv km he seed D u v => tailBackPay_ideal_eq nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names A iv km he seed D u v)

/-! ### The second half, down to a uniform keystream -/

set_option maxHeartbeats 4000000 in
/-- **The second half of STI↔, down to a uniform keystream at the honest backward relay.** The
advantage in telling the world of the request with the whole backward path from that of the
request with the path cut at the relay is at most, for each of the two: the chance that the
reply's packet does not build; the advantage of its adversary in the key game; a forgery
against the MAC and the chance that the bytes under the relay's tag do not have a header's
length; the chance of a draw on which the payload game is not exact and a one-query advantage
against the payload cipher; the advantage of its adversary against the keystream generator;
and then the distance between the two games played from a uniform keystream. -/
theorem tailBack_le_stream (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[tailBackBad
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[tailBackBad nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
            nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[¬ (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
            nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
            nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[¬ (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
            nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
            nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[¬ tailBackGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16))).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16))).adv false)}[b = true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[¬ tailBackGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) A (tailBackM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16))).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) A (tailBackM nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16))).adv false)}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))))}[b = true]).toReal| := by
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
  have hk := tailBack_le_keyGame nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  have m0 := tailBack_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names A
  have m1 := tailBack_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names A
  have p0 := tailBack_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names A
  have p1 := tailBack_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names A
  rw [(tailBack_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) names A).prEvent_eq (fun b => b =
      true)]
    at p0
  rw [(tailBack_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) names A).prEvent_eq (fun b => b =
      true)]
    at p1
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk m0 m1 p0 p1

/-! ### The whole backward path and the path cut at the honest relay -/

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The keystream of a hop in the middle of one path that matches its keystream as the last
hop of another**: its head shifted by the difference of what the two mask. What the hop masks
on the path that goes on reads its keystream through the tail only. -/
def midShiftU (kf : ℕ → ByteArray) (tg : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ) (U : ByteArray) : ByteArray :=
  xorBytes (U.extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength)) (xorBytes (lastFrag geom path' J ++ (if geom.nrHops >
      path'.size then fil' else ByteArray.empty)) (hopContent nike geom (Function.update kf J
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) ++ (U.extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) tg ge fil path J)) ++ (U.extract
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))

omit cipher macS kdfS streamS hmactag h16 in
include hvalid in
set_option maxHeartbeats 4000000 in
/-- **A header over a path that goes on, at the shifted keystream, and a header over a path
that ends at the same hop.** When the hops in front are the same, the bytes under that hop's
tag are the same, and with the same tag there so is the header of every layer up to it. -/
theorem midHdr_shift (kf kf' : ℕ → ByteArray) (tg tg' : ℕ → ByteArray → ByteArray)
    (ge ge' : ℕ → ByteArray) (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ)
    (U T : ByteArray) (hJ : J + 1 < path.size) (hJ' : J + 1 = path'.size)
    (hfront : ∀ m < J, kf m = kf' m ∧ tg m = tg' m ∧ ge m = ge' m) (hgeJ : ge J = ge' J)
    (hpath : ∀ i < J, path[i]!.commands = path'[i]!.commands ∧ path[i + 1]!.id = path'[i + 1]!.id)
    (hcmd : path[J]!.commands = [])
    (hB : pathBuilds geom path path.size) (hB' : pathBuilds geom path' 1)
    (hn : path.size ≤ geom.nrHops)
    (hfill : fil.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hfill' : fil'.size = (geom.nrHops - path'.size) * geom.perHopRoutingInfoLength)
    (hkf : ∀ k, (kf k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hkf' : ∀ k,
        (kf' k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hU : U.size =
        (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htg : ∀ i m, (tg i m).size = macLength) (htg' : ∀ i m, (tg' i m).size = macLength)
    (hT : T.size = macLength) (hge : ∀ k, (ge k).size = nike.publicKeySize) :
    hdrMsg geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path' J U))
        (Function.update tg J fun _ => T) ge fil path J = hdrMsg geom (Function.update kf' J U)
        (Function.update tg' J fun _ => T) ge' fil' path' J
      ∧ ∀ i, i ≤ J → layerHdr geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil'
          path path' J U)) (Function.update tg J fun _ => T) ge fil path i
        = layerHdr geom (Function.update kf' J U) (Function.update tg' J fun _ => T) ge' fil' path'
            i := by
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨Fb, hFb⟩ := pathBuilds_fragment geom path' hB'
  rw [show path'.size - 1 = J by omega] at hFb
  have hF' : nikeFragment geom path' ByteArray.empty J = .ok (lastFrag geom path' J) := by
    unfold lastFrag
    rw [hFb]
  have hX' : (lastFrag geom path' J ++ (if geom.nrHops > path'.size then fil' else
      ByteArray.empty)).size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) :=
    lastContent_size geom _ _ _ _ hJ' hnnh (by omega) hrouting (by omega) hfill' hF'
  have hHD : (xorBytes (U.extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J +
      1) * geom.perHopRoutingInfoLength)) (xorBytes (lastFrag geom path' J ++ (if geom.nrHops >
      path'.size then fil' else ByteArray.empty)) (hopContent nike geom (Function.update kf J
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) ++ (U.extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) tg ge fil path J))).size =
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) := by
    rw [Cryptlib.Protocols.Sphinx.Common.size_xorBytes, ByteArray.size_extract, hU]
    omega
  have hTLs : (U.extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size =
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) := by
    rw [ByteArray.size_extract, hU]
    omega
  have hSs : (midShiftU nike geom kf tg ge fil fil' path path' J U).size = (geom.routingInfoLength
      + geom.perHopRoutingInfoLength) := by
    unfold midShiftU
    rw [ByteArray.size_append, hHD, hTLs]
    omega
  have hZs : (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J +
      1) * geom.perHopRoutingInfoLength) ++ (U.extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength))).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    rw [ByteArray.size_append, KEMSphinx.zeroBytes_size, hTLs]
    omega
  have tailOf : ∀ A : ByteArray, A.size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength)
      - (J + 1) * geom.perHopRoutingInfoLength) → (A ++ (U.extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength))).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) = (U.extract ((geom.routingInfoLength
      + geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)) :=
    fun A hA => by
      have h := Util.Bytes.extract_append_right A (U.extract ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)
          (geom.routingInfoLength + geom.perHopRoutingInfoLength))
      rw [hA, hTLs, show ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
          geom.perHopRoutingInfoLength) + ((geom.routingInfoLength + geom.perHopRoutingInfoLength)
          - ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
          geom.perHopRoutingInfoLength)) = (geom.routingInfoLength + geom.perHopRoutingInfoLength)
          by omega] at h
      exact h
  have hksA : ∀ k, ((Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path' J U))
      k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = J
    · rw [hk, Function.update_self]
      exact hSs
    · rw [Function.update_of_ne hk]
      exact hkf k
  have hksZ : ∀ k, ((Function.update kf J (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) ++ (U.extract
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
      k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = J
    · rw [hk, Function.update_self]
      exact hZs
    · rw [Function.update_of_ne hk]
      exact hkf k
  have hksB : ∀ k, ((Function.update kf' J U) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = J
    · rw [hk, Function.update_self]
      exact hU
    · rw [Function.update_of_ne hk]
      exact hkf' k
  have htgA : ∀ i m, ((Function.update tg J fun _ => T) i m).size = macLength := fun i m => by
    by_cases hk : i = J
    · rw [hk, Function.update_self]
      exact hT
    · rw [Function.update_of_ne hk]
      exact htg i m
  have htgB : ∀ i m, ((Function.update tg' J fun _ => T) i m).size = macLength := fun i m => by
    by_cases hk : i = J
    · rw [hk, Function.update_self]
      exact hT
    · rw [Function.update_of_ne hk]
      exact htg' i m
  have hTrA : (nikeHdrTrace geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path
      path' J U)) (Function.update tg J fun _ => T) ge fil path (path.size - J)).isSome :=
    nikeHdrTrace_isSome_of_le geom _ _ _ _ path (path.size - J) J (by
      rw [show path.size - J + J = path.size by omega]
      exact (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path path.size).trans hB)
  have hTrB : (nikeHdrTrace geom (Function.update kf' J U) (Function.update tg' J fun _ => T) ge'
      fil' path' (path'.size - J)).isSome := by
    rw [show path'.size - J = 1 by omega]
    exact (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path' 1).trans hB'
  have hcontent : hopContent nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil'
      path path' J U)) (Function.update tg J fun _ => T) ge fil path J = (hopContent nike geom
      (Function.update kf J (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) ++ (U.extract
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) tg
      ge fil path J) :=
    (hopContent_congr nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path
        path' J U)) (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path' J U))
        (Function.update tg J fun _ => T) tg ge ge fil path J hJ
      (fun i hi => ⟨rfl, by rw [Function.update_of_ne (Nat.ne_of_gt hi)], rfl⟩) rfl).trans
    (hopContent_congr_tail nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil'
        path path' J U)) (Function.update kf J (KEMSphinx.zeroBytes ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) ++ (U.extract
        ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) tg
        ge fil path J hJ hksA hksZ
      (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi])
      (by
        rw [Function.update_self, Function.update_self]
        unfold midShiftU
        exact (tailOf _ hHD).trans (tailOf _ (KEMSphinx.zeroBytes_size _)).symm))
  have hshift : ((Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path' J U))
      J).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength)
      = xorBytes (((Function.update kf' J U) J).extract 0 ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)) (xorBytes
          (lastFrag geom path' J ++ (if geom.nrHops > path'.size then fil' else ByteArray.empty))
        (hopContent nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path
            path' J U)) (Function.update tg J fun _ => T) ge fil path J)) := by
    rw [hcontent, Function.update_self, Function.update_self]
    have h := Util.Bytes.extract_append_left (xorBytes (U.extract 0 ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)) (xorBytes
        (lastFrag geom path' J ++ (if geom.nrHops > path'.size then fil' else ByteArray.empty))
        (hopContent nike geom (Function.update kf J (KEMSphinx.zeroBytes ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) ++ (U.extract
        ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) tg
        ge fil path J)))
      (U.extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
          geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    rw [hHD] at h
    exact h
  have hM : hdrMsg geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path' J
      U)) (Function.update tg J fun _ => T) ge fil path J = hdrMsg geom (Function.update kf' J U)
      (Function.update tg' J fun _ => T) ge' fil' path' J :=
    hdrMsg_shift nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path path'
        J U)) (Function.update tg J fun _ => T) ge fil path J hJ hnnh (by omega) hrouting hn hfill
        hksA htgA
      hcmd hTrA (hge (J + 1)) (Function.update kf' J U) (Function.update tg' J fun _ => T) ge' fil'
          path' hJ' _ hF' hX' hksB hgeJ
      (fun m hm => by
        rw [Function.update_of_ne (Nat.ne_of_lt hm), Function.update_of_ne (Nat.ne_of_lt hm)]
        exact (hfront m hm).1)
      hshift
  refine ⟨hM, fun i hi => ?_⟩
  exact (layerHdr_front nike geom (Function.update kf J (midShiftU nike geom kf tg ge fil fil' path
      path' J U)) (Function.update kf' J U) (Function.update tg J fun _ => T) (Function.update tg'
      J fun _ => T) ge ge' fil fil' path path' J (by omega)
    (by omega)
    (fun i hi => ⟨by
        rw [Function.update_of_ne (Nat.ne_of_lt hi), Function.update_of_ne (Nat.ne_of_lt hi)]
        exact (hfront i hi).1, by
        rw [Function.update_of_ne (Nat.ne_of_lt hi), Function.update_of_ne (Nat.ne_of_lt hi)]
        exact (hfront i hi).2.1, (hfront i hi).2.2, (hpath i hi).1, (hpath i hi).2⟩)
    hM (by rw [Function.update_self, Function.update_self]) hTrA hTrB hnnh (by omega) hn
    (by omega) hfill hfill' htgA htgB (hge J) (hgeJ ▸ hge J)).2 i hi

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
