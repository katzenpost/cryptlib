/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUExit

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

/-! # SLU← for NIKE Sphinx: the onion the relay sends on

In world 1 of SLU← the honest relay sends on the first layer of a fresh forward onion along the
rest of the backward path. Here that onion is told apart from one built like a reply layer
(`replySwap`). The two differ in their last layer only, which is the sender's. So the game is
written around the sender's keys. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- What the challenger draws for the fresh onion, one by one. -/
theorem freshSwap_draw_bind {β : Type}
    (K : Msg geom × Name × RSOR.Randomness nike geom → ProbComp β) :
    ((Protocols.RSOR.freshSwap (S := 𝒮)).draw >>= K)
      = (do
        let msg ← $ᵗ (Msg geom)
        let rcv ← $ᵗ Name
        let r' ← $ᵗ (RSOR.Randomness nike geom)
        K (msg, rcv, r')) :=
  (bind_assoc _ _ _).trans (bind_congr fun _ => (bind_assoc _ _ _).trans
    (bind_congr fun _ => (bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)))

/-- What the challenger draws for the onion built like a reply layer, one by one. -/
theorem replySwap_draw_bind {β : Type}
    (K : RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → ProbComp β) :
    ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).draw >>= K)
      = (do
        let r' ← $ᵗ (RSOR.Randomness nike geom)
        let b ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        K (r', b)) := by
  simp only [replySwap, bind_assoc, pure_bind]

set_option maxHeartbeats 1000000 in
/-- **World 1 with the fresh onion sent on, as its draws**, with the secret of that onion's
path drawn apart, and then the adversary's guess against the honest relays. The key pair drawn
first is the sender's. -/
theorem swapFresh_play_evalDistEq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    Protocols.RSOR.Property.play names A true
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .sender names D.k.1 D.keys)
            (fun h => if h = .sender then D.k.2 else (D.keys h).2)
            (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) D.c D.o.1
              (D.o.2.1, D.o.2.2.1, setKey D.o.2.2.2 D.d)).patch)
          (A.guess D.st (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S :=
              𝒮)) D.c D.o.1
            (D.o.2.1, D.o.2.2.1, setKey D.o.2.2.2 D.d)).onion)).run' D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names A true).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (Protocols.RSOR.backwardWith_world_true (Protocols.RSOR.freshSwap (S := 𝒮))
      out.1.1)).trans ?_
  simp only [swapDraw, bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (freshSwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl) ?_
  refine EvalDistEq.trans ?_ (Eq.mpr (congrArg (· =ᵈ _) (freshSwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl).symm
  exact EvalDistEq.bind_right _ fun msg => EvalDistEq.bind_right _ fun rcv =>
    evalDistEq_setKey nike geom fun r' =>
      (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
          h16 .sender names k.1 (keysOf nike .sender k₁ k₂)) (fun h => if h = .sender then k.2 else
          ((keysOf nike .sender k₁ k₂) h).2)
          (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) out.1.1 r
              (msg, rcv, r')).patch)
        (A.guess out.1.2
          (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) out.1.1 r
              (msg, rcv, r')).onion)).run'
            out.2

set_option maxHeartbeats 1000000 in
/-- **World 1 with the onion built like a reply layer sent on, as its draws**, with the secret
of that onion's path drawn apart, and then the adversary's guess against the honest relays. -/
theorem swapReply_play_evalDistEq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    Protocols.RSOR.Property.play names A false
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .sender names D.k.1 D.keys)
            (fun h => if h = .sender then D.k.2 else (D.keys h).2)
            (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS
                geom hvalid hmactag h16) D.c D.o.1
              (setKey D.o.2.1 D.d, D.o.2.2)).patch)
          (A.guess D.st (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16) D.c D.o.1
            (setKey D.o.2.1 D.d, D.o.2.2)).onion)).run' D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names A false).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (Protocols.RSOR.backwardWith_world_true (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16) out.1.1)).trans ?_
  simp only [swapDraw, bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (replySwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl) ?_
  refine EvalDistEq.trans ?_ (Eq.mpr (congrArg (· =ᵈ _) (replySwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl).symm
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r' =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact evalDistEq_setKey nike geom fun r' =>
    $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun b =>
      (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
          h16 .sender names k.1 (keysOf nike .sender k₁ k₂)) (fun h => if h = .sender then k.2 else
          ((keysOf nike .sender k₁ k₂) h).2)
          (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) out.1.1 r (r', b)).patch)
        (A.guess out.1.2
          (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) out.1.1 r (r', b)).onion)).run' out.2

/-- The path whose keys the key game replaces for the comparison at the sender, and the
sender's place on it: the rest of the backward path, and its last hop. -/
def swapPlace (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) : Array PathHop × ℕ :=
  (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [],
    (ch.c.req.back.drop ch.c.pos).hops.length - 1)

/-- **World 1 with the fresh onion sent on, around the sender's keys.** The onion sent on and
the header the sender refuses are the first and the last layer of the replacement's onion, from
the hop keys of its path. -/
def swapFreshView (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom))
    (a : ByteArray) (ks : List HopKeys) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    (onionOfKeys nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).first
        (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a ks)
    (onionOfKeys nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).last (ch.c.swapReq
        o.2.1 o.2.2.1) o.2.2.2 a ks).1

/-- The adversary on the key game for world 1 with the fresh onion sent on. -/
abbrev swapFreshAdv (names : Role → Name) (A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.freshSwap (S := 𝒮)))
    (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A

/-- **On the sender's own keys, the view is world 1 with the fresh onion sent on**, from the
randomness with the secret of that onion's path replaced, when the onion builds. -/
theorem swapFreshView_real (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom))
    (d : Vector UInt8 nike.privateKeySize) (pkt : ByteArray)
    (h : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.swapReq o.2.1
        o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver]) (setKey o.2.2.2 d).1
      (RSOR.body nike macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) (setKey o.2.2.2 d)) 0 =
          .ok pkt) :
    swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.swapReq o.2.1
            o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver]) (RSOR.path nike
            (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
            o.2.2.1).receiver]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver])
            (RSOR.path nike (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
            o.2.2.1).receiver]).size)
      = Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) ch.c o.1
        (o.2.1, o.2.2.1, setKey o.2.2.2 d) := by
  unfold swapFreshView Protocols.RSOR.BackwardChallenge.world1Of
  rw [onionOfKeys_real nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 d
      pkt (ch.c.swapReq o.2.1 o.2.2.1).first h,
    onionOfKeys_real nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 d pkt
        (ch.c.swapReq o.2.1 o.2.2.1).last h]
  rfl

/-- A request whose backward path is the rest of the challenge's backward path: the path of the
onion built like a reply layer. -/
def swapReplyReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.BackwardChallenge hon) :
    RSOR.Request nike geom :=
  { msg := default, receiver := default, fwd := c.req.fwd, back := c.req.back.drop c.pos,
    fwd_ne := c.req.fwd_ne }

/-- **World 1 with the onion built like a reply layer sent on, around the sender's keys.** The
header sent on and the header the sender refuses are the first and the last layer's header of
a header-only packet over the rest of the backward path, from the hop keys of that path. -/
def swapReplyView (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))))
    (a : ByteArray) (ks : List HopKeys) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    ((backLayerOfKeys nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness
        nike geom) a ks).1, o.2.2)
    (backLayerOfKeys nike cipher macS streamS geom ((ch.c.req.back.drop ch.c.pos).hops.length - 1)
        (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default,
        o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) a ks).1

/-- The adversary on the key game for world 1 with the onion built like a reply layer sent
on. -/
abbrev swapReplyAdv (names : Role → Name) (A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16))
    (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A

set_option maxHeartbeats 1000000 in
/-- **On the sender's own keys, the view is world 1 with the onion built like a reply layer
sent on**, from the randomness with the secret of that onion's path replaced, when its packet
builds. -/
theorem swapReplyView_real (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))))
    (d : Vector UInt8 nike.privateKeySize) (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.req.back.drop
        ch.c.pos) [.surbReply o.2.1.2.2.2]) (d, o.2.1.1.2) (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0) :
    swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)
      = Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16) ch.c o.1 (setKey o.2.1 d, o.2.2) := by
  have h0 := backLayerOfKeys_real nike cipher macS kdfS streamS geom 0 (swapReplyReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
      RSOR.Randomness nike geom) d 0 x0
    (Nat.zero_le _) hx0
  have hL := backLayerOfKeys_real nike cipher macS kdfS streamS geom ((ch.c.req.back.drop
      ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) d 0 x0
    (by rw [RSOR.path_size]; exact Nat.sub_le _ _) hx0
  have hs : ((backLayerOfKeys nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS
      streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
      RSOR.Randomness nike geom)
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)).1, o.2.2)
      = ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of ch.c (setKey o.2.1 d,
          o.2.2)).1 := by
    refine (congrArg (fun x : Onion geom => (x.1, o.2.2)) h0).trans ?_
    unfold replySwap
    dsimp only [setKey, relayKey, swapReplyReq]
    rw [hx0]
    rfl
  have hr : (backLayerOfKeys nike cipher macS streamS geom ((ch.c.req.back.drop
      ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom)
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)).1
      = ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of ch.c (setKey o.2.1 d,
          o.2.2)).2 := by
    refine (congrArg (fun x : Onion geom => x.1) hL).trans ?_
    unfold replySwap
    dsimp only [setKey, relayKey, swapReplyReq]
    generalize RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.req.back.drop
        ch.c.pos) [.surbReply o.2.1.2.2.2]) (d, o.2.1.1.2) (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) ((ch.c.req.back.drop ch.c.pos).hops.length - 1) =
        e
    cases e <;> rfl
  unfold swapReplyView Protocols.RSOR.BackwardChallenge.world1Of
  exact congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _) hs hr

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- The last of a list's tail from a place on it is the list's last. -/
theorem getLast?_drop_of_lt {α : Type} (l : List α) (n : ℕ) (h : n < l.length) :
    (l.drop n).getLast? = l.getLast? := by
  rw [List.getLast?_drop, ite_eq_right (Nat.not_le.2 h)]

/-- The draws with the fresh onion sent on that the exact step does not cover: that onion
cannot be built. -/
def swapFreshBad {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) : Prop :=
  ¬ ∃ pkt, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.swapReq D.o.2.1
      D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]) (setKey D.o.2.2.2 D.d).1
    (RSOR.body nike macS kdfS streamS geom (D.c.swapReq D.o.2.1 D.o.2.2.1) (setKey D.o.2.2.2 D.d))
        0 = .ok pkt

set_option maxHeartbeats 4000000 in
/-- **World 1 with the fresh onion sent on is the key game's real world, off the bad
draws.** -/
theorem swapFresh_sub_keyGame_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A true}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
        A)}[swapFreshBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have e1 := (swapFresh_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _
      .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
        𝒮))) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
        A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (swapFreshBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨pkt, hpkt⟩ := Classical.not_not.mp hD
  have hne : (D.c.req.back.drop D.c.pos).hops ≠ [] := D.c.req.back.drop_ne D.c.pos.isLt
  have hlen : 0 < (D.c.req.back.drop D.c.pos).hops.length := List.length_pos_iff.2 hne
  have hlast : (D.c.req.back.drop D.c.pos).hops.length - 1 < (D.c.req.back.drop
      D.c.pos).hops.length := Nat.sub_one_lt (by omega)
  have hkey : ((D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length -
      1]'hlast).key = D.k.1 := by
    have h1 : (D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length - 1]'hlast
        = honAt nike cipher macS kdfS streamS geom hvalid hmactag h16 .sender names D.k.1 D.keys
            .sender :=
      Option.some.inj ((List.getElem?_eq_getElem hlast).symm.trans
        (List.getLast?_eq_getElem?.symm.trans
          ((getLast?_drop_of_lt _ _ D.c.pos.isLt).trans D.c.sender)))
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (D.c.req.back.drop D.c.pos) ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (D.c.req.back.drop D.c.pos) [])
      ((D.c.req.back.drop D.c.pos).hops.length - 1)
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
      (D.c.req.back.drop D.c.pos) []) (RSOR.path nike (D.c.req.back.drop D.c.pos) []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
          (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1
          D.o.2.2.1).receiver]) (RSOR.path nike (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient
          (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos) [] i
            hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos)
            [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1
            D.o.2.2.1).receiver])) (RSOR.path_size nike (D.c.req.back.drop D.c.pos)
          [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]).symm))
  have hpl : swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) = ((RSOR.path nike (D.c.req.back.drop D.c.pos) []),
      (D.c.req.back.drop D.c.pos).hops.length - 1) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [swapFreshView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) D.o D.d pkt hpkt]

/-- The draws with the onion built like a reply layer sent on that the exact step does not
cover: its packet cannot be built. -/
def swapReplyBad {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)))) A) : Prop :=
  ¬ ∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.back.drop D.c.pos)
      [.surbReply D.o.2.1.2.2.2]) (D.d, D.o.2.1.1.2) (⟨Array.replicate geom.forwardPayloadLength 0⟩
      : ByteArray) 0 = .ok x0

set_option maxHeartbeats 4000000 in
/-- **World 1 with the onion built like a reply layer sent on is the key game's real world,
off the bad draws.** -/
theorem swapReply_sub_keyGame_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A false}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16))
        A)}[swapReplyBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have e1 := (swapReply_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _
      .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) (swapReplyView nike cipher macS kdfS streamS geom
        hvalid hmactag h16 names) A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (swapReplyBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨x0, hx0⟩ := Classical.not_not.mp hD
  have hne : (D.c.req.back.drop D.c.pos).hops ≠ [] := D.c.req.back.drop_ne D.c.pos.isLt
  have hlen : 0 < (D.c.req.back.drop D.c.pos).hops.length := List.length_pos_iff.2 hne
  have hlast : (D.c.req.back.drop D.c.pos).hops.length - 1 < (D.c.req.back.drop
      D.c.pos).hops.length := Nat.sub_one_lt (by omega)
  have hkey : ((D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length -
      1]'hlast).key = D.k.1 := by
    have h1 : (D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length - 1]'hlast
        = honAt nike cipher macS kdfS streamS geom hvalid hmactag h16 .sender names D.k.1 D.keys
            .sender :=
      Option.some.inj ((List.getElem?_eq_getElem hlast).symm.trans
        (List.getLast?_eq_getElem?.symm.trans
          ((getLast?_drop_of_lt _ _ D.c.pos.isLt).trans D.c.sender)))
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (D.c.req.back.drop D.c.pos) ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (D.c.req.back.drop D.c.pos) [])
      ((D.c.req.back.drop D.c.pos).hops.length - 1)
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
      (D.c.req.back.drop D.c.pos) []) (RSOR.path nike (D.c.req.back.drop D.c.pos) []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]) (RSOR.path nike
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos) [] i
            hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos)
            [.surbReply D.o.2.1.2.2.2] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2])) (RSOR.path_size nike
                (D.c.req.back.drop D.c.pos)
          [.surbReply D.o.2.1.2.2.2]).symm))
  have hpl : swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) = ((RSOR.path nike (D.c.req.back.drop D.c.pos) []),
      (D.c.req.back.drop D.c.pos).hops.length - 1) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [swapReplyView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) D.o D.d x0 hx0]

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- Two numbers are as far apart as each is from its own game, each game from its other world,
and the two other worlds from each other. -/
theorem abs_sub_le_five (p q a b a' b' : ℝ) :
    |p - q| ≤ |p - a| + |q - b| + |a - a'| + |b - b'| + |a' - b'| := by
  have t1 := abs_sub_le p a q
  have t2 := abs_sub_le a a' q
  have t3 := abs_sub_le a' b' q
  have t4 := abs_sub_le b' b q
  rw [abs_sub_comm b' b, abs_sub_comm b q] at t4
  linarith

/-- **The comparison at the sender with the sender's keys replaced.** The advantage in telling
the fresh onion from the one built like a reply layer is at most the chance that either does
not build, the advantage of each world's adversary in the key game, and the distance between
the two key games with the sender's keys replaced. -/
theorem swapPair_le_keyGame (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    ((Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
          A)}[swapFreshBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16))
          A)}[swapReplyBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + keyAdvantage cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + |(Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS
            streamS geom hvalid hmactag h16 names A) false)}[x = true]).toReal
          - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS
              streamS geom hvalid hmactag h16 names A) false)}[x = true]).toReal| := by
  refine (Protocols.RSOR.Property.advantage_toReal (P := (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16))) names A).le.trans ?_
  refine (abs_sub_le_five _ _ (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike
      cipher macS kdfS streamS geom hvalid hmactag h16 names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) false)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) false)}[x = true]).toReal).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (swapFresh_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A)
        (swapReply_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A))
    (le_of_eq rfl)) (le_of_eq rfl)) le_rfl

/-- The path of a draw has the length of the rest of the backward path. -/
theorem swapHops_size {names : Role → Name} {Oth : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) :
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) D).size
      = (D.c.req.back.drop D.c.pos).hops.length := by
  unfold drawHops
  simp only [Array.size_modify]
  exact RSOR.path_size nike _ _

/-- The sender's place is on the path whose keys are replaced. -/
theorem swapPos_lt {names : Role → Name} {Oth : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) :
    drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) D
      < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) D).size :=
  lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
    (D.c.req.back.drop_ne D.c.pos.isLt)))) (swapHops_size nike cipher macS kdfS streamS geom hvalid
        hmactag h16 D).symm

/-! ## The MAC step at the sender -/

/-- `swapFreshView`, with the tag of hop `j` of the fresh onion's path given. -/
def swapFreshViewTAt (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (Msg geom × Name ×
        RSOR.Randomness nike geom)))
    (a : ByteArray) (ks : List HopKeys) (j : ℕ) (tag : ByteArray) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    (onionOfTag nike cipher macS kdfS streamS geom 0 (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a ks j
        tag)
    (onionOfTag nike cipher macS kdfS streamS geom ((ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length -
        1) (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a ks j tag).1

/-- **World 1 with the fresh onion sent on uses the replaced hop's MAC key for one tag only**,
when that hop is the last of the path. -/
theorem swapFreshView_tag (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (Msg geom × Name ×
        RSOR.Randomness nike geom)))
    (a : ByteArray) (c : nike.PrivateKey) (hops : Array PathHop) (j : ℕ) (x : Rest)
    (km : Vector UInt8 32) (n : ℕ) (hj : j < n)
    (hjp : j < (RSOR.path nike (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
        o.2.2.1).receiver]).size)
    (hi : (ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length - 1 ≤ j) :
    swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a (hopKeysWith
        nike kdfS c hops j (restKeys x km) n)
      = swapFreshViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a
          (hopKeysWith nike kdfS c hops j (restKeys x default) n) j (Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector km) (onionMsg nike macS streamS geom (ch.c.swapReq o.2.1 o.2.2.1)
          o.2.2.2 a (hopKeysWith nike kdfS c hops j (restKeys x default) n) j))) :=
  congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _)
    (onionOfKeys_tag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).first
        (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a c hops j x km n hj hjp (Nat.zero_le j))
    (congrArg Prod.fst
      (onionOfKeys_tag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).last
          (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a c hops j x km n hj hjp hi))

/-- The bytes of the fresh onion that the sender's tag covers. -/
def swapFreshM {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A) : ByteArray :=
  onionMsg nike macS streamS geom (x.2.c.swapReq x.2.o.2.1 x.2.o.2.2.1) x.2.o.2.2.2 (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x default) (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2)

/-- World 1 with the fresh onion sent on, from the sender's tag. -/
def swapFreshViewT {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A)
    (tag : Vector UInt8 macS.tagSize) : Protocols.RSOR.World 𝒮 :=
  swapFreshViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys, x.2.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.k.1) x.2.o (groupElem nike (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) x.2) (Util.Bytes.ofVector tag)

/-- **World 1 with the fresh onion sent on and the sender's keys replaced, from the sender's
tag.** -/
theorem swapFreshView_draw_tag {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x km
      = swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 x (macS.mac
          (Util.Bytes.ofVector km) (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag
          h16 x)) := by
  unfold drawView swapFreshViewT swapFreshM
  exact swapFreshView_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys,
      x.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.k.1) x.2.o _ (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2) x.1 km _
    (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2)
    (lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (x.2.c.req.back.drop_ne x.2.c.pos.isLt)))) (RSOR.path_size nike _ _).symm)
    (le_of_eq rfl)

/-- **The MAC step for world 1 with the fresh onion sent on.** With the sender's keys replaced,
the sender may answer the element of its place under one header only, up to a MAC forgery and
the chance that the bytes under its tag do not have a header's length. -/
theorem swapFresh_keyGame_sub_macOnly_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A)
        false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap
              (S := 𝒮))) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16
              names) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
              true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A
            (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[¬
          (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
              nike.publicKeySize + geom.routingInfoLength)]).toReal := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapFreshM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewT nike cipher macS kdfS
        streamS geom hvalid hmactag h16)
    (fun x => (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
        nike.publicKeySize + geom.routingInfoLength))
    (fun x hg => hg) (fun x km _ => ?_)
  exact swapFreshView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 x km

/-- `swapReplyView`, with the tag of hop `j` of the path given. -/
def swapReplyViewTAt (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (RSOR.Randomness nike
        geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))))
    (a : ByteArray) (ks : List HopKeys) (j : ℕ) (tag : ByteArray) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    ((backLayerOfTag nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness
        nike geom) a ks j tag).1, o.2.2)
    (backLayerOfTag nike cipher macS streamS geom ((ch.c.req.back.drop ch.c.pos).hops.length - 1)
        (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default,
        o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) a ks j tag).1

/-- **World 1 with the onion built like a reply layer sent on uses the replaced hop's MAC key
for one tag only.** -/
theorem swapReplyView_tag (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (RSOR.Randomness nike
        geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))))
    (a : ByteArray) (c : nike.PrivateKey) (hops : Array PathHop) (j : ℕ) (x : Rest)
    (km : Vector UInt8 32) (n : ℕ) (hj : j < n)
    (hjp : j < (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size) :
    swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a (hopKeysWith
        nike kdfS c hops j (restKeys x km) n)
      = swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a
          (hopKeysWith nike kdfS c hops j (restKeys x default) n) j (Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector km) (backMsg nike macS streamS geom (swapReplyReq nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
          RSOR.Randomness nike geom) a (hopKeysWith nike kdfS c hops j (restKeys x default) n) j)))
          :=
  congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _)
    (congrArg (fun y : Onion geom => (y.1, o.2.2))
      (backLayerOfKeys_tag nike cipher macS kdfS streamS geom 0 (swapReplyReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
          RSOR.Randomness nike geom) a c hops j x km n hj hjp))
    (congrArg Prod.fst
      (backLayerOfKeys_tag nike cipher macS kdfS streamS geom ((ch.c.req.back.drop
          ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom)
          a c hops j x km n hj hjp))

/-- The bytes of the onion built like a reply layer that the sender's tag covers. -/
def swapReplyM {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A) : ByteArray :=
  backMsg nike macS streamS geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x.2.c) ((default, x.2.o.2.1.1, default, x.2.o.2.1.2.2.2) : RSOR.Randomness nike geom)
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x default).toArray 0) (drawKeys
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2)

/-- World 1 with the onion built like a reply layer sent on, from the sender's tag. -/
def swapReplyViewT {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A)
    (tag : Vector UInt8 macS.tagSize) : Protocols.RSOR.World 𝒮 :=
  swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys, x.2.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.k.1) x.2.o (groupElem nike (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) x.2) (Util.Bytes.ofVector tag)

/-- **World 1 with the onion built like a reply layer sent on and the sender's keys replaced,
from the sender's tag.** -/
theorem swapReplyView_draw_tag {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x km
      = swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 x (macS.mac
          (Util.Bytes.ofVector km) (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag
          h16 x)) := by
  unfold drawView swapReplyViewT swapReplyM
  exact swapReplyView_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys,
      x.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.k.1) x.2.o _ (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2) x.1 km _
    (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2)
    (lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (x.2.c.req.back.drop_ne x.2.c.pos.isLt)))) (RSOR.path_size nike _ _).symm)

/-- **The MAC step for world 1 with the onion built like a reply layer sent on.** With the sender's
    keys replaced,
the sender may answer the element of its place under one header only, up to a MAC forgery and
the chance that the bytes under its tag do not have a header's length. -/
theorem swapReply_keyGame_sub_macOnly_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A)
        false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) (swapReplyView nike cipher macS kdfS
              streamS geom hvalid hmactag h16 names) A (swapReplyM nike cipher macS kdfS streamS
              geom hvalid hmactag h16))}[b = true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
            hvalid hmactag h16)
        (swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) A)}[¬
          (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
              nike.publicKeySize + geom.routingInfoLength)]).toReal := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewT nike cipher macS kdfS
        streamS geom hvalid hmactag h16)
    (fun x => (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
        nike.publicKeySize + geom.routingInfoLength))
    (fun x hg => hg) (fun x km _ => ?_)
  exact swapReplyView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 x km

/-! ## The payload cipher step at the sender -/

/-- The hops' keys with and without the sender's payload key differ in that key only. -/
theorem swapPay_keys {names : Role → Name} {Oth : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) (kp : Vector UInt8 48) :
    (∀ m : ℕ, ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x kp)
        default)[m]?).map (fun k : HopKeys => (k.headerMAC, k.headerEncryption,
        k.headerEncryptionIV, k.blindingFactor)) = ((drawKeys nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
        cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
        default) default)[m]?).map (fun k : HopKeys => (k.headerMAC, k.headerEncryption,
        k.headerEncryptionIV, k.blindingFactor)))
      ∧ (∀ i, i ≠ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) x.2.2.2.2) → (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names x kp) default).toArray[i]! = (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names x default) default).toArray[i]!)
      ∧ (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names x kp) default).toArray[(drawPos nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2.2.2)]! = { (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
          kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
          default) default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) x.2.2.2.2)]! with
        payloadEncryption := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x kp)
            default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) x.2.2.2.2)]!).payloadEncryption } := by
  unfold drawKeys
  exact hopKeysWith_payKey nike kdfS _ _ _ (restKeys (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x kp).1
      default)
    (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default).1 default) rfl _
        (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.2.2)

/-- Peeling up to the sender's place does not read its payload key. -/
theorem swapPay_peels {names : Role → Name} {Oth : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) (kp : Vector UInt8 48) (i : ℕ)
    (hi : i ≤ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2.2.2)) :
    peels nike cipher streamS geom (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x kp) default) i =
        peels nike cipher streamS geom (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x default) default) i
        := by
  unfold drawKeys
  exact peels_hopKeysWith nike cipher kdfS streamS geom _ _ _ (restKeys (propPayRest nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
      kp).1 default)
    (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default).1 default) rfl _ _ hi

/-- **World 1 with the fresh onion sent on uses the sender's payload key for one encryption
only**: of the block `onionBlock`. -/
theorem swapFreshViewTAt_enc (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (Msg geom × Name ×
        RSOR.Randomness nike geom)))
    (a : ByteArray) (K K' : List HopKeys) (j : ℕ) (tag : ByteArray)
    (hne : ∀ i, i ≠ j → K.toArray[i]! = K'.toArray[i]!)
    (hjK : K.toArray[j]! = { K'.toArray[j]! with
      payloadEncryption := (K.toArray[j]!).payloadEncryption })
    (hjp : j < (RSOR.path nike (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
        o.2.2.1).receiver]).size)
    (hpl : peels nike cipher streamS geom K ((ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length - 1) =
        peels nike cipher streamS geom K' ((ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length - 1)) :
    swapFreshViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a K j tag
      = Protocols.RSOR.BackwardChallenge.world1With ch.c
        (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
        (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
        (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
        (onionOfEnc nike cipher macS kdfS streamS geom 0 (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K'
            j tag (cipher.encrypt (K.toArray[j]!).payloadEncryption.toArray (Util.Bytes.ofVector
            (K.toArray[j]!).headerEncryptionIV) (onionBlock nike cipher macS kdfS streamS geom
            (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 K' j)))
        (onionOfEnc nike cipher macS kdfS streamS geom ((ch.c.swapReq o.2.1
            o.2.2.1).fwd.hops.length - 1) (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K' j tag
            (cipher.encrypt (K.toArray[j]!).payloadEncryption.toArray (Util.Bytes.ofVector
            (K.toArray[j]!).headerEncryptionIV) (onionBlock nike cipher macS kdfS streamS geom
            (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 K' j))).1 := by
  have hpk0 := fun (tg e : ByteArray) => onion_payloadKey nike cipher macS kdfS streamS geom 0
      (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K K' j tg e
    hjp hne hjK rfl
  have hpkL := fun (tg e : ByteArray) => onion_payloadKey nike cipher macS kdfS streamS geom
      ((ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length - 1) (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K
      K' j tg e
    hjp hne hjK hpl
  unfold swapFreshViewTAt
  rw [onionOfTag_enc nike cipher macS kdfS streamS geom 0 (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K
      j tag hjp,
    onionOfTag_enc nike cipher macS kdfS streamS geom ((ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length
        - 1) (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a K j tag hjp,
    (hpk0 .empty .empty).2.2, (hpk0 tag _).1, (hpkL tag _).1]

/-- The block the challenger encrypts under the sender's payload key: the fresh onion's block
at the sender. -/
def swapFreshPlain {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) :=
  Util.Bytes.toVecN _ (onionBlock nike cipher macS kdfS streamS geom (x.2.2.2.2.c.swapReq
      x.2.2.2.2.o.2.1 x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
      default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2.2.2))

/-- World 1 with the fresh onion sent on, from the encrypted block as bytes. -/
def swapFreshW {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (e : ByteArray) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With x.2.2.2.2.c
    (RSOR.form nike cipher macS kdfS streamS geom x.2.2.2.2.c.req x.2.2.2.2.o.1
        x.2.2.2.2.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt x.2.2.2.2.c x.2.2.2.2.o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt x.2.2.2.2.c x.2.2.2.2.o.1)
    (onionOfEnc nike cipher macS kdfS streamS geom 0 (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
        x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2.2.2)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default) default) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2.2.2) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.2.1)
        (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x default)))) e)
    (onionOfEnc nike cipher macS kdfS streamS geom ((x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
        x.2.2.2.2.o.2.2.1).fwd.hops.length - 1) (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
        x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2.2.2)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default) default) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2.2.2) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.2.1)
        (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x default)))) e).1

/-- World 1 with the fresh onion sent on, from the encrypted block. -/
def swapFreshViewE {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (e : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
        Protocols.RSOR.World 𝒮 :=
  swapFreshW nike cipher macS kdfS streamS geom hvalid hmactag h16 x (Util.Bytes.ofVector e)

/-- The draws with the fresh onion sent on on which the payload game is exact: the bytes under
the sender's tag have a header's length and carry the element that reaches the sender, and the
block the sender's key encrypts has a payload's length. -/
def swapFreshGoodP {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) : Prop :=
  (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
      default)).size = (2 + nike.publicKeySize + geom.routingInfoLength) ∧
    (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
        default)).extract 2 (2 + nike.publicKeySize)
      = drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2.2.2 ∧
    (onionBlock nike cipher macS kdfS streamS geom (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
        x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x default)
        default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2.2.2)).size = (geom.payloadTagLength +
        geom.forwardPayloadLength)

set_option maxHeartbeats 4000000 in
/-- **The payload cipher step for world 1 with the fresh onion sent on.** After its MAC step,
the game differs from its payload game with an ideal cipher by a one-query advantage against
the payload cipher and the chance of a draw that is not good. -/
theorem swapFresh_macOnly_sub_pay_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) _ (swapDraw nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
        (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapFreshM
            nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b = true]).toReal
      - (Pr{let b ← ((propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap
              (S := 𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
              (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapFreshViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)).exp cipher
              false)}[b = true]).toReal|
    ≤ (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[¬
        swapFreshGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16 z.2]).toReal
      + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
          (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
          names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
              𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE
              nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv true)}[b = true]).toReal
        - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
                (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.freshSwap (S := 𝒮))) A (swapFreshM nike cipher macS kdfS streamS
                geom hvalid hmactag h16)
            (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE
                nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv false)}[b =
                true]).toReal| := by
  have hjF : ∀ x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A,
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2.2.2) < (RSOR.path nike (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
          x.2.2.2.2.o.2.2.1).fwd [.recipient (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
          x.2.2.2.2.o.2.2.1).receiver]).size := fun x =>
    lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (x.2.2.2.2.c.req.back.drop_ne x.2.2.2.2.c.pos.isLt)))) (RSOR.path_size nike _ _).symm
  have hMkp : ∀ (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) (kp : Vector UInt8 48),
      swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names x kp) = swapFreshM nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names x default) := fun x kp => by
    obtain ⟨-, hne, hjK⟩ := swapPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 x kp
    unfold swapFreshM
    exact (onion_payloadKey nike cipher macS kdfS streamS geom 0 (x.2.2.2.2.c.swapReq
        x.2.2.2.2.o.2.1 x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 _ _ _ _ .empty .empty (hjF x) hne hjK
      rfl).2.1
  refine macOnly_sub_propPay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapFreshM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlain nike cipher macS kdfS
        streamS geom hvalid hmactag h16) (swapFreshViewE nike cipher macS kdfS streamS geom hvalid
        hmactag h16)
    (swapFreshGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16) (fun D => swapPos_lt
        nike cipher macS kdfS streamS geom hvalid hmactag h16 D)
    (fun x hg => hg.1) (fun x hg => hg.2.1) (fun x kp _ => hMkp x kp) (fun x kp hg => ?_)
  obtain ⟨-, -, hblk⟩ := hg
  obtain ⟨-, hne, hjK⟩ := swapPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 x kp
  rw [swapFreshView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x kp) x.2.1, hMkp x kp]
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x kp) default).toArray[(drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2.2.2)]! =
      restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x kp).1 default := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _
      (hopKeysWith_getElem nike kdfS _ _ _ _ _ (swapPos_lt nike cipher macS kdfS streamS geom
          hvalid hmactag h16 x.2.2.2.2))
  have heEq : cipher.encrypt ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x kp) default).toArray[(drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
      x.2.2.2.2)]!).payloadEncryption.toArray
        (Util.Bytes.ofVector ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x kp)
            default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) x.2.2.2.2)]!).headerEncryptionIV)
            (onionBlock nike cipher macS kdfS streamS geom (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1
            x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2 (drawKeys nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names x default) default) (drawPos nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
            := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2.2.2))
      = Util.Bytes.ofVector (Util.Bytes.toVecN (geom.payloadTagLength +
          geom.forwardPayloadLength) (cipher.encrypt kp.toArray (Util.Bytes.ofVector x.1)
          (Util.Bytes.ofVector (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag
              h16 x)))) := by
    rw [hKj]
    show cipher.encrypt kp.toArray (Util.Bytes.ofVector x.1) (onionBlock nike cipher macS kdfS
        streamS geom (x.2.2.2.2.c.swapReq x.2.2.2.2.o.2.1 x.2.2.2.2.o.2.2.1) x.2.2.2.2.o.2.2.2
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x default) default) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2.2.2)) = _
    unfold swapFreshPlain
    rw [Util.Bytes.ofVector_toVecN _ hblk,
      Util.Bytes.ofVector_toVecN _ (by rw [cipher.encrypt_size]; exact hblk)]
  unfold swapFreshViewT
  exact (swapFreshViewTAt_enc nike cipher macS kdfS streamS geom hvalid hmactag h16 names _ _ _ _
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x default) default) _ _ hne hjK (hjF x)
    (swapPay_peels nike cipher macS kdfS streamS geom hvalid hmactag h16 x kp _ (le_of_eq
        rfl))).trans (congrArg (swapFreshW nike cipher macS kdfS streamS geom hvalid hmactag h16 x)
        heEq)

/-- **World 1 with the onion built like a reply layer sent on does not read the sender's
payload key.** -/
theorem swapReplyViewTAt_congr (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (RSOR.Randomness nike
        geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))))
    (a : ByteArray) (K K' : List HopKeys) (j : ℕ) (tag : ByteArray)
    (hK : ∀ m : ℕ, (K[m]?).map (fun k : HopKeys => (k.headerMAC, k.headerEncryption,
        k.headerEncryptionIV, k.blindingFactor)) = (K'[m]?).map (fun k : HopKeys => (k.headerMAC,
        k.headerEncryption, k.headerEncryptionIV, k.blindingFactor)))
    (hl : (ch.c.req.back.drop ch.c.pos).hops.length ≤ K.length)
    (hl' : (ch.c.req.back.drop ch.c.pos).hops.length ≤ K'.length)
    (ha : a.size = nike.publicKeySize) (ht : tag.size = macLength) :
    swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a K j tag =
        swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a K' j
        tag :=
  have hb : 0 < (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      ch.c).back.hops.length :=
    List.length_pos_iff.2 (ch.c.req.back.drop_ne ch.c.pos.isLt)
  congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _)
    (congrArg (fun h : Vector UInt8 geom.headerLength => (h, o.2.2))
      (backLayerOfTag_fst_congr nike cipher macS streamS geom hvalid hmactag h16 0 (swapReplyReq
          nike cipher macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default,
          o.2.1.2.2.2) : RSOR.Randomness nike geom) a
        K K' j tag hK (Nat.zero_le _) (Nat.zero_le _) hb ha ht))
    (backLayerOfTag_fst_congr nike cipher macS streamS geom hvalid hmactag h16 ((ch.c.req.back.drop
        ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom)
      a K K' j tag hK ((Nat.sub_le _ _).trans hl) ((Nat.sub_le _ _).trans hl') hb ha ht)

/-- The block the challenger encrypts under the sender's payload key with the onion built
like a reply layer sent on: none. -/
def swapReplyPlain {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (_ : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) :=
  default

/-- World 1 with the onion built like a reply layer sent on, from the encrypted block, which
it does not use. -/
def swapReplyViewE {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) (_ : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) : Protocols.RSOR.World 𝒮 :=
  swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
      default) (macS.mac (Util.Bytes.ofVector x.2.1) (swapReplyM nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x default)))

/-- The draws with the onion built like a reply layer sent on on which the payload game is
exact: the bytes under the sender's tag have a header's length and carry the element that
reaches the sender. -/
def swapReplyGoodP {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) : Prop :=
  (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
      default)).size = (2 + nike.publicKeySize + geom.routingInfoLength) ∧
    (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x
        default)).extract 2 (2 + nike.publicKeySize)
      = drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- **The payload cipher step for world 1 with the onion built like a reply layer sent on**,
as for the fresh onion. -/
theorem swapReply_macOnly_sub_pay_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) _ (swapDraw nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyM
            nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b = true]).toReal
      - (Pr{let b ← ((propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS
              streamS geom hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom
              hvalid hmactag h16)
          (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)).exp cipher
              false)}[b = true]).toReal|
    ≤ (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) A)}[¬
        swapReplyGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16 z.2]).toReal
      + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
          (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
          names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
              kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS
              geom hvalid hmactag h16)
          (swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewE
              nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv true)}[b = true]).toReal
        - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
                (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
                cipher macS kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS
                kdfS streamS geom hvalid hmactag h16)
            (swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewE
                nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv false)}[b =
                true]).toReal| := by
  have hMkp : ∀ (x : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) (kp :
      Vector UInt8 48),
      swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names x kp) = swapReplyM nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names x default) := fun x kp => by
    obtain ⟨hG, -, -⟩ := swapPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 x kp
    unfold swapReplyM
    exact backMsg_congr nike macS streamS geom _ _ _ _ _ _ hG
  refine macOnly_sub_propPay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS
        streamS geom hvalid hmactag h16) (swapReplyViewE nike cipher macS kdfS streamS geom hvalid
        hmactag h16)
    (swapReplyGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16) (fun D => swapPos_lt
        nike cipher macS kdfS streamS geom hvalid hmactag h16 D)
    (fun x hg => hg.1) (fun x hg => hg.2) (fun x kp _ => hMkp x kp) (fun x kp _ => ?_)
  obtain ⟨hG, -, -⟩ := swapPay_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 x kp
  have hl : ∀ kp : Vector UInt8 48,
      (x.2.2.2.2.c.req.back.drop x.2.2.2.2.c.pos).hops.length ≤ (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names x kp) default).length := fun kp => by
    unfold drawKeys
    rw [hopKeysWith_length]
    exact (swapHops_size nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.2.2).ge
  rw [swapReplyView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x kp) x.2.1, hMkp x kp]
  unfold swapReplyViewE swapReplyViewT
  exact swapReplyViewTAt_congr nike cipher macS kdfS streamS geom hvalid hmactag h16 names _ _ _ _
      _ _ _ hG (hl kp) (hl default)
    (Util.Bytes.size_ofVector _) ((Util.Bytes.size_ofVector _).trans hmactag)

/-! ## The keystream step at the sender -/

/-- The bytes of the fresh onion under the sender's tag, from the sender's header keystream. -/
def swapFreshMS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (U : KEMSphinx.Keystream geom) : ByteArray :=
  onionMsgStream nike macS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1) x.2.2.o.2.2.2
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)
    (Util.Bytes.ofVector U)

/-- The block of the fresh onion at the sender; it does not read the keystream. -/
def swapFreshPlainS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (_ : KEMSphinx.Keystream geom) : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) :=
  Util.Bytes.toVecN _ (onionBlock nike cipher macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1
      x.2.2.o.2.2.1) x.2.2.o.2.2.2 (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2))

/-- **World 1 with the fresh onion sent on, from the sender's header keystream** and the
encrypted block. -/
def swapFreshViewS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (U : KEMSphinx.Keystream geom) (e : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With x.2.2.c
    (RSOR.form nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt x.2.2.c x.2.2.o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt x.2.2.c x.2.2.o.1)
    (onionOfStream nike cipher macS kdfS streamS geom 0 (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1)
        x.2.2.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U) (Util.Bytes.ofVector
        (macS.mac (Util.Bytes.ofVector x.1) (swapFreshMS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)))
      (Util.Bytes.ofVector e))
    (onionOfStream nike cipher macS kdfS streamS geom ((x.2.2.c.swapReq x.2.2.o.2.1
        x.2.2.o.2.2.1).fwd.hops.length - 1) (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1)
        x.2.2.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U) (Util.Bytes.ofVector
        (macS.mac (Util.Bytes.ofVector x.1) (swapFreshMS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)))
      (Util.Bytes.ofVector e)).1

set_option maxHeartbeats 4000000 in
/-- **With the fresh onion sent on, the payload game with the ideal cipher reads the sender's
header key and IV through its keystream only.** -/
theorem swapFreshPay_ideal_eq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) (iv : Vector UInt8 16)
    (km he seed : Vector UInt8 32) (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
        geom × Name × RSOR.Randomness nike geom)) A)
    (u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
    propPayIdealRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.freshSwap (S := 𝒮))) A
        (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlain nike
            cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16) ((iv, km, he, seed, D) : PropPayX nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) u v
      = (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
              nike cipher macS kdfS streamS geom hvalid hmactag h16)) ((km, seed, D) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
              RSOR.Randomness nike geom)) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u
              v := by
  have hposD := swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 D
  have hall : (∀ i, i ≠ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) D) → (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A) default) default).toArray[i]! = (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike
      geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)) default) default).toArray[i]!)
      ∧ (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
          RSOR.Randomness nike geom)) A) default) default).toArray[(drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)]! = {
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default) default).toArray[(drawPos nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) D)]! with
        headerEncryption := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
            km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (Msg geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray[(drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) D)]!).headerEncryption
        headerEncryptionIV := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
            km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (Msg geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray[(drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) D)]!).headerEncryptionIV }
      ∧ keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray = Function.update
          (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
          RSOR.Randomness nike geom)) A)) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) D) (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)
            default) default).toArray (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) D))
      ∧ keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray = keysTag macS
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default) default).toArray
      ∧ ∀ a, blindElem nike a (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray = blindElem nike a
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default) default).toArray := by
    unfold drawKeys
    exact hopKeysWith_streamKey nike macS kdfS streamS geom _ _ _ (restKeys (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default).1
        default)
      (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default).1 default) rfl _ hposD
  obtain ⟨hne, hK, hks, htg, hge⟩ := hall
  have hU : Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) =
      streamS.keystream (Util.Bytes.ofVector he)
      (Util.Bytes.ofVector iv) (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    Util.Bytes.ofVector_toVecN _ (streamS.keystream_size _ _ _)
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
      default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) D)]! = restKeys (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D)
      : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A) default).1 default := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _ hposD)
  have hKS : keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
      default).toArray (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) D) = Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen
      (he, iv)) := by
    unfold keysKs
    rw [hKj]
    exact hU.symm
  have hjp : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) D) < (RSOR.path nike (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd
      [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]).size :=
    lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (D.c.req.back.drop_ne D.c.pos.isLt)))) (RSOR.path_size nike _ _).symm
  have hpl : peels nike cipher streamS geom (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D)
      : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A) default) default) ((D.c.swapReq D.o.2.1 D.o.2.2.1).fwd.hops.length - 1) =
      peels nike cipher streamS geom (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed,
      D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A)) default) default) ((D.c.swapReq D.o.2.1 D.o.2.2.1).fwd.hops.length - 1)
      := by
    unfold drawKeys
    exact peels_hopKeysWith nike cipher kdfS streamS geom _ _ _ (restKeys (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default).1
        default)
      (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default).1 default) rfl _ _ (le_of_eq rfl)
  have hsk := fun (a tag e : ByteArray) => onion_streamKey nike cipher macS kdfS streamS geom 0
      (D.c.swapReq D.o.2.1 D.o.2.2.1) D.o.2.2.2 a (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km,
      he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) default) default) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike
      geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)) default) default)
    (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) D) tag e hjp hne hK rfl
  have hskL := fun (a tag e : ByteArray) => onion_streamKey nike cipher macS kdfS streamS geom
      ((D.c.swapReq D.o.2.1 D.o.2.2.1).fwd.hops.length - 1) (D.c.swapReq D.o.2.1 D.o.2.2.1)
      D.o.2.2.2 a (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
      default)
    (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km,
        seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A)) default) default) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D) tag e hjp hne hK
        hpl
  have hM : swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default) =
      swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16 ((km, seed, D) : PropStrX
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) :=
    ((hsk (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
        default).toArray 0) .empty .empty).2.1).trans (by
      rw [hKS]
      rfl)
  have hplain : swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) = swapFreshPlainS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) :=
    congrArg (Util.Bytes.toVecN _) (hsk .empty .empty .empty).2.2
  have hon : onionOfEnc nike cipher macS kdfS streamS geom 0 (D.c.swapReq D.o.2.1 D.o.2.2.1)
      D.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
      km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) default) default).toArray 0) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
      km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) default) default) (drawPos nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D) (Util.Bytes.ofVector
      (macS.mac (Util.Bytes.ofVector km) (swapFreshM nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default))))
      (Util.Bytes.ofVector u)
      = onionOfStream nike cipher macS kdfS streamS geom 0 (D.c.swapReq D.o.2.1 D.o.2.2.1)
          D.o.2.2.2 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
          default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
          RSOR.Randomness nike geom)) A)) default) default) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)
          (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)))
          (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (swapFreshMS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)
          ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))) (Util.Bytes.ofVector u) :=
    ((hsk (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
        default).toArray 0) _ _).1).trans (by rw [hKS, hM])
  have honL : onionOfEnc nike cipher macS kdfS streamS geom ((D.c.swapReq D.o.2.1
      D.o.2.2.1).fwd.hops.length - 1) (D.c.swapReq D.o.2.1 D.o.2.2.1) D.o.2.2.2 (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
      nike geom)) A) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km,
      he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) default) default) (drawPos nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D) (Util.Bytes.ofVector
      (macS.mac (Util.Bytes.ofVector km) (swapFreshM nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default))))
      (Util.Bytes.ofVector u)
      = onionOfStream nike cipher macS kdfS streamS geom ((D.c.swapReq D.o.2.1
          D.o.2.2.1).fwd.hops.length - 1) (D.c.swapReq D.o.2.1 D.o.2.2.1) D.o.2.2.2 (groupElem nike
          (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
          macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A) default) default).toArray 0) (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default) default) (drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
          (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
          names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)
          (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)))
          (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (swapFreshMS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ((km, seed, D) : PropStrX nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)
          ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)))))
        (Util.Bytes.ofVector u) :=
    ((hskL (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) default)
        default).toArray 0) _ _).1).trans (by rw [hKS, hM])
  have hview : swapFreshViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) u = swapFreshViewS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name
      × RSOR.Randomness nike geom)) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u :=
    congrArg₂ (fun (on ex : Onion geom) => Protocols.RSOR.BackwardChallenge.world1With (S := 𝒮)
      D.c (RSOR.form nike cipher macS kdfS streamS geom D.c.req D.o.1 D.c.req.first)
      (Protocols.RSOR.BackwardChallenge.ownAt D.c D.o.1)
      (Protocols.RSOR.BackwardChallenge.exitAt D.c D.o.1) on ex.1) hon honL
  exact propPayIdealRun_eq_strRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
        𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlain
        nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE nike cipher macS
        kdfS streamS geom hvalid hmactag h16)
    (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS nike cipher macS kdfS
        streamS geom hvalid hmactag h16) iv km he seed D u v hM hplain hview

/-- **The keystream step for world 1 with the fresh onion sent on.** Its payload game with the
ideal cipher is the real experiment of the keystream generator, for the adversary that plays
the world from the keystream it is given. -/
theorem swapFresh_pay_evalDistEq_prg (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.freshSwap (S := 𝒮))) A
        (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlain nike
            cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16)).exp cipher false
      =ᵈ PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
        (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A
          (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 names) A (swapFreshMS nike cipher macS kdfS
              streamS geom hvalid hmactag h16)
            (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
                nike cipher macS kdfS streamS geom hvalid hmactag h16))) :=
  propPay_exp_false_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
        𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlain
        nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE nike cipher macS
        kdfS streamS geom hvalid hmactag h16)
    (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
      (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS nike
          cipher macS kdfS streamS geom hvalid hmactag h16))
    (fun iv km he seed D u v => swapFreshPay_ideal_eq nike cipher macS kdfS streamS geom hvalid
        hmactag h16 names A iv km he seed D u v)

/-- The bytes of the onion built like a reply layer under the sender's tag, from the sender's
header keystream. -/
def swapReplyMS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) (U :
        KEMSphinx.Keystream geom) : ByteArray :=
  hdrMsg geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U))
    (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
    (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
        x.2.2.o.2.1.2.2.2]) x.2.2.o.2.1.1) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.1.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2)

/-- With the onion built like a reply layer sent on, the sender's key encrypts no block. -/
def swapReplyPlainS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (_ : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) (_ :
        KEMSphinx.Keystream geom) : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) :=
  default

/-- **World 1 with the onion built like a reply layer sent on, from the sender's header
keystream.** -/
def swapReplyViewS {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) (U :
        KEMSphinx.Keystream geom) (_ : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With x.2.2.c
    (RSOR.form nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt x.2.2.c x.2.2.o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt x.2.2.c x.2.2.o.1)
    ((backHdrFn nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c) ((default, x.2.2.o.2.1.1, default, x.2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom)
        (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)
        (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
        (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16 x U)))) (blindElem nike
        (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) 0), x.2.2.o.2.2)
    (backHdrFn nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c) ((default, x.2.2.o.2.1.1, default, x.2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom)
        (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)
        (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
        (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16 x U)))) (blindElem nike
        (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) ((x.2.2.c.req.back.drop x.2.2.c.pos).hops.length - 1))

set_option maxHeartbeats 4000000 in
/-- **With the onion built like a reply layer sent on, the payload game with the ideal cipher
reads the sender's header key and IV through its keystream only.** -/
theorem swapReplyPay_ideal_eq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) (iv : Vector UInt8 16)
    (km he seed : Vector UInt8 32) (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A)
    (u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
    propPayIdealRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) A
        (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlain nike
            cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16) ((iv, km, he, seed, D) : PropPayX nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
            (geom.payloadTagLength + geom.forwardPayloadLength)))) A) u v
      = (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
              nike cipher macS kdfS streamS geom hvalid hmactag h16)) ((km, seed, D) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
              geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A)
              ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) u v := by
  have hposD := swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 D
  have hall : (∀ i, i ≠ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) D) → (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector
      UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default).toArray[i]!
      = (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed,
      D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector
      UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A)) default)
      default).toArray[i]!)
      ∧ (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
          default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) D)]! = { (drawKeys nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A)) default)
          default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) D)]! with
        headerEncryption := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
            km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)))) A) default) default).toArray[(drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
            D)]!).headerEncryption
        headerEncryptionIV := ((drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
            km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)))) A) default) default).toArray[(drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
            D)]!).headerEncryptionIV }
      ∧ keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A) default) default).toArray = Function.update (keysKs geom
          streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A)) default)
          default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) D) (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
            (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default).toArray
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) D))
      ∧ keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A) default) default).toArray = keysTag macS (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A)) default) default).toArray
      ∧ ∀ a, blindElem nike a (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A) default) default).toArray = blindElem nike a (drawKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A)) default) default).toArray := by
    unfold drawKeys
    exact hopKeysWith_streamKey nike macS kdfS streamS geom _ _ _ (restKeys (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default).1 default)
      (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A)) default).1 default) rfl _ hposD
  obtain ⟨hne, hK, hks, htg, hge⟩ := hall
  have hU : Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) =
      streamS.keystream (Util.Bytes.ofVector he)
      (Util.Bytes.ofVector iv) (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    Util.Bytes.ofVector_toVecN _ (streamS.keystream_size _ _ _)
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default).toArray[(drawPos
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) D)]! = restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default).1 default := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _ hposD)
  have hKS : keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default).toArray (drawPos
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) D) = Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv)) := by
    unfold keysKs
    rw [hKj]
    exact hU.symm
  have hb : 0 < (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      D.c).back.hops.length :=
    List.length_pos_iff.2 (D.c.req.back.drop_ne D.c.pos.isLt)
  have hA : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
      km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
      default).toArray 0) = (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A)) default) default).toArray 0) := rfl
  have hM : swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) = swapReplyMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 ((km, seed, D) : PropStrX nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
      (geom.payloadTagLength + geom.forwardPayloadLength)))) A) ((KEMSphinx.keystreamPRG streamS
      geom).gen (he, iv)) :=
    (show backMsg nike macS streamS geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16 D.c) ((default, D.o.2.1.1, default, D.o.2.1.2.2.2) : RSOR.Randomness nike geom)
        (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) D)
        = hdrMsg geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km,
            seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)))) A)) default) default).toArray) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)
            (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))
          (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
              geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A))
              default) default).toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
              (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
              ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom
              × (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
              geom.forwardPayloadLength)))) A)) default) default).toArray 0) (drawKeys nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
              hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
              nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
              (geom.payloadTagLength + geom.forwardPayloadLength)))) A)) default) default).toArray)
          (RSOR.filler nike geom (RSOR.path nike (D.c.req.back.drop D.c.pos) [.surbReply
              D.o.2.1.2.2.2]) D.o.2.1.1) (RSOR.path nike (D.c.req.back.drop D.c.pos) [.surbReply
              D.o.2.1.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 names) D) from by
      unfold backMsg
      rw [hks, hKS, htg, hge (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
          default).toArray 0), hA]
      rfl)
  have hplain : swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) =
      swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 ((km, seed, D) :
      PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector
      UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) ((KEMSphinx.keystreamPRG
      streamS geom).gen (he, iv)) := rfl
  have ha : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
      km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
      default).toArray 0).size = nike.publicKeySize := Util.Bytes.size_ofVector _
  have ht : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (swapReplyM nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) :
      PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector
      UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)))).size = macLength
      := (Util.Bytes.size_ofVector _).trans hmactag
  have hlK : (D.c.req.back.drop D.c.pos).hops.length ≤ (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km,
      he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
      default).length := by
    unfold drawKeys
    rw [hopKeysWith_length]
    exact (swapHops_size nike cipher macS kdfS streamS geom hvalid hmactag h16 D).ge
  have h2 : ∀ i, i < (D.c.req.back.drop D.c.pos).hops.length →
      (backLayerOfTag nike cipher macS streamS geom i (swapReplyReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16 D.c) ((default, D.o.2.1.1, default, D.o.2.1.2.2.2) :
          RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D)
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
          default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv,
          km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A) default) default) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)
          (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (swapReplyM nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) :
          PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
          (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default))))).1
        = (backHdrFn nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
            D.c) ((default, D.o.2.1.1, default, D.o.2.1.2.2.2) : RSOR.Randomness nike geom)
            (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km,
            seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)))) A)) default) default).toArray) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) D)
            (Util.Bytes.ofVector ((KEMSphinx.keystreamPRG streamS geom).gen (he, iv))))
            (Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
            cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
            geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A))
            default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) D) fun _ => (Util.Bytes.ofVector (macS.mac
            (Util.Bytes.ofVector km) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
            (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)))) A) ((KEMSphinx.keystreamPRG streamS geom).gen (he,
            iv)))))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D)
            (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
            geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A))
            default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
            cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, D) : PropStrX
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
            geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A))
            default) default).toArray) i) := fun i hi =>
    (backLayerOfTag_fst nike cipher macS streamS geom hvalid hmactag h16 i (swapReplyReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16 D.c) ((default, D.o.2.1.1, default,
        D.o.2.1.2.2.2) : RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) : PropPayX nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed,
        D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) D) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) (swapReplyM nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (propPayRest nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((iv, km, he, seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
          (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))) A) default)))) hi ((le_of_lt hi).trans hlK) ha ht).trans (by
        rw [hks, hKS, htg, hge (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names D) (drawKeys nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names ((iv, km, he, seed, D) :
            PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike
            geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) default)
            default).toArray 0), hM, hA])
  have hview : swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 ((iv, km, he,
      seed, D) : PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness
      nike geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) u =
      swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 ((km, seed, D) :
      PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector
      UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A) ((KEMSphinx.keystreamPRG
      streamS geom).gen (he, iv)) u :=
    congrArg₂ (fun (h0 hL : Vector UInt8 geom.headerLength) =>
      Protocols.RSOR.BackwardChallenge.world1With (S := 𝒮)
      D.c (RSOR.form nike cipher macS kdfS streamS geom D.c.req D.o.1 D.c.req.first)
      (Protocols.RSOR.BackwardChallenge.ownAt D.c D.o.1)
      (Protocols.RSOR.BackwardChallenge.exitAt D.c D.o.1) (h0, D.o.2.2) hL) (h2 0 hb)
      (h2 ((D.c.req.back.drop D.c.pos).hops.length - 1) (Nat.sub_one_lt (Nat.ne_of_gt hb)))
  exact propPayIdealRun_eq_strRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
        hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)
    (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlainS nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS nike cipher macS kdfS
        streamS geom hvalid hmactag h16) iv km he seed D u v hM hplain hview

/-- **The keystream step for world 1 with the onion built like a reply layer sent on.** Its payload
    game with the
ideal cipher is the real experiment of the keystream generator, for the adversary that plays
the world from the keystream it is given. -/
theorem swapReply_pay_evalDistEq_prg (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) A
        (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlain nike
            cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewE nike cipher macS kdfS
            streamS geom hvalid hmactag h16)).exp cipher false
      =ᵈ PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
        (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) A
          (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 names) A (swapReplyMS nike cipher macS kdfS
              streamS geom hvalid hmactag h16)
            (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
                nike cipher macS kdfS streamS geom hvalid hmactag h16))) :=
  propPay_exp_false_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
        hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)
    (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
      (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS nike
          cipher macS kdfS streamS geom hvalid hmactag h16))
    (fun iv km he seed D u v => swapReplyPay_ideal_eq nike cipher macS kdfS streamS geom hvalid
        hmactag h16 names A iv km he seed D u v)

/-! ## The comparison at the sender, down to a uniform keystream -/

set_option maxHeartbeats 4000000 in
/-- **The comparison at the sender, down to a uniform keystream at the sender.** The advantage
in telling the fresh onion from the one built like a reply layer is at most, for each of the
two: the chance that it does not build; the advantage of its adversary in the key game; a
forgery against the MAC and the chance that the bytes under the sender's tag do not have a
header's length; the chance of a draw on which the payload game is not exact and a one-query
advantage against the payload cipher; the advantage of its adversary against the keystream
generator; and then the distance between the two games played from a uniform keystream. -/
theorem swapPair_le_stream (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    ((Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[swapFreshBad
          nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) A)}[swapReplyBad nike cipher macS kdfS streamS geom hvalid hmactag
            h16 D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + keyAdvantage cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag
            h16)))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) A)}[¬ (swapReplyM nike cipher macS kdfS streamS geom hvalid
            hmactag h16 x).size = (2 + nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
            𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b =
            true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[¬
            (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
            nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) A)}[¬ swapReplyGoodP nike cipher macS kdfS streamS geom hvalid
            hmactag h16 z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom hvalid
            hmactag h16) (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag
            h16)).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16) (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv
            false)}[b = true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[¬
            swapFreshGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16 z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.freshSwap (S := 𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16) (swapFreshViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv
            true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
            (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.freshSwap (S := 𝒮))) A (swapFreshM nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag
            h16) (swapFreshViewE nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv
            false)}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A (propStrRun
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16) (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapFreshViewS nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b =
            true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A (propStrRun nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A
            (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS
            nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS nike cipher macS
            kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) A (swapReplyMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16) (swapReplyPlainS nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag
            h16))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) A (swapReplyMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16) (swapReplyPlainS nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag
            h16))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.freshSwap (S := 𝒮))) A (propStrRun nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapFreshMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS nike cipher
            macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) A (propStrRun nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlainS nike cipher
            macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16))))}[b = true]).toReal| := by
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
  have hk := swapPair_le_keyGame nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  have m0 := swapReply_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      names A
  have m1 := swapFresh_keyGame_sub_macOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      names A
  have p0 := swapReply_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      names A
  have p1 := swapFresh_macOnly_sub_pay_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      names A
  rw [(swapReply_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun b => b = true)] at p0
  rw [(swapFresh_pay_evalDistEq_prg nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun b => b = true)] at p1
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk m0 m1 p0 p1

/-! ## The two worlds from a uniform keystream -/

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- **The one-decryption oracle is determined by what its relay does under the patch.** Two
relays that decrypt under the header `H` give the same oracle when, on the onions with that
header, their steps and their replies are the same once patched. -/
theorem withDec_eq_of_patch {S : Protocols.RSOR.Scheme} {L : ℕ} (ρ : Role) (H : S.Header)
    (key : S.Onion → Vector UInt8 L)
    (step step' : S.Onion → Vector UInt8 L → Option S.Step)
    (rep rep' : S.Msg → S.Onion → Vector UInt8 L → Option (S.Name × S.Onion))
    (proc : Role → S.Onion → Option S.Step)
    (reply : Role → S.Msg → S.Onion → Option (S.Name × S.Onion))
    (dec dec' : Vector UInt8 L → Vector UInt8 L) (patch : Protocols.RSOR.Patch S)
    (hstep : ∀ o, o.1 = H →
      patch.proc ρ o (step o (dec (key o))) = patch.proc ρ o (step' o (dec' (key o))))
    (hrep : ∀ msg o, o.1 = H →
      patch.reply ρ msg o (rep msg o (dec (key o)))
        = patch.reply ρ msg o (rep' msg o (dec' (key o)))) :
    Protocols.RSOR.withDec ρ H key step rep proc reply dec patch
      = Protocols.RSOR.withDec ρ H key step' rep' proc reply dec' patch := by
  unfold Protocols.RSOR.withDec
  funext t
  refine StateT.ext fun log => ?_
  rcases t with (u | ⟨h, o⟩) | ⟨h, msg, o⟩
  · simp [Protocols.RSOR.oracle]
  · rw [Protocols.RSOR.oracle_process_run, Protocols.RSOR.oracle_process_run]
    by_cases hc : h = ρ ∧ o.1 = H
    · obtain ⟨rfl, ho⟩ := hc
      simp only [ho, and_self, ite_true, pure_bind, hstep o ho]
    · simp only [ite_eq_right hc]
  · rw [Protocols.RSOR.oracle_answer_run, Protocols.RSOR.oracle_answer_run]
    by_cases hc : h = ρ ∧ o.1 = H
    · obtain ⟨rfl, ho⟩ := hc
      simp only [ho, and_self, ite_true, map_pure, hrep msg o ho]
    · simp only [ite_eq_right hc]

omit cipher kdfS hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **A relay hands over the commands its keystream shows.** Whatever a relay with the keys
`t` answers for a packet whose tag is right, the commands in its answer are those the packet's
routing information parses to under the relay's keystream. -/
theorem procD_cmds {L : ℕ} (t : HopKeys) (D : HopKeys → Vector UInt8 L → Vector UInt8 L)
    (pkt : ByteArray) (cmds : List RoutingCommand)
    (h1 : ¬ pkt.size < 2 + nike.publicKeySize + geom.routingInfoLength + macLength)
    (hver : (pkt.extract 0 2).data = v0AD.data)
    (hmac : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector t.headerMAC)
        (pkt.extract 0 (2 + nike.publicKeySize + geom.routingInfoLength)))).data
      = (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength)
        (2 + nike.publicKeySize + geom.routingInfoLength + macLength)).data)
    (hparse : parseAll ((xorBytes (pkt.extract (2 + nike.publicKeySize)
          (2 + nike.publicKeySize + geom.routingInfoLength)
        ++ ⟨Array.replicate geom.perHopRoutingInfoLength 0⟩)
        (streamS.keystream (Util.Bytes.ofVector t.headerEncryption)
          (Util.Bytes.ofVector t.headerEncryptionIV)
          (pkt.extract (2 + nike.publicKeySize)
            (2 + nike.publicKeySize + geom.routingInfoLength)
          ++ (⟨Array.replicate geom.perHopRoutingInfoLength 0⟩ : ByteArray)).size)).extract 0
        geom.perHopRoutingInfoLength) = .ok cmds)
    (hnext : cmds.findSome? RSOR.nextHop = none)
    (r : Option ByteArray × Vector UInt8 32 × List RoutingCommand × Option ByteArray)
    (hr : procD nike macS streamS geom (fun _ => .ok t) D pkt = some r) : r.2.2.1 = cmds := by
  have key : procD nike macS streamS geom (fun _ => .ok t) D pkt = none
      ∨ ∃ p tg, procD nike macS streamS geom (fun _ => .ok t) D pkt = some (p, tg, cmds, none) := by
    unfold procD unwrapNIKEDec
    rw [dite_eq_right h1]
    simp only [hver, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      hmac, hparse]
    generalize hfs : List.findSome? _ cmds = o
    obtain rfl : o = none := hfs.symm.trans hnext
    dsimp only
    generalize hany : List.any cmds _ = sr
    by_cases hsz : (if (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength + macLength)
        pkt.size).size > 0 then blockDec D t (pkt.extract (2 + nike.publicKeySize +
        geom.routingInfoLength + macLength) pkt.size) else (pkt.extract (2 + nike.publicKeySize +
        geom.routingInfoLength + macLength) pkt.size)).size < geom.payloadTagLength
    · left
      simp only [hsz, ↓reduceIte]
      rfl
    · cases sr with
      | true =>
        right
        refine ⟨some (if (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength + macLength)
            pkt.size).size > 0 then blockDec D t (pkt.extract (2 + nike.publicKeySize +
            geom.routingInfoLength + macLength) pkt.size) else (pkt.extract (2 + nike.publicKeySize
            + geom.routingInfoLength + macLength) pkt.size)), (Primitives.Hash.Sha512.sha512_256
            (pkt.extract 2 (2 + nike.publicKeySize))), ?_⟩
        simp only [hsz, ↓reduceIte]
        rfl
      | false =>
        by_cases hz : ((if (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength +
            macLength) pkt.size).size > 0 then blockDec D t (pkt.extract (2 + nike.publicKeySize +
            geom.routingInfoLength + macLength) pkt.size) else (pkt.extract (2 + nike.publicKeySize
            + geom.routingInfoLength + macLength) pkt.size)).extract 0
            geom.payloadTagLength).data.all (· == 0) = true
        · right
          refine ⟨some ((if (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength +
              macLength) pkt.size).size > 0 then blockDec D t (pkt.extract (2 + nike.publicKeySize
              + geom.routingInfoLength + macLength) pkt.size) else (pkt.extract (2 +
              nike.publicKeySize + geom.routingInfoLength + macLength) pkt.size)).extract
              geom.payloadTagLength (if (pkt.extract (2 + nike.publicKeySize +
              geom.routingInfoLength + macLength) pkt.size).size > 0 then blockDec D t (pkt.extract
              (2 + nike.publicKeySize + geom.routingInfoLength + macLength) pkt.size) else
              (pkt.extract (2 + nike.publicKeySize + geom.routingInfoLength + macLength)
              pkt.size)).size), (Primitives.Hash.Sha512.sha512_256 (pkt.extract 2 (2 +
              nike.publicKeySize))), ?_⟩
          simp only [hsz, hz, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          rfl
        · left
          simp only [hsz, hz, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
          rfl
  rcases key with h | ⟨p, tg, h⟩
  · rw [h] at hr
    cases hr
  · rw [h] at hr
    cases hr
    rfl

omit cipher kdfS hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **A relay given a header and a payload hands over the commands the header parses to**,
when the header's tag is right. -/
theorem procD_cmds_append {L : ℕ} (t : HopKeys)
    (D : HopKeys → Vector UInt8 L → Vector UInt8 L) (H P : ByteArray)
    (cmds : List RoutingCommand) (hH : H.size = (2 + nike.publicKeySize + geom.routingInfoLength) +
        macLength)
    (hver : H.extract 0 2 = v0AD)
    (hmac : Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector t.headerMAC) (H.extract 0 (2 +
        nike.publicKeySize + geom.routingInfoLength)))
      = H.extract (2 + nike.publicKeySize + geom.routingInfoLength) ((2 + nike.publicKeySize +
          geom.routingInfoLength) + macLength))
    (hparse : parseAll ((xorBytes (H.extract (2 + nike.publicKeySize) (2 + nike.publicKeySize +
        geom.routingInfoLength)
        ++ ⟨Array.replicate geom.perHopRoutingInfoLength 0⟩)
        (streamS.keystream (Util.Bytes.ofVector t.headerEncryption)
          (Util.Bytes.ofVector t.headerEncryptionIV)
          (geom.routingInfoLength + geom.perHopRoutingInfoLength))).extract 0
        geom.perHopRoutingInfoLength) = .ok cmds)
    (hnext : cmds.findSome? RSOR.nextHop = none)
    (r : Option ByteArray × Vector UInt8 32 × List RoutingCommand × Option ByteArray)
    (hr : procD nike macS streamS geom (fun _ => .ok t) D (H ++ P) = some r) :
    r.2.2.1 = cmds := by
  have hz : (⟨Array.replicate geom.perHopRoutingInfoLength (0 : UInt8)⟩ : ByteArray).size
      = geom.perHopRoutingInfoLength := Array.size_replicate
  have ex : ∀ a b, b ≤ H.size → (H ++ P).extract a b = H.extract a b := fun a b hb =>
    Util.Bytes.extract_append_of_le H P hb
  have e4 : (H.extract (2 + nike.publicKeySize) (2 + nike.publicKeySize + geom.routingInfoLength)
      ++ (⟨Array.replicate geom.perHopRoutingInfoLength 0⟩ : ByteArray)).size
      = geom.routingInfoLength + geom.perHopRoutingInfoLength := by
    rw [ByteArray.size_append, ByteArray.size_extract, hz]
    omega
  exact procD_cmds nike macS streamS geom t D (H ++ P) cmds
    (by rw [ByteArray.size_append]; omega) (by rw [ex _ _ (by omega), hver])
    (by rw [ex _ _ (by omega), ex _ _ (by omega), hmac])
    (by rw [ex _ _ (by omega), e4]; exact hparse) hnext r hr

omit cipher kdfS hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **A relay given the last layer of a path hands over that hop's commands**, whatever they
are, when they name no next hop. The relay's keys give the layer's keystream and tag. -/
theorem procD_lastHdr_cmds {L : ℕ} (t : HopKeys) (D : HopKeys → Vector UInt8 L → Vector UInt8 L)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (filler : ByteArray) (path : Array PathHop) (i : ℕ) (P : ByteArray)
    (hi : i + 1 = path.size) (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops)
    (hfill : filler.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htag : ∀ m x, (tag m x).size = macLength) (hge : (ge i).size = nike.publicKeySize)
    (F : ByteArray) (hF : nikeFragment geom path ByteArray.empty i = .ok F)
    (hnull : ∀ c ∈ path[i]!.commands, c ≠ .null)
    (hnext : path[i]!.commands.findSome? RSOR.nextHop = none)
    (hksi : streamS.keystream (Util.Bytes.ofVector t.headerEncryption)
      (Util.Bytes.ofVector t.headerEncryptionIV)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) = ks i)
    (htagi : Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector t.headerMAC) (hdrMsg geom ks tag ge
        filler path i)) = tag i (hdrMsg geom ks tag ge filler path i))
    (r : Option ByteArray × Vector UInt8 32 × List RoutingCommand × Option ByteArray)
    (hr : procD nike macS streamS geom (fun _ => .ok t) D
      (layerHdr geom ks tag ge filler path i ++ P) = some r) :
    r.2.2.1 = path[i]!.commands := by
  obtain ⟨k, hk⟩ : ∃ k, geom.nrHops = i + 1 + k := ⟨geom.nrHops - (i + 1), by omega⟩
  have e1 : geom.routingInfoLength = (i + 1) * geom.perHopRoutingInfoLength
      + k * geom.perHopRoutingInfoLength := by
    rw [hrouting, hk, Nat.mul_comm, Nat.add_mul]
  have e2 : (i + 1) * geom.perHopRoutingInfoLength
      = i * geom.perHopRoutingInfoLength + geom.perHopRoutingInfoLength := Nat.succ_mul _ _
  have hjp : (i + 1) * geom.perHopRoutingInfoLength ≤ geom.routingInfoLength := by omega
  have hFs : F.size = geom.perHopRoutingInfoLength :=
    nikeFragment_size geom path _ i hnnh hle F hF
  have hB : (if geom.nrHops > path.size then filler else ByteArray.empty).size = k *
      geom.perHopRoutingInfoLength := by
    by_cases hg : geom.nrHops > path.size
    · rw [ite_eq_left hg, hfill, show geom.nrHops - path.size = k by omega]
    · rw [ite_eq_right hg, show k = 0 by omega, Nat.zero_mul]
      rfl
  have hPd : (if i > 0 then KEMSphinx.padAt geom ks (i - 1) else ByteArray.empty).size = i *
      geom.perHopRoutingInfoLength := padFront_size geom ks hks i hjp
  have hFB : F.size + (if geom.nrHops > path.size then filler else ByteArray.empty).size =
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (i + 1) *
      geom.perHopRoutingInfoLength) := by
    rw [hFs, hB]
    omega
  have hR : ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (i + 1) *
      geom.perHopRoutingInfoLength) + (if i > 0 then KEMSphinx.padAt geom ks (i - 1) else
      ByteArray.empty).size = geom.routingInfoLength := by
    rw [hPd]
    omega
  have hU : (ks i).size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (i + 1) *
      geom.perHopRoutingInfoLength) + (if i > 0 then KEMSphinx.padAt geom ks (i - 1) else
      ByteArray.empty).size + geom.perHopRoutingInfoLength := by
    rw [hks, hPd]
    omega
  have hm0 : (hdrMsg geom ks tag ge filler path i) = v0AD ++ ge i ++ (xorBytes (F ++ (if
      geom.nrHops > path.size then filler else ByteArray.empty)) ((ks i).extract 0
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (i + 1) *
      geom.perHopRoutingInfoLength)) ++ (if i > 0 then KEMSphinx.padAt geom ks (i - 1) else
      ByteArray.empty)) :=
    (hdrMsg_last geom ks tag ge filler path i hi F hF).trans ByteArray.append_assoc
  obtain ⟨b0, b1, -, -, b4, b5, b6⟩ := peel_bytes nike geom (ks i) (ge i) F (if geom.nrHops >
      path.size then filler else ByteArray.empty) (if i > 0 then KEMSphinx.padAt geom ks (i - 1)
      else ByteArray.empty) (tag i (hdrMsg geom ks tag ge filler path i))
    ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (i + 1) *
        geom.perHopRoutingInfoLength) hU hFB hR hge
  have hL0 : layerHdr geom ks tag ge filler path i
      = v0AD ++ ge i ++ (xorBytes (F ++ (if geom.nrHops > path.size then filler else
          ByteArray.empty)) ((ks i).extract 0 ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (i + 1) * geom.perHopRoutingInfoLength)) ++ (if i > 0
          then KEMSphinx.padAt geom ks (i - 1) else ByteArray.empty)) ++ tag i (hdrMsg geom ks tag
          ge filler path i) :=
    congrArg (· ++ tag i (hdrMsg geom ks tag ge filler path i)) hm0
  rw [htag i (hdrMsg geom ks tag ge filler path i)] at b5
  rw [hL0] at hr
  exact procD_cmds_append nike macS streamS geom t D _ P path[i]!.commands
    (by rw [ByteArray.size_append, b6, htag]) b0
    (by rw [b4, b5, ← hm0]; exact htagi)
    (by
      rw [hksi, peel_cmdBuf nike geom (ks i) (ge i) F (if geom.nrHops > path.size then filler
          else ByteArray.empty) _ _ _ hU hFB hFs hR hge]
      exact nikeFragment_parse_last geom path _ i hi hnull F hF) hnext r hr

omit macS kdfS streamS hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **A relay does not reply under the last layer of a path that ends in a reply command.** -/
theorem replyOf_join_reply {n : ℕ} (T : Vector UInt8 n) (U : ByteArray) (t : HopKeys)
    (y : Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (filler : ByteArray) (path : Array PathHop) (i : ℕ) (o : Onion geom)
    (hi : i + 1 = path.size) (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops)
    (hfill : filler.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htag : ∀ m x, (tag m x).size = macLength) (hge : (ge i).size = nike.publicKeySize)
    (F : ByteArray) (hF : nikeFragment geom path ByteArray.empty i = .ok F)
    (id : Vector UInt8 16) (hcmd : path[i]!.commands = [RoutingCommand.surbReply id])
    (hksi : ks i = U)
    (htagi : tag i (hdrMsg geom ks tag ge filler path i) = Util.Bytes.ofVector T)
    (ho : Util.Bytes.ofVector o.1 = layerHdr geom ks tag ge filler path i) (m : Msg geom) :
    replyOf cipher geom m (procD nike (Primitives.MAC.MAC.const T) (constStream U) geom
      (fun _ => .ok t) (fun _ _ => y) (join o)) = none := by
  have hksi' : (constStream U).keystream (Util.Bytes.ofVector t.headerEncryption)
      (Util.Bytes.ofVector t.headerEncryptionIV) (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) = ks i := by
    have h := Util.Bytes.extract_append_left (ks i) (⟨Array.replicate (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) 0⟩ : ByteArray)
    rw [hks i] at h
    rw [← hksi]
    exact h
  unfold join
  rw [ho]
  generalize hres : procD nike (Primitives.MAC.MAC.const T) (constStream U) geom
    (fun _ => .ok t) (fun _ _ => y)
    (layerHdr geom ks tag ge filler path i ++ Util.Bytes.ofVector o.2) = res
  cases res with
  | none => rfl
  | some r =>
    have hc := procD_lastHdr_cmds nike (Primitives.MAC.MAC.const T) (constStream U) geom t
      (fun _ _ => y) ks tag ge filler path i (Util.Bytes.ofVector o.2) hi hnnh hle hrouting hn
      hfill hks htag hge F hF
      (by
        rw [hcmd]
        intro c hc
        rw [List.mem_singleton] at hc
        rw [hc]
        intro hcon
        cases hcon)
      (by rw [hcmd]; rfl) hksi' htagi.symm r hres
    obtain ⟨p, tg, c, f⟩ := r
    dsimp only at hc
    rw [hc, hcmd]
    cases p <;> cases f <;> rfl

omit macS kdfS streamS hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **A relay does not reply under the last layer of a path to a recipient, when the block it
decrypts has no reply block**: its tag is not zero, or the byte after its tag is zero. -/
theorem replyOf_join_none {n : ℕ} (T : Vector UInt8 n) (U : ByteArray) (t : HopKeys)
    (y : Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (filler : ByteArray) (path : Array PathHop) (i : ℕ) (o : Onion geom)
    (hi : i + 1 = path.size) (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops)
    (hfill : filler.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htag : ∀ m x, (tag m x).size = macLength) (hge : (ge i).size = nike.publicKeySize)
    (F : ByteArray) (hF : nikeFragment geom path ByteArray.empty i = .ok F)
    (rc : Name) (hcmd : path[i]!.commands = [RoutingCommand.recipient rc])
    (hksi : ks i = U)
    (htagi : tag i (hdrMsg geom ks tag ge filler path i) = Util.Bytes.ofVector T)
    (ho : Util.Bytes.ofVector o.1 = layerHdr geom ks tag ge filler path i)
    (hL : 0 < geom.payloadTagLength + geom.forwardPayloadLength) (m : Msg geom)
    (hy : ¬ ((Util.Bytes.ofVector y).extract 0 geom.payloadTagLength).data.all (· == 0) = true
      ∨ ((Util.Bytes.ofVector y).extract geom.payloadTagLength
        (geom.payloadTagLength + geom.forwardPayloadLength)).get! 0 = 0) :
    replyOf cipher geom m (procD nike (Primitives.MAC.MAC.const T) (constStream U) geom
      (fun _ => .ok t) (fun _ _ => y) (join o)) = none := by
  rw [procD_join_last nike geom T U t y ks tag ge filler path i o hi hnnh hle hrouting hn hfill
    hks htag hge F hF
    (by
      rw [hcmd]
      intro c hc
      rw [List.mem_singleton] at hc
      rw [hc]
      intro hcon
      cases hcon)
    (by rw [hcmd]; rfl) (by rw [hcmd]; rfl) hksi htagi ho hL]
  by_cases hz : ((Util.Bytes.ofVector y).extract 0 geom.payloadTagLength).data.all (· == 0) = true
  · rw [ite_eq_left hz]
    rcases hy with h | h0
    · exact absurd hz h
    · exact ite_eq_right fun h => by
        rw [h0] at h
        exact absurd h.2 (by decide)
  · rw [ite_eq_right hz]
    rfl

omit nike macS kdfS streamS geom hvalid hmactag h16 in
/-- **A run of hops' payload encryptions from the last hop's block keeps that block's length.**
The last hop's encryption is given as the block `e`. -/
theorem encTrace_last_size (K : Array HopKeys) (n : ℕ) (init e : ByteArray) (m : ℕ)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (encTrace (Function.update (keysEnc cipher K) (n - 1) fun _ => e) n init m).size = e.size := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [encTrace_succ]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [Nat.sub_zero, Function.update_self]
    · rw [Function.update_of_ne (by omega)]
      exact (cipher.encrypt_size _ _ _).trans (ih hpos (by omega))

omit nike macS kdfS streamS geom hvalid hmactag h16 in
/-- **A run of hops' payload encryptions from the last hop's block loses nothing**, on blocks
of at least 16 bytes. -/
theorem encTrace_last_injective (K : Array HopKeys) (n : ℕ) (init e e' : ByteArray)
    (he : 16 ≤ e.size) (he' : 16 ≤ e'.size) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : encTrace (Function.update (keysEnc cipher K) (n - 1) fun _ => e) n init m = encTrace
        (Function.update (keysEnc cipher K) (n - 1) fun _ => e') n init m) : e = e' := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [encTrace_succ, encTrace_succ] at h
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [Nat.sub_zero, Function.update_self, Function.update_self] at h
      exact h
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h
      have h' := congrArg (cipher.decrypt (K[n - 1 - m]!).payloadEncryption.toArray
        (Util.Bytes.ofVector (K[n - 1 - m]!).headerEncryptionIV)) h
      change cipher.decrypt _ _ (cipher.encrypt _ _ _) = cipher.decrypt _ _ (cipher.encrypt _ _ _)
        at h'
      rw [cipher.roundTrip _ _ _ (by
          rw [encTrace_last_size cipher K n init e m hpos (by omega)]
          exact he),
        cipher.roundTrip _ _ _ (by
          rw [encTrace_last_size cipher K n init e' m hpos (by omega)]
          exact he')] at h'
      exact ih hpos (by omega) h'

omit nike macS kdfS streamS hvalid hmactag in
include h16 in
/-- **A uniform block stays uniform under a run of hops' payload encryptions.** -/
theorem evalDistEq_encTrace_last {δ : Type} (K : Array HopKeys) (n : ℕ) (init : ByteArray)
    (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (C : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → ProbComp δ) :
    ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun e => C
        (Util.Bytes.toVecN _
        (encTrace (Function.update (keysEnc cipher K) (n - 1) fun _ => Util.Bytes.ofVector e)
          n init m)))
      =ᵈ ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= C) := by
  refine KEMSphinx.evalDistEq_of_bijective (Finite.injective_iff_bijective.1 fun e e' h => ?_) C
  have hs : ∀ x : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)),
      (encTrace (Function.update (keysEnc cipher K) (n - 1) fun _ => Util.Bytes.ofVector x)
        n init m).size = geom.payloadTagLength + geom.forwardPayloadLength := fun x => by
    rw [encTrace_last_size cipher K n init _ m hm hmn, Util.Bytes.size_ofVector]
  have h' := congrArg Util.Bytes.ofVector h
  rw [Util.Bytes.ofVector_toVecN _ (hs e), Util.Bytes.ofVector_toVecN _ (hs e')] at h'
  have h2 := encTrace_last_injective cipher K n init _ _
    (by rw [Util.Bytes.size_ofVector]; exact h16) (by rw [Util.Bytes.size_ofVector]; exact h16)
    m hm hmn h'
  have h3 := congrArg (Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)) h2
  rwa [Util.Bytes.toVecN_ofVector, Util.Bytes.toVecN_ofVector] at h3

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The keystream of the last hop of one path that matches a keystream of the last hop of
another**: its head shifted by the difference of what the two last hops mask. -/
def lastShiftU (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ) (U : ByteArray) :
    ByteArray :=
  xorBytes (U.extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength)) (xorBytes (lastFrag geom path' J ++ (if geom.nrHops >
      path'.size then fil' else ByteArray.empty)) (lastFrag geom path J ++ (if geom.nrHops >
      path.size then fil else ByteArray.empty)))
    ++ U.extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)

omit cipher macS kdfS streamS hmactag h16 in
include hvalid in
set_option maxHeartbeats 2000000 in
/-- **Two headers that end at the same hop, the one at the shifted keystream.** When the hops
in front are the same, the bytes under the last hop's tag are the same, and with the same tag
there so is the header of every layer. -/
theorem lastHdr_shift (kf kf' : ℕ → ByteArray) (tg tg' : ℕ → ByteArray → ByteArray)
    (ge ge' : ℕ → ByteArray) (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ)
    (U : ByteArray) (hJ : J + 1 = path.size) (hJ' : J + 1 = path'.size)
    (hfront : ∀ m < J, kf m = kf' m ∧ tg m = tg' m ∧ ge m = ge' m) (hgeJ : ge J = ge' J)
    (hpath : ∀ i < J, path[i]!.commands = path'[i]!.commands ∧ path[i + 1]!.id = path'[i + 1]!.id)
    (hB : pathBuilds geom path 1) (hB' : pathBuilds geom path' 1)
    (hn : path.size ≤ geom.nrHops)
    (hfill : fil.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hfill' : fil'.size = (geom.nrHops - path'.size) * geom.perHopRoutingInfoLength)
    (hkf' : ∀ k,
        (kf' k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hU : U.size =
        (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htg : ∀ i m, (tg i m).size = macLength) (htg' : ∀ i m, (tg' i m).size = macLength)
    (hge : (ge J).size = nike.publicKeySize) :
    (∀ tag tag' : ℕ → ByteArray → ByteArray,
      hdrMsg geom (Function.update kf J (lastShiftU geom fil fil' path path' J U)) tag ge fil path J
        = hdrMsg geom (Function.update kf' J U) tag' ge' fil' path' J)
    ∧ ∀ (T : ByteArray), T.size = macLength → ∀ i, i ≤ J →
      layerHdr geom (Function.update kf J (lastShiftU geom fil fil' path path' J U))
          (Function.update tg J fun _ => T) ge fil path i
        = layerHdr geom (Function.update kf' J U) (Function.update tg' J fun _ => T) ge' fil'
          path' i := by
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨Fa, hFa⟩ := pathBuilds_fragment geom path hB
  rw [show path.size - 1 = J by omega] at hFa
  have hF : nikeFragment geom path ByteArray.empty J = .ok (lastFrag geom path J) := by
    unfold lastFrag
    rw [hFa]
  obtain ⟨Fb, hFb⟩ := pathBuilds_fragment geom path' hB'
  rw [show path'.size - 1 = J by omega] at hFb
  have hF' : nikeFragment geom path' ByteArray.empty J = .ok (lastFrag geom path' J) := by
    unfold lastFrag
    rw [hFb]
  have hX : (lastFrag geom path J ++ (if geom.nrHops > path.size then fil else
      ByteArray.empty)).size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) :=
    lastContent_size geom _ _ _ _ hJ hnnh (by omega) hrouting hn hfill hF
  have hX' : (lastFrag geom path' J ++ (if geom.nrHops > path'.size then fil' else
      ByteArray.empty)).size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
      geom.perHopRoutingInfoLength) :=
    lastContent_size geom _ _ _ _ hJ' hnnh (by omega) hrouting (by omega) hfill' hF'
  have hHD : (xorBytes (U.extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J +
      1) * geom.perHopRoutingInfoLength)) (xorBytes (lastFrag geom path' J ++ (if geom.nrHops >
      path'.size then fil' else ByteArray.empty)) (lastFrag geom path J ++ (if geom.nrHops >
      path.size then fil else ByteArray.empty)))).size = ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength) := by
    rw [Cryptlib.Protocols.Sphinx.Common.size_xorBytes, ByteArray.size_extract, hU]
    omega
  have hks2 : ∀ k, ((Function.update kf' J U) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = J
    · rw [hk, Function.update_self]
      exact hU
    · rw [Function.update_of_ne hk]
      exact hkf' k
  have hM : ∀ tag tag' : ℕ → ByteArray → ByteArray,
      hdrMsg geom (Function.update kf J (lastShiftU geom fil fil' path path' J U)) tag ge fil path J
        = hdrMsg geom (Function.update kf' J U) tag' ge' fil' path' J := fun tag tag' =>
    hdrMsg_shift_last geom _ _ tag tag' ge ge' fil fil' path path' J hJ hJ' _ _ hF hF' hX hX' hks2
      hgeJ (fun m hm => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hfront m hm).1)
      (by
        rw [Function.update_self, Function.update_self]
        have h := Util.Bytes.extract_append_left (xorBytes (U.extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (J + 1) * geom.perHopRoutingInfoLength)) (xorBytes
            (lastFrag geom path' J ++ (if geom.nrHops > path'.size then fil' else ByteArray.empty))
            (lastFrag geom path J ++ (if geom.nrHops > path.size then fil else ByteArray.empty))))
          (U.extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (J + 1) *
              geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
        rw [hHD] at h
        exact h)
  refine ⟨hM, fun T hT i hi => ?_⟩
  have htgT : ∀ i m, ((Function.update tg J fun _ => T) i m).size = macLength := fun i m => by
    by_cases hk : i = J
    · rw [hk, Function.update_self]
      exact hT
    · rw [Function.update_of_ne hk]
      exact htg i m
  have htgT' : ∀ i m, ((Function.update tg' J fun _ => T) i m).size = macLength := fun i m => by
    by_cases hk : i = J
    · rw [hk, Function.update_self]
      exact hT
    · rw [Function.update_of_ne hk]
      exact htg' i m
  exact (layerHdr_front nike geom _ _ _ _ ge ge' fil fil' path path' J (by omega) (by omega)
    (fun i hi => ⟨by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hfront i hi).1, by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact (hfront i hi).2.1, (hfront i hi).2.2, (hpath i hi).1, (hpath i hi).2⟩)
    (hM _ _) (by rw [Function.update_self, Function.update_self])
    (by
      rw [show path.size - J = 1 by omega]
      exact (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path 1).trans hB)
    (by
      rw [show path'.size - J = 1 by omega]
      exact (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path' 1).trans hB')
    hnnh (by omega) hn (by omega) hfill hfill' htgT htgT' hge (hgeJ ▸ hge)).2 i hi

omit cipher macS kdfS streamS hmactag h16 in
include hvalid in
set_option maxHeartbeats 2000000 in
/-- **The header of the first and of the last layer of a path has a header's length.** -/
theorem layerHdr_size_end (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray)
    (ge : ℕ → ByteArray) (fil : ByteArray) (path : Array PathHop) (J i : ℕ)
    (hi : i = 0 ∨ i = J) (hJ : J + 1 = path.size) (hcmd : 0 < J → path[0]!.commands = [])
    (hn : path.size ≤ geom.nrHops)
    (hfill : fil.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = geom.routingInfoLength + geom.perHopRoutingInfoLength)
    (htag : ∀ m x, (tag m x).size = macLength) (hge : ∀ k, (ge k).size = nike.publicKeySize)
    (hB : pathBuilds geom path path.size) :
    (layerHdr geom ks tag ge fil path i).size = geom.headerLength := by
  obtain ⟨hnnh, hper, hrouting, hhdr, -⟩ := id hvalid
  have had : adLength = 2 := rfl
  have hTr : (nikeHdrTrace geom ks tag ge fil path path.size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path path.size).trans hB
  have hM : (hdrMsg geom ks tag ge fil path i).size
      = 2 + nike.publicKeySize + geom.routingInfoLength := by
    by_cases hiJ : i = J
    · subst hiJ
      obtain ⟨F, hF⟩ := pathBuilds_fragment geom path
        (nikeHdrTrace_isSome_of_le geom _ _ _ _ path 1 i (by
          rw [show 1 + i = path.size by omega]
          exact hB))
      rw [show path.size - 1 = i by omega] at hF
      exact hdrMsg_size_last nike geom ks tag ge fil path i hJ hnnh (by omega) hrouting hn hfill
        hks (hge i) F hF
    · have h0 : i = 0 := by
        rcases hi with h | h
        · exact h
        · exact absurd h hiJ
      subst h0
      exact hdrMsg_size nike geom ks tag ge fil path 0 (by omega) hnnh (by omega) hrouting hn
        hfill hks htag (hcmd (by omega)) hTr (hge 0)
  unfold layerHdr
  rw [ByteArray.size_append, htag, hM]
  omega

omit h16 in
include hvalid hmactag in
set_option maxHeartbeats 2000000 in
/-- **The first and the last layer of an onion whose last hop's keystream, tag and encrypted
block are given, in closed form**: the header of that layer of the header function, and the
block the hops from that layer on left. -/
theorem onionOfStream_end (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (a : ByteArray) (K : List HopKeys) (j : ℕ) (U tg e : ByteArray)
    (hj : j + 1 = (RSOR.path nike q.fwd [.recipient q.receiver]).size) (hjk : j ≤ K.length)
    (hU : U.size = geom.routingInfoLength + geom.perHopRoutingInfoLength)
    (htg : tg.size = macLength) (he : 16 ≤ e.size) (ha : a.size = nike.publicKeySize)
    (hb : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength)
    (hB : pathBuilds geom (RSOR.path nike q.fwd [.recipient q.receiver]) (RSOR.path nike q.fwd
        [.recipient q.receiver]).size) (i : ℕ) (hi : i = 0 ∨ i = j) :
    onionOfStream nike cipher macS kdfS streamS geom i q r a K j U tg e
      = (Util.Bytes.toVecN _ (layerHdr geom (Function.update (keysKs geom streamS K.toArray) j U)
          (Function.update (keysTag macS K.toArray) j fun _ => tg) (blindElem nike a K.toArray)
          (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient q.receiver]) r.1) (RSOR.path
          nike q.fwd [.recipient q.receiver]) i),
        Util.Bytes.toVecN _ (encTrace (Function.update (keysEnc cipher K.toArray) j fun _ => e)
            (RSOR.path nike q.fwd [.recipient q.receiver]).size ((⟨Array.replicate
            geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body nike macS kdfS streamS geom q r)
            ((RSOR.path nike q.fwd [.recipient q.receiver]).size - i))) := by
  obtain ⟨-, -, hrouting, -⟩ := id hvalid
  have hsz := RSOR.path_size nike q.fwd [.recipient q.receiver]
  have hTr : (nikeHdrTrace geom (Function.update (keysKs geom streamS K.toArray) j U)
      (Function.update (keysTag macS K.toArray) j fun _ => tg) (blindElem nike a K.toArray)
      (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient q.receiver]) r.1) (RSOR.path nike
      q.fwd [.recipient q.receiver]) (RSOR.path nike q.fwd [.recipient q.receiver]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike q.fwd [.recipient q.receiver])
        (RSOR.path nike q.fwd [.recipient q.receiver]).size).trans hB
  rw [onionOfStream_eq_layerFn nike cipher macS kdfS streamS geom i q r a K j U tg e hvalid hmactag
      (by rcases hi with h | h <;> omega) (by omega) hjk hU htg he ha,
    layerFn_eq nike macS kdfS streamS geom q r _ _ _ _ i hb hTr]
  refine split_append_bytes geom _ _ (layerHdr_size_end nike geom hvalid _ _ _ _ (RSOR.path nike
      q.fwd [.recipient q.receiver]) j i hi hj
    (fun h0 => by
      rw [RSOR.path_getElem! nike q.fwd _ 0 (by omega)]
      exact ite_eq_right (by omega))
    (le_of_eq_of_le hsz q.fwd.length_le)
    (filler_size nike geom hrouting _ _)
    (fun k => by
      by_cases hk : k = j
      · rw [hk, Function.update_self]
        exact hU
      · rw [Function.update_of_ne hk]
        exact streamS.keystream_size _ _ _)
    (fun m x => by
      by_cases hk : m = j
      · rw [hk, Function.update_self]
        exact htg
      · rw [Function.update_of_ne hk]
        exact (Util.Bytes.size_ofVector _).trans hmactag)
    (fun k => (blindElem_size nike _ _ k).trans ha) hB)

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- The shifted keystream has a keystream's length. -/
theorem lastShiftU_size (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ)
    (U : ByteArray) (hU : U.size = geom.routingInfoLength + geom.perHopRoutingInfoLength) :
    (lastShiftU geom fil fil' path path' J U).size
      = geom.routingInfoLength + geom.perHopRoutingInfoLength := by
  unfold lastShiftU
  rw [ByteArray.size_append, Cryptlib.Protocols.Sphinx.Common.size_xorBytes,
    ByteArray.size_extract, ByteArray.size_extract, hU]
  omega

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The header of a layer of the reply's packet is that layer of the header function, when
the header builds. -/
theorem backHdrFn_some (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) (i : ℕ)
    (h : (nikeHdrTrace geom ks tag ge (RSOR.filler nike geom (RSOR.path nike q.back [.surbReply
      r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) (RSOR.path nike q.back
      [.surbReply r.2.2.2]).size).isSome) :
    backHdrFn nike geom q r ks tag ge i
      = Util.Bytes.toVecN _ (layerHdr geom ks tag ge (RSOR.filler nike geom (RSOR.path nike
        q.back [.surbReply r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) i) := by
  unfold backHdrFn
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht]

/-- A draw with the challenger's own draws replaced. -/
def swapSet {names : Role → Name} {Oth Oth' : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) (o : Oth') :
    PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth' A :=
  ⟨D.k, D.keys, D.c, D.st, D.log, o, D.d⟩

/-- **The sender's keystream for the fresh onion that matches a keystream for the onion built
like a reply layer**: its head shifted by the difference of what the two last hops mask. -/
def swapShift {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (U : KEMSphinx.Keystream geom) :
    KEMSphinx.Keystream geom :=
  Util.Bytes.toVecN _ (lastShiftU geom (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler
      nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1]) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U))

/-- The fresh onion's first payload: the ideal cipher's block under the hops in front of the
sender. -/
def swapPayF {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) :=
  Util.Bytes.toVecN _ (encTrace (Function.update (keysEnc cipher (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)
    fun _ => Util.Bytes.ofVector u) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
        x.2.2.o.2.2.1]).size ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body
        nike macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1) x.2.2.o.2.2.2)
        ((RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size - 0))

/-- The draws of the world with the onion built like a reply layer that go with a draw of the
world with the fresh onion: the same randomness for the onion sent on, and the payload `b`. -/
def swapToReply {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (b : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom ×
        (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))) A :=
  (x.1, x.2.1, swapSet nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2 (x.2.2.o.1,
      (x.2.2.o.2.2.2, b)))

/-- The draws on which the two worlds show the same: the fresh onion's payload has a
payload's length, and both headers build. -/
def swapGood {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) : Prop :=
  (RSOR.body nike macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1)
      x.2.2.o.2.2.2).size = geom.forwardPayloadLength
    ∧ pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
        x.2.2.o.2.2.1]) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
        x.2.2.o.2.2.1]).size ∧ pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]).size

set_option maxHeartbeats 4000000 in
/-- **The two worlds from a uniform keystream at the sender show the same.** The world with
the fresh onion, at the sender's keystream with its head shifted, has the bytes under the
sender's tag and the view of the world with the onion built like a reply layer, with the
fresh onion's block under the hops in front as the payload sent on. -/
theorem swapView_shift {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (U : KEMSphinx.Keystream geom) (u u' : (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength)))
    (hg : swapGood nike cipher macS kdfS streamS geom hvalid hmactag h16 x) :
    swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapShift nike cipher macS
        kdfS streamS geom hvalid hmactag h16 x U) = swapReplyMS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
        (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U
      ∧ swapFreshViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapShift nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x U) u = swapReplyViewS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom
          hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
          u)) U u' := by
  obtain ⟨hbody, hBF, hBR⟩ := hg
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  have hlen : 0 < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
    List.length_pos_iff.2 (x.2.2.c.req.back.drop_ne x.2.2.c.pos.isLt)
  have hszF : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size
      = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := RSOR.path_size nike _ _
  have hszR : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]).size = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
      RSOR.path_size nike _ _
  have hJ0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length - 1 := rfl
  have hJF : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) + 1 = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1]).size := by omega
  have hJR : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) + 1 = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]).size := by omega
  have hUs : (Util.Bytes.ofVector U).size
      = geom.routingInfoLength + geom.perHopRoutingInfoLength := Util.Bytes.size_ofVector _
  have hkf : ∀ k, (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray k).size
      = geom.routingInfoLength + geom.perHopRoutingInfoLength :=
    fun k => streamS.keystream_size _ _ _
  have htg : ∀ i m, (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have ha : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray 0).size = nike.publicKeySize :=
      Util.Bytes.size_ofVector _
  have hge : ∀ k, ((blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans ha
  have hB1F : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
      x.2.2.o.2.2.1]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) 1 (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (by
    rw [show 1 + (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) = (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size by omega]
    exact hBF)
  have hB1R : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) 1 (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (by
    rw [show 1 + (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) = (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]).size by omega]
    exact hBR)
  have hJlt : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
    lt_of_eq_of_lt hJ0 (Nat.sub_one_lt (Nat.ne_of_gt hlen))
  have hpath : ∀ i < (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2), (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1])[i]!.commands = (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2])[i]!.commands
      ∧ (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1])[i + 1]!.id
          = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2])[i
          + 1]!.id := fun i hi => by
    have hiR : i < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := lt_trans hi hJlt
    have hi1R : i + 1 < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := lt_of_le_of_lt
        (Nat.succ_le_of_lt hi) hJlt
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ i hiR, RSOR.path_getElem!
        nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ i hiR,
      RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (i + 1) hi1R,
          RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (i + 1) hi1R]
    exact ⟨(ite_eq_right (Nat.ne_of_lt hi1R)).trans (ite_eq_right (Nat.ne_of_lt hi1R)).symm, rfl⟩
  obtain ⟨hM, hL⟩ := lastHdr_shift nike geom hvalid (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (keysKs geom
          streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (keysTag macS
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (keysTag macS (drawKeys nike
            cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
            (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
            (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
        x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1)
        (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (RSOR.path
        nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) (Util.Bytes.ofVector U)  hJF hJR (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl hpath
            hB1F hB1R (le_of_eq_of_le hszF (x.2.2.c.req.back.drop x.2.2.c.pos).length_le)
    (filler_size nike geom hrouting _ _) (filler_size nike geom hrouting _ _) hkf hUs htg htg
        (hge (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2))
  have hSh : Util.Bytes.ofVector (swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U)
      = lastShiftU geom (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
          [.recipient x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path nike
          (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1)
          (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1])
          (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2])
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2) (Util.Bytes.ofVector U) :=
    Util.Bytes.ofVector_toVecN _ (lastShiftU_size geom _ _ _ _ _ _ hUs)
  have hMS : swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapShift nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x U) = swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U := by
    unfold swapFreshMS swapReplyMS onionMsgStream
    rw [hSh]
    exact hM _ _
  refine ⟨hMS, ?_⟩
  have hlenK : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).length
      = (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) x.2.2).size := by
    unfold drawKeys
    exact hopKeysWith_length nike kdfS _ _ _ _ _
  have hjk : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) ≤ (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
      default) default).length :=
    le_of_lt (lt_of_lt_of_eq (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2) hlenK.symm)
  have hTs : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapFreshMS nike cipher macS
      kdfS streamS geom hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x U)))).size = macLength := (Util.Bytes.size_ofVector _).trans hmactag
  have he : 16 ≤ (Util.Bytes.ofVector u).size := by
    rw [Util.Bytes.size_ofVector]
    exact h16
  have e0 := onionOfStream_end nike cipher macS kdfS streamS geom hvalid hmactag
      (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1) x.2.2.o.2.2.2 (groupElem nike (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2)
    (Util.Bytes.ofVector (swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U))
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapFreshMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)))) (Util.Bytes.ofVector u) hJF hjk
    (Util.Bytes.size_ofVector _) hTs he ha hbody hBF 0 (Or.inl rfl)
  have eL := onionOfStream_end nike cipher macS kdfS streamS geom hvalid hmactag
      (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1) x.2.2.o.2.2.2 (groupElem nike (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2)
    (Util.Bytes.ofVector (swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U))
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapFreshMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)))) (Util.Bytes.ofVector u) hJF hjk
    (Util.Bytes.size_ofVector _) hTs he ha hbody hBF ((x.2.2.c.swapReq x.2.2.o.2.1
        x.2.2.o.2.2.1).fwd.hops.length - 1) (Or.inr rfl)
  have hTrR : (nikeHdrTrace geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2)
      (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default)
      default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16
      x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x u)).1) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) (drawKeys
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]).size).trans hBR
  have r0 := backHdrFn_some nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c) ((default, (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u)).2.2.o.2.1.1, default, (swapToReply nike cipher macS
      kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x u)).2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom) (Function.update (keysKs geom
      streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) fun _ => (Util.Bytes.ofVector (macS.mac
      (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).1) (swapReplyMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher
      macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x u)).2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) 0 hTrR
  have rL := backHdrFn_some nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c) ((default, (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u)).2.2.o.2.1.1, default, (swapToReply nike cipher macS
      kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x u)).2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom) (Function.update (keysKs geom
      streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) fun _ => (Util.Bytes.ofVector (macS.mac
      (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).1) (swapReplyMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher
      macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x u)).2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (((swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u)).2.2.c.req.back.drop (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c.pos).hops.length
      - 1) hTrR
  unfold swapFreshViewS swapReplyViewS
  rw [e0, eL, r0, rL, hSh, hMS]
  exact congrArg₂ (fun h0 hL : ByteArray =>
    Protocols.RSOR.BackwardChallenge.world1With (S := 𝒮) x.2.2.c
      (RSOR.form nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.first)
      (Protocols.RSOR.BackwardChallenge.ownAt x.2.2.c x.2.2.o.1)
      (Protocols.RSOR.BackwardChallenge.exitAt x.2.2.c x.2.2.o.1)
      (Util.Bytes.toVecN _ h0, swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)
          (Util.Bytes.toVecN _ hL))
    (hL _ ((Util.Bytes.size_ofVector _).trans hmactag) 0 (Nat.zero_le _))
    (hL _ ((Util.Bytes.size_ofVector _).trans hmactag) (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
        cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (le_refl _))

set_option maxHeartbeats 8000000 in
/-- **The two games from a uniform keystream at the sender are the same run.** On the good
draws, the game with the fresh onion at the shifted keystream is the game with the onion built
like a reply layer on the draws that go with it, whatever blocks the latter's cipher answers
with: the sender refuses the one header it would answer, and replies to nothing under it. This
needs the block a changed payload is decrypted to not to begin with the zero tag. -/
theorem swapRun_shift {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (U : KEMSphinx.Keystream geom)
    (u v u' v' : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (hg : swapGood
        nike cipher macS kdfS streamS geom hvalid hmactag h16 x)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
            nike cipher macS kdfS streamS geom hvalid hmactag h16) x (swapShift nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x U) u v
      = propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
            nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapToReply nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
            hvalid hmactag h16 x u)) U u' v' := by
  obtain ⟨hMS, hV⟩ := swapView_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U u u'
      hg
  obtain ⟨hbody, hBF, hBR⟩ := hg
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  have hlen : 0 < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
    List.length_pos_iff.2 (x.2.2.c.req.back.drop_ne x.2.2.c.pos.isLt)
  have hszF : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size
      = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := RSOR.path_size nike _ _
  have hszR : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]).size = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
      RSOR.path_size nike _ _
  have hJ0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length - 1 := rfl
  have hJlt : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
    lt_of_eq_of_lt hJ0 (Nat.sub_one_lt (Nat.ne_of_gt hlen))
  have hJF : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) + 1 = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1]).size := by omega
  have hJR : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) + 1 = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]).size := by omega
  have hJ1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) + 1 = (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length :=
      hJF.trans hszF
  have hUs : (Util.Bytes.ofVector U).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)
      := Util.Bytes.size_ofVector _
  have hkf : ∀ k, (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    fun k => streamS.keystream_size _ _ _
  have htg : ∀ i m, (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have ha : (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray 0).size = nike.publicKeySize :=
      Util.Bytes.size_ofVector _
  have hge : ∀ k, ((blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans ha
  have hB1F : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
      x.2.2.o.2.2.1]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) 1 (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (by
    rw [show 1 + (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) = (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size by omega]
    exact hBF)
  have hB1R : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) 1 (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (by
    rw [show 1 + (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) = (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]).size by omega]
    exact hBR)
  have hpath : ∀ i < (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2), (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1])[i]!.commands = (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2])[i]!.commands
      ∧ (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1])[i + 1]!.id
          = (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2])[i
          + 1]!.id := fun i hi => by
    have hiR : i < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := lt_trans hi hJlt
    have hi1R : i + 1 < (x.2.2.c.req.back.drop x.2.2.c.pos).hops.length := lt_of_le_of_lt
        (Nat.succ_le_of_lt hi) hJlt
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ i hiR, RSOR.path_getElem!
        nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ i hiR,
      RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (i + 1) hi1R,
          RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (i + 1) hi1R]
    exact ⟨(ite_eq_right (Nat.ne_of_lt hi1R)).trans (ite_eq_right (Nat.ne_of_lt hi1R)).symm, rfl⟩
  have hSh : (Util.Bytes.ofVector (swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16
      x U)) = lastShiftU geom (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path
      nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1)
      (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (RSOR.path
      nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) (Util.Bytes.ofVector U) :=
    Util.Bytes.ofVector_toVecN _ (lastShiftU_size geom _ _ _ _ _ _ hUs)
  obtain ⟨FF, hFF⟩ := pathBuilds_fragment geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1]) hB1F
  rw [show (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size - 1
      = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) from (congrArg (· - 1) hszF).trans hJ0.symm] at hFF
  obtain ⟨FR, hFR⟩ := pathBuilds_fragment geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]) hB1R
  rw [show (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]).size - 1 = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) x.2.2) from (congrArg (· - 1) hszR).trans hJ0.symm] at hFR
  have hnF : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size ≤
      geom.nrHops := le_of_eq_of_le hszF (x.2.2.c.req.back.drop x.2.2.c.pos).length_le
  have hnR : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2]).size ≤ geom.nrHops := le_of_eq_of_le hszR (x.2.2.c.req.back.drop
      x.2.2.c.pos).length_le
  have hfillF : (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.recipient x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1).size = (geom.nrHops - (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]).size) *
      geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hfillR : (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1).size = (geom.nrHops - (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]).size) *
      geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hksU : ∀ k, ((Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U))
      k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2)
    · rw [hk, Function.update_self]
      exact hUs
    · rw [Function.update_of_ne hk]
      exact hkf k
  have hksH : ∀ k, ((Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (lastShiftU geom
      (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
      x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1)
      (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (RSOR.path
      nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) (Util.Bytes.ofVector U))) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2)
    · rw [hk, Function.update_self]
      exact lastShiftU_size geom _ _ _ _ _ _ hUs
    · rw [Function.update_of_ne hk]
      exact hkf k
  have hTsz : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u))
      U))).size = macLength := (Util.Bytes.size_ofVector _).trans hmactag
  have htgT : ∀ m y, ((Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U)))) m
      y).size = macLength := fun m y => by
    by_cases hk : m = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2)
    · rw [hk, Function.update_self]
      exact hTsz
    · rw [Function.update_of_ne hk]
      exact htg m y
  have hMsz : (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)) U).size = (2 + nike.publicKeySize + geom.routingInfoLength) :=
    hdrMsg_size_last nike geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) (Util.Bytes.ofVector U)) (keysTag macS (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
        (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) hJR hnnh
      (by omega) hrouting hnR hfillR hksU (hge (drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
          macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)) FR hFR
  have hcut : Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
      geom.routingInfoLength) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16
      (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher
      macS kdfS streamS geom hvalid hmactag h16 x u)) U)) = (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U) :=
    Util.Bytes.ofVector_toVecN _ hMsz
  have hTagIndep : hdrMsg geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) = (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U) :=
    (hdrMsg_last geom _ _ _ _ _ _ hJR FR hFR).trans (hdrMsg_last geom _ _ _ _ _ _ hJR FR hFR).symm
  have hLRval : (layerHdr geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)) = (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U) ++
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U))) := by
    unfold layerHdr
    rw [Function.update_self, hTagIndep]
  have hcmd0R : 0 < (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2) → (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2])[0]!.commands = [] := fun h0 => by
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ 0 hlen]
    exact ite_eq_right (Nat.ne_of_lt (lt_of_lt_of_eq (Nat.succ_lt_succ h0) hJ1))
  have hsizeR : (layerHdr geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default)
      default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
      [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)).size = geom.headerLength :=
    layerHdr_size_end nike geom hvalid _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (Or.inr rfl)
        hJR hcmd0R hnR hfillR
      hksU htgT hge hBR
  have hTrR : (nikeHdrTrace geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2)
      (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default)
      default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16
      x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x u)).1) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) (drawKeys
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
      x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]).size).trans hBR
  have rL := backHdrFn_some nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c) ((default, (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u)).2.2.o.2.1.1, default, (swapToReply nike cipher macS
      kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x u)).2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom) (Function.update (keysKs geom
      streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x u)).2.2) fun _ => (Util.Bytes.ofVector (macS.mac
      (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).1) (swapReplyMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher
      macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x u)).2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply
      nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
      streamS geom hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u))) default) default).toArray) (((swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      u)).2.2.c.req.back.drop (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c.pos).hops.length
      - 1) hTrR
  have hH : Util.Bytes.toVecN geom.headerLength ((swapReplyMS nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U) ++
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U))))
      = backHdrFn nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c) ((default, (swapToReply
          nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x u)).2.2.o.2.1.1, default, (swapToReply nike cipher macS
          kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
          hvalid hmactag h16 x u)).2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom) (Function.update
          (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
          hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x u)).2.2) (Util.Bytes.ofVector U)) (Function.update
          (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
          hmactag h16 x u))) default) default).toArray) (drawPos nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (swapToReply nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x u)).2.2) fun _ => (Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
          (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).1) (swapReplyMS
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
          hmactag h16 x u)) U)))) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) (drawKeys nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
          (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
          names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default) default).toArray 0)
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default) default).toArray)
          (((swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
          cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c.req.back.drop (swapToReply
          nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x u)).2.2.c.pos).hops.length - 1) :=
    (congrArg (Util.Bytes.toVecN geom.headerLength) hLRval.symm).trans rL.symm
  have hLsh := (lastHdr_shift nike geom hvalid (keysKs geom streamS (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (keysKs geom streamS (drawKeys nike
          cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x) default) default).toArray) (keysTag macS (drawKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (keysTag macS (drawKeys nike
            cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
            (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
            (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
        x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1)
        (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (RSOR.path
        nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) (Util.Bytes.ofVector U)  hJF hJR (fun _ _ => ⟨rfl, rfl, rfl⟩) rfl hpath
            hB1F hB1R hnF hfillF hfillR hkf hUs htg htg (hge (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2))).2
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U)))
        hTsz (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) (le_refl _)
  have hcmdF : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient
      x.2.2.o.2.2.1])[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2)]!.commands = [RoutingCommand.recipient x.2.2.o.2.2.1] := by
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) hJlt]
    exact ite_eq_left hJ1
  have hcmdR : (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply
      x.2.2.o.2.2.2.2.2.2])[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2.2)]!.commands = [RoutingCommand.surbReply x.2.2.o.2.2.2.2.2.2]
      := by
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.drop x.2.2.c.pos) _ (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) hJlt]
    exact ite_eq_left hJ1
  have hL0 : 0 < geom.payloadTagLength + geom.forwardPayloadLength :=
    lt_of_lt_of_le (by decide) h16
  unfold propStrRun propStrTag
  rw [hMS, hV, hcut]
  refine congrArg (fun (impl : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp)) => (simulateQ impl
    (A.guess x.2.2.st (swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag h16
        (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher
        macS kdfS streamS geom hvalid hmactag h16 x u)) U u').onion)).run' x.2.2.log) ?_
  refine withDec_eq_of_patch Role.sender _ _ _ _ _ _ _ _ _ _ _ (fun o ho => ?_)
    (fun msg o ho => ?_)
  · have hc : Role.sender = Role.sender
        ∧ o.1 = backHdrFn nike geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c) ((default, (swapToReply
            nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
            streamS geom hvalid hmactag h16 x u)).2.2.o.2.1.1, default, (swapToReply nike cipher
            macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS
            geom hvalid hmactag h16 x u)).2.2.o.2.1.2.2.2) : RSOR.Randomness nike geom)
            (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default) default).toArray)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
            (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2)
            (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
            := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default) default).toArray)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x
            (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2) fun _ =>
            (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector (swapToReply nike cipher macS kdfS
            streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
            hmactag h16 x u)).1) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U)))) (blindElem nike (groupElem
            nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
            hvalid hmactag h16 x u)).2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
            cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapToReply nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom
            hvalid hmactag h16 x u))) default) default).toArray 0) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
            := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u))) default) default).toArray)
            (((swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x u)).2.2.c.req.back.drop (swapToReply
            nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS
            streamS geom hvalid hmactag h16 x u)).2.2.c.pos).hops.length - 1) := ⟨rfl, ho.trans hH⟩
    unfold swapReplyViewS Protocols.RSOR.BackwardChallenge.world1With
    dsimp only
    exact (ite_pos_inst _ hc).trans (ite_pos_inst _ hc).symm
  · have hpass : ∀ X, (swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag h16
      (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike cipher
      macS kdfS streamS geom hvalid hmactag h16 x u)) U u').patch.reply Role.sender msg o X = X :=
      fun X => by
        unfold swapReplyViewS Protocols.RSOR.BackwardChallenge.world1With
        dsimp only
        exact ite_neg_inst _ (fun h => by cases h.1)
    refine (hpass _).trans (Eq.trans ?_ (hpass _).symm)
    have hoR : Util.Bytes.ofVector o.1 = (layerHdr geom (Function.update (keysKs geom streamS
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U)) (Function.update
        (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) fun _ =>
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U))))
        (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2)) :=
      (congrArg Util.Bytes.ofVector (ho.trans
        (congrArg (Util.Bytes.toVecN geom.headerLength) hLRval.symm))).trans
        (Util.Bytes.ofVector_toVecN _ hsizeR)
    have hyF : ∀ y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)), ¬
        ((Util.Bytes.ofVector (if y = u then swapFreshPlainS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U) else v)).extract 0 geom.payloadTagLength).data.all (· == 0)
          = true
        ∨ ((Util.Bytes.ofVector (if y = u then swapFreshPlainS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
            U) else v)).extract geom.payloadTagLength
          (geom.payloadTagLength + geom.forwardPayloadLength)).get! 0 = 0 := fun y => by
      by_cases hou : y = u
      · right
        rw [ite_eq_left hou]
        have hz : (⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray).size
            = geom.payloadTagLength := Array.size_replicate
        have hex := Util.Bytes.extract_append_right
          (⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
          (RSOR.body nike macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1)
              x.2.2.o.2.2.2)
        rw [hz, hbody] at hex
        unfold swapFreshPlainS
        rw [onionBlock_last nike cipher macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1
            x.2.2.o.2.2.1) x.2.2.o.2.2.2 (drawKeys nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
            cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default) (drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
            (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 names) x.2.2) hJF,
          Util.Bytes.ofVector_toVecN _ (by rw [ByteArray.size_append, hz, hbody]), hex]
        exact body_get_zero nike macS kdfS streamS geom (x.2.2.c.swapReq x.2.2.o.2.1 x.2.2.o.2.2.1)
            x.2.2.o.2.2.2 rfl
      · left
        rw [ite_eq_right hou]
        exact hv
    have h1 := replyOf_join_none nike cipher geom (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x u)) U)) (Util.Bytes.ofVector (swapShift nike cipher macS kdfS streamS geom
        hvalid hmactag h16 x U)) (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default).1 default) ((fun y : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) => (if y = u then swapFreshPlainS nike
        cipher macS kdfS streamS geom hvalid hmactag h16 x (swapShift nike cipher macS kdfS streamS
        geom hvalid hmactag h16 x U) else v)) o.2) (Function.update (keysKs geom streamS (drawKeys
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) (lastShiftU geom (RSOR.filler nike geom
        (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1])
        x.2.2.o.2.2.2.1) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop x.2.2.c.pos)
        [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
        cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) (Util.Bytes.ofVector U)))
        (Function.update (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default) default).toArray) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) fun _ =>
        (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U))))
        (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) x.2.2.o.2.2.2.1) (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.recipient x.2.2.o.2.2.1]) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
        := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2) o hJF hnnh
        (by omega) hrouting hnF hfillF hksH htgT (hge (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike
        cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2.2)) FF hFF x.2.2.o.2.2.1 hcmdF
        (by rw [Function.update_self]; exact hSh.symm) (by rw [Function.update_self]) (hoR.trans
        hLsh.symm) hL0 msg (hyF o.2)
    have h2 := replyOf_join_reply nike cipher geom (macS.mac (Util.Bytes.ofVector x.1) (swapReplyMS
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x u)) U)) (Util.Bytes.ofVector U) (restKeys (propPayRest nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names x) default).1 default) ((fun y : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) => if y = u' then swapReplyPlainS nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (swapToReply nike cipher macS kdfS streamS
        geom hvalid hmactag h16 x (swapPayF nike cipher macS kdfS streamS geom hvalid hmactag h16 x
        u)) U else v') o.2) (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS (drawKeys nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2.2) fun _ => (Util.Bytes.ofVector (macS.mac
        (Util.Bytes.ofVector x.1) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag h16 x (swapPayF nike
        cipher macS kdfS streamS geom hvalid hmactag h16 x u)) U)))) (blindElem nike (groupElem
        nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names x.2.2) (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) .sender names x) default) default).toArray 0)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
        𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x)
        default) default).toArray) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.drop
        x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) x.2.2.o.2.2.2.1) (RSOR.path nike
        (x.2.2.c.req.back.drop x.2.2.c.pos) [.surbReply x.2.2.o.2.2.2.2.2.2]) (drawPos nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2) o hJR hnnh (by omega) hrouting hnR hfillR hksU htgT (hge (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2.2)) FR hFR x.2.2.o.2.2.2.2.2.2 hcmdR (by rw [Function.update_self]) (by rw
        [Function.update_self]) hoR msg
    exact h1.trans h2.symm

/-! ## The draws of the two worlds from a uniform keystream -/

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- A stretch of bytes from the start to the end is the bytes. -/
theorem extract_all (K : ByteArray) (n : ℕ) (h : K.size = n) : K.extract 0 n = K := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]
    omega
  · intro i h1 h2
    rw [ByteArray.getElem_extract]
    simp

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- **A uniform string with its head masked by a function of its tail is a uniform string.** -/
theorem evalDistEq_headMask {δ : Type} {n h : ℕ} (hh : h ≤ n)
    (Δ : ByteArray → ByteArray)
    (G : Vector UInt8 n → ProbComp δ) :
    ($ᵗ (Vector UInt8 n) >>= fun U => G (Util.Bytes.toVecN n
        (xorBytes ((Util.Bytes.ofVector U).extract 0 h) (Δ ((Util.Bytes.ofVector U).extract h n))
          ++ (Util.Bytes.ofVector U).extract h n)))
      =ᵈ ($ᵗ (Vector UInt8 n) >>= G) := by
  have e1 := evalDistEq_shiftHead hh Δ (fun X t => G (Util.Bytes.toVecN n (X ++ t)))
  have e2 := evalDistEq_split hh
    (fun X t => G (Util.Bytes.toVecN n (Util.Bytes.ofVector X ++ Util.Bytes.ofVector t)))
  have e3 : ∀ U : Vector UInt8 n, Util.Bytes.toVecN n
      (Util.Bytes.ofVector (Util.Bytes.toVecN h ((Util.Bytes.ofVector U).extract 0 h))
        ++ Util.Bytes.ofVector (Util.Bytes.toVecN (n - h) ((Util.Bytes.ofVector U).extract h n)))
      = U := fun U => by
    rw [Util.Bytes.ofVector_toVecN _ (by
        rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
        omega),
      Util.Bytes.ofVector_toVecN _ (by
        rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
        omega)]
    have hs := extract_split (Util.Bytes.ofVector U) h (n - h) (by
      rw [Util.Bytes.size_ofVector]
      omega)
    rw [Nat.add_sub_cancel' hh] at hs
    rw [← hs, extract_all _ n (Util.Bytes.size_ofVector U)]
    exact Util.Bytes.toVecN_ofVector U
  simp only [e3] at e2
  exact e1.trans ((OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans e2.symm)

/-- **The shifted keystream of a uniform keystream is uniform.** -/
theorem evalDistEq_swapShift {δ : Type} {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
        nike geom)) A) (G : KEMSphinx.Keystream geom → ProbComp δ) :
    ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => G (swapShift nike cipher macS kdfS streamS geom
        hvalid hmactag h16 x U))
      =ᵈ ($ᵗ (KEMSphinx.Keystream geom) >>= G) := by
  unfold swapShift lastShiftU
  exact evalDistEq_headMask (Nat.sub_le _ _) (fun _ => _) G

/-- The draws of a game played from a uniform keystream, but for the keystream. -/
def propZ (P : Protocols.RSOR.Property 𝒮) (ρ : Role) (names : Role → Name)
    (A : P.Adversary) {Oth : Type}
    (draw : ProbComp Oth) :
    ProbComp (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        P ρ names Oth A × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength))) := do
  let km ← $ᵗ (Vector UInt8 32)
  let seed ← $ᵗ (Vector UInt8 32)
  let D ← propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 P ρ names Oth draw A
  let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  return ((km, seed, D), u, v)

/-- **A game played from a uniform keystream, its keystream drawn last.** -/
theorem propIdeal_evalDistEq (P : Protocols.RSOR.Property 𝒮) (ρ : Role) (names : Role → Name)
    (A : P.Adversary) {Oth : Type}
    (draw : ProbComp Oth)
    (run : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 P ρ names Oth A →
        KEMSphinx.Keystream geom → (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) → (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength))
      → ProbComp Bool) :
    PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 P ρ names _ draw A run)
      =ᵈ propZ nike cipher macS kdfS streamS geom hvalid hmactag h16 P ρ names A draw >>= fun z =>
        $ᵗ (KEMSphinx.Keystream geom) >>= fun U => run z.1 U z.2.1 z.2.2 := by
  have h : PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 P ρ names _ draw A run)
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U =>
        propZ nike cipher macS kdfS streamS geom hvalid hmactag h16 P ρ names A draw >>= fun z =>
            run
            z.1 U z.2.1 z.2.2) := by
    unfold PRGScheme.prgIdealExperiment propStreamAdv propZ
    simp only [bind_assoc, pure_bind]
  rw [h]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- **The draws of a world are the shared draws and then the challenger's own.** -/
theorem swapDrawOf_set (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) {Oth β : Type}
    (draw : ProbComp Oth) (K : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names Oth A → ProbComp β) :
    (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth draw A >>= K)
      =ᵈ (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names Unit (pure ()) A >>= fun D0 =>
        draw >>= fun o => K (swapSet nike cipher macS kdfS streamS geom hvalid hmactag h16 D0 o))
            := by
  unfold propDrawOf
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The draws of the two games played from a uniform keystream at the sender: those of the
world with the fresh onion, two blocks for the other world's cipher to answer with, and the
keystream. -/
def swapFinalDraw (names : Role → Name) (A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) : ProbComp
    ((PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
    nike geom)) A × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector
    UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) × (Vector UInt8
    (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength +
    geom.forwardPayloadLength)) × (KEMSphinx.Keystream geom)) := do
  let z ← propZ nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names A (swapDraw nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
  let uR ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let vR ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  return (z, uR, vR, U)

/-- The draws on which the two games are the same run: the fresh onion's payload has a
payload's length, both headers build, and the block a changed payload is decrypted to does not
begin with the zero tag. -/
def swapFinalGood {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary} (ω :
    ((PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness
    nike geom)) A × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector
    UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) × (Vector UInt8
    (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength +
    geom.forwardPayloadLength)) × (KEMSphinx.Keystream geom))) : Prop :=
  swapGood nike cipher macS kdfS streamS geom hvalid hmactag h16 ω.1.1
    ∧ ¬ ((Util.Bytes.ofVector ω.1.2.2).extract 0 geom.payloadTagLength).data.all (· == 0) = true

set_option maxHeartbeats 8000000 in
/-- **The two onions with the sender's layer uniform.** The two games played from a uniform
keystream at the sender differ by at most the chance of a draw that is not good. Shifting the
head of a uniform keystream leaves it uniform, the fresh onion's block under the hops in front
is a uniform block, and the fresh onion's message and receiver are not read. -/
theorem swap_uniform_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
        nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal - (Pr{let b ←
        (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
        hvalid hmactag h16)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom
        hvalid hmactag h16) (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapReplyViewS nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b =
        true]).toReal|
      ≤ (Pr{let ω ← swapFinalDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 names A}[¬
          swapFinalGood nike cipher macS kdfS streamS geom hvalid hmactag h16 ω]).toReal := by
  have eF : (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A (propStrRun nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS
      nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS nike cipher macS kdfS
      streamS geom hvalid hmactag h16)))) =ᵈ swapFinalDraw nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names A >>= fun ω =>
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
          nike cipher macS kdfS streamS geom hvalid hmactag h16)) ω.1.1 (swapShift nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ω.1.1 ω.2.2.2) ω.1.2.1 ω.1.2.2 := by
    refine (propIdeal_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .sender
        names A _
        _).trans ?_
    unfold swapFinalDraw
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun z => ?_
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const _ _).symm
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const _ _).symm
    exact (evalDistEq_swapShift nike cipher macS kdfS streamS geom hvalid hmactag h16 z.1 fun U =>
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) A (swapFreshMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapFreshPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewS
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) z.1 U z.2.1 z.2.2).symm
  have eR : (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag
      h16) (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
      nike cipher macS kdfS streamS geom hvalid hmactag h16)))) =ᵈ swapFinalDraw nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names A >>= fun ω =>
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) A (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
          (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
          nike cipher macS kdfS streamS geom hvalid hmactag h16)) (swapToReply nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ω.1.1 (swapPayF nike cipher macS kdfS streamS geom
          hvalid hmactag h16 ω.1.1 ω.1.2.1)) ω.2.2.2 ω.2.1 ω.2.2.1 := by
    refine (propIdeal_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .sender
        names A _
        _).trans ?_
    unfold swapFinalDraw propZ
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed => ?_
    refine (swapDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16 names A _ _).trans
      (EvalDistEq.trans ?_ (swapDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16
          names A _ _).symm)
    refine EvalDistEq.bind_right _ fun D0 => ?_
    unfold swapDraw
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun r => ?_
    refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (replySwap_draw_bind nike cipher macS kdfS
        streamS geom hvalid hmactag h16 _))
      EvalDistEq.rfl) ?_
    refine EvalDistEq.trans ?_ (Eq.mpr (congrArg (· =ᵈ _) (freshSwap_draw_bind nike cipher macS
        kdfS streamS geom hvalid hmactag h16 _))
      EvalDistEq.rfl).symm
    refine EvalDistEq.symm ?_
    have hA : ∀ (msg : Msg geom) (rcv : Name) (r' : RSOR.Randomness nike geom),
        ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun u => $ᵗ
            (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun v => $ᵗ
            (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun uR => $ᵗ
            (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun vR =>
          $ᵗ (KEMSphinx.Keystream geom) >>= fun U =>
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
                macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher
                macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyMS nike cipher macS
                kdfS streamS geom hvalid hmactag h16) (swapReplyPlainS nike cipher macS kdfS
                streamS geom hvalid hmactag h16) (swapReplyViewS nike cipher macS kdfS streamS geom
                hvalid hmactag h16)) (swapToReply nike cipher macS kdfS streamS geom hvalid hmactag
                h16 ((km, seed, swapSet nike cipher macS kdfS streamS geom hvalid hmactag h16 D0
                (r, (msg, rcv, r'))) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag
                h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
                cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness
                nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) (swapPayF nike cipher
                macS kdfS streamS geom hvalid hmactag h16 ((km, seed, swapSet nike cipher macS kdfS
                streamS geom hvalid hmactag h16 D0 (r, (msg, rcv, r'))) : PropStrX nike cipher macS
                kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
                (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
                hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
                RSOR.Randomness nike geom)) A) u)) U uR vR)
          =ᵈ ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun b =>
              ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun uR =>
              $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun vR =>
              $ᵗ (KEMSphinx.Keystream geom) >>= fun U => (propStrRun nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
              (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A
              (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlainS
              nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) ((km, seed, swapSet nike cipher macS kdfS
              streamS geom hvalid hmactag h16 D0 (r, (r', b))) : PropStrX nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
              (geom.payloadTagLength + geom.forwardPayloadLength)))) A) U uR vR)) := fun msg rcv r'
              => by
      have hlen : 0 < (D0.c.req.back.drop D0.c.pos).hops.length := List.length_pos_iff.2
          (D0.c.req.back.drop_ne D0.c.pos.isLt)
      have hszF : (RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.recipient rcv]).size =
          (D0.c.req.back.drop D0.c.pos).hops.length := RSOR.path_size nike _ _
      have hJ : (D0.c.req.back.drop D0.c.pos).hops.length - 1 = (RSOR.path nike (D0.c.req.back.drop
          D0.c.pos) [.recipient rcv]).size - 1 := (congrArg (· - 1) hszF).symm
      have hp : ∀ u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)), swapPayF
          nike cipher macS kdfS streamS geom hvalid hmactag h16 ((km, seed, swapSet nike cipher
          macS kdfS streamS geom hvalid hmactag h16 D0 (r, (msg, rcv, r'))) : PropStrX nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
          RSOR.Randomness nike geom)) A) u
          = Util.Bytes.toVecN _ (encTrace (Function.update (keysEnc cipher (drawKeys nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
              hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap
              nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names ((km, seed, swapSet nike cipher macS kdfS streamS
              geom hvalid hmactag h16 D0 (r, (msg, rcv, r'))) : PropStrX nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A))
              default) default).toArray)
            ((RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.recipient rcv]).size - 1) fun _ =>
                Util.Bytes.ofVector u) (RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.recipient
                rcv]).size ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body
                nike macS kdfS streamS geom (D0.c.swapReq msg rcv) r') ((RSOR.path nike
                (D0.c.req.back.drop D0.c.pos) [.recipient rcv]).size - 0)) :=
        fun u => congrArg (fun j => Util.Bytes.toVecN _ (encTrace (Function.update
          (keysEnc cipher (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 names) (propPayRest nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .sender names ((km, seed, swapSet nike
              cipher macS kdfS streamS geom hvalid hmactag h16 D0 (r, (msg, rcv, r'))) : PropStrX
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
              (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom × Name ×
              RSOR.Randomness nike geom)) A)) default) default).toArray) j fun _ =>
              Util.Bytes.ofVector u) (RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.recipient
              rcv]).size ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body nike
              macS kdfS streamS geom (D0.c.swapReq msg rcv) r')
          ((RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.recipient rcv]).size - 0))) hJ
      simp only [hp]
      refine EvalDistEq.trans (evalDistEq_encTrace_last cipher geom h16 (drawKeys nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
          (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
          names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (propStrPay nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
          𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
          ((km, seed, swapSet nike cipher macS kdfS streamS geom hvalid hmactag h16 D0 (r, (msg,
          rcv, r'))) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg
          geom × Name × RSOR.Randomness nike geom)) A)) default) default).toArray (RSOR.path nike
          (D0.c.req.back.drop D0.c.pos) [.recipient rcv]).size
        ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ RSOR.body nike macS kdfS
            streamS geom (D0.c.swapReq msg rcv) r') ((RSOR.path nike (D0.c.req.back.drop D0.c.pos)
            [.recipient rcv]).size - 0) (by rw [Nat.sub_zero, hszF]; exact hlen) (Nat.sub_le _ _)
        (fun b => $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun v
            => $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun uR =>
            $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun vR =>
          $ᵗ (KEMSphinx.Keystream geom) >>= fun U => (propStrRun nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
              (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A
              (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyPlainS
              nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) (swapToReply nike cipher macS kdfS
              streamS geom hvalid hmactag h16 ((km, seed, swapSet nike cipher macS kdfS streamS
              geom hvalid hmactag h16 D0 (r, (msg, rcv, r'))) : PropStrX nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
              := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
              names (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A)
              b) U uR vR)) ?_
      exact EvalDistEq.bind_right _ fun b => OracleComp.EvalDistEq.bind_const _ _
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun msg => EvalDistEq.bind_right _ fun rcv =>
      EvalDistEq.bind_right _ fun r' => hA msg rcv r') ?_
    refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
    refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
    (eF.prEvent_eq (fun b => b = true)) (eR.prEvent_eq (fun b => b = true))) ?_
  refine KEMSphinx.abs_prEvent_bind_sub_le_bad _ _ _ (fun ω => ¬ swapFinalGood nike cipher macS
      kdfS streamS geom hvalid hmactag h16 ω)
    (fun ω hω => ?_)
  have hg := Classical.not_not.mp hω
  exact swapRun_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 ω.1.1 ω.2.2.2 ω.1.2.1
      ω.1.2.2 ω.2.1 ω.2.2.1 hg.1 hg.2

/-! ## SLU← for NIKE Sphinx -/

set_option maxHeartbeats 4000000 in
/-- **SLU← for NIKE Sphinx.** The advantage in backward unlinkability, with the first layer of
a fresh forward onion sent on, is at most the terms of the comparison at the honest sender
(`swapPair_le_stream`, with the chance of a draw of `swapFinalDraw` that is not good in place
of the distance between the two games from a uniform keystream) and the terms of
`backwardUnlinkable_le_sender` for the onion built like a reply layer. No term is left
unbounded but by an assumption on a primitive, the key and blinding games, or an event on the
draws. -/
theorem backwardUnlinkable_le (names : Role → Name) (A : (Protocols.RSOR.backwardWith
    (Protocols.RSOR.freshSwap (S := 𝒮))).Adversary) : ((Protocols.RSOR.backwardWith
    (Protocols.RSOR.freshSwap (S := 𝒮))).advantage names A).toReal
      ≤ ((Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
          (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) A))}[swapFreshBad nike cipher macS kdfS streamS geom hvalid hmactag h16
          D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A))}[swapReplyBad nike cipher macS kdfS streamS geom
            hvalid hmactag h16 D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) A))
        + keyAdvantage cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) A))
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) A) (swapReplyM nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapReplyViewT nike cipher macS kdfS streamS geom hvalid
            hmactag h16)))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A))}[¬ (swapReplyM nike cipher macS kdfS streamS geom
            hvalid hmactag h16 x).size = (2 + nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
            𝒮))) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b =
            true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16
            x).size = (2 + nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A))}[¬ swapReplyGoodP nike cipher macS kdfS streamS
            geom hvalid hmactag h16 z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (swapReplyM nike cipher macS
            kdfS streamS geom hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapReplyViewE nike cipher macS kdfS streamS geom hvalid
            hmactag h16)).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) A) (swapReplyM nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapReplyPlain nike cipher macS kdfS streamS geom hvalid
            hmactag h16) (swapReplyViewE nike cipher macS kdfS streamS geom hvalid hmactag
            h16)).adv false)}[b = true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ swapFreshGoodP nike cipher macS kdfS streamS geom hvalid hmactag
            h16 z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.freshSwap (S := 𝒮))) (Protocols.RSOR.swapPair.cast (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16) A) (swapFreshM nike cipher macS kdfS
            streamS geom hvalid hmactag h16) (swapFreshPlain nike cipher macS kdfS streamS geom
            hvalid hmactag h16) (swapFreshViewE nike cipher macS kdfS streamS geom hvalid hmactag
            h16)).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
            𝒮))) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapFreshPlain nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewE
            nike cipher macS kdfS streamS geom hvalid hmactag h16)).adv false)}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (Protocols.RSOR.swapPair.cast (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (swapFreshMS nike cipher macS
            kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapFreshViewS nike cipher macS kdfS streamS geom hvalid
            hmactag h16))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 names) (Protocols.RSOR.swapPair.cast (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (swapFreshMS nike cipher macS
            kdfS streamS geom hvalid hmactag h16) (swapFreshPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16) (swapFreshViewS nike cipher macS kdfS streamS geom hvalid
            hmactag h16))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
            (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
            nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal - (Pr{let
            b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (Protocols.RSOR.swapPair.cast (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (propStrRun nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
            (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender
            names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (swapReplyMS nike cipher macS kdfS streamS geom hvalid hmactag h16)
            (swapReplyPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewS
            nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal|
        + (Pr{let ω ← (swapFinalDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 names
            (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ swapFinalGood nike cipher macS kdfS streamS geom hvalid hmactag h16
            ω]).toReal)
        + ((Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[backBad0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) D]).toReal + (Pr{let D ← (propDrawOf nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names _ (swapDraw nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A))}[backBad1 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
            D]).toReal + keyAdvantage cipher macS kdfS streamS geom (backAdv0 nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) names (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A)) + keyAdvantage cipher macS kdfS streamS geom
            (backAdv1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) names (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A)) + (Pr{let b ←
            (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _
            (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) A) (backM0 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewT0 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal + (Pr{let x ←
            (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[¬ (backM0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) x).size = (2 + nike.publicKeySize +
            geom.routingInfoLength)]).toReal + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) names) _ (swapDraw nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A) (backM1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewT1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal + (Pr{let x ←
            (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ (backM1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
            nike.publicKeySize + geom.routingInfoLength)]).toReal + (Pr{let z ← (propPayDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names _
            (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) A))}[¬ backGoodP0 nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) z.2]).toReal + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
            (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _
            (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) A) (backM0 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backPlain0 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewE0 nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16))).adv true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) names) _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16) A) (backM0 nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (backPlain0 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewE0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16))).adv false)}[b = true]).toReal| + (Pr{let z ←
            (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ backGoodP1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) z.2]).toReal +
            |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (backM1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlain1 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backViewE1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv
            true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
            (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _
            (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (backM1 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backPlain1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewE1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b = true]).toReal| +
            |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS1 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b =
            true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names _ (swapDraw nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) names) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS
            geom hvalid hmactag h16) A) (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS1
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b =
            true]).toReal| + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG
            streamS geom) (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (propStrRun nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) names) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (backMS0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backPlainS0 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names _ (backDraw0 nike geom)
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backViewS0 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b =
            true]).toReal| + (((Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names Unit (pure ()) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A)) >>= fun D0 =>
            (fun p => (D0, p)) <$> (backDraw0 nike geom >>= fun o => $ᵗ (Vector UInt8
            (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun v => pure (o,
            v)))}[z.1.c.pos.val = 0 ∧ ¬ backGoodX nike cipher macS kdfS streamS geom z.1.c.req
            z.2.1.1 z.2.2]).toReal + (|(Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher
            (geom.payloadTagLength + geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) names (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) A)) true)}[b = true]).toReal - (Pr{let b ←
            (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
            geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A)) false)}[b = true]).toReal| + (Pr{let z ← ((propDrawOf nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names Unit (pure ())
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A)) >>= fun D0 => (fun p => (D0, p)) <$> (swapDraw nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) >>= fun o => $ᵗ (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)) >>= fun v => pure (o, v)))}[z.1.c.pos.val = 0 ∧ ¬
            (backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2 ∧ ∃ x0,
            RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike z.1.c.req.back
            [.surbReply z.2.1.2.1.2.2.2]) z.2.1.2.1.1 (⟨Array.replicate geom.forwardPayloadLength
            0⟩ : ByteArray) 0 = Except.ok x0)]).toReal)) + (((Pr{let D ← (propDrawOf nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names _ (backDraw0 nike geom)
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[backBadT nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal +
            dropAdvantage kdfS (backDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (backE1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)))) + ((Pr{let D0 ←
            (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names Unit (pure ()) (Protocols.RSOR.backwardWith.cast (replySwap
            nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[¬ D0.c.pos.val = 0 ∧ ¬
            pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply default]) 1]).toReal +
            (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[backBadS nike cipher macS kdfS streamS geom hvalid hmactag h16
            D]).toReal)))) := by
  refine (backwardUnlinkable_le_sender nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).trans (add_le_add ?_ le_rfl)
  exact (swapPair_le_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16) A)).trans
    (add_le_add le_rfl (swap_uniform_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names
        (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16) A)))

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
