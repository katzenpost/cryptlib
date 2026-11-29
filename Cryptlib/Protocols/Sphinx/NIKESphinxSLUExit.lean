/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUJoin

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

/-! # SLU← for NIKE Sphinx: the exit

When the honest relay is the exit relay, it delivers the sender's message and replies with one
encryption under the SURB's payload key. -/

/-- Two conditionals on one condition, whatever decides it, are the same when their first
branches are and their second branches are one. -/
theorem ite_congr_inst {α : Type} {c : Prop} (i₁ i₂ : Decidable c) {a a' b : α}
    (h : c → a = a') : @ite α c i₁ a b = @ite α c i₂ a' b := by
  cases i₁ with
  | isTrue h₁ =>
    cases i₂ with
    | isTrue _ => exact h h₁
    | isFalse h₂ => exact absurd h₁ h₂
  | isFalse h₁ =>
    cases i₂ with
    | isTrue h₂ => exact absurd h₂ h₁
    | isFalse _ => rfl

/-- A conditional whose condition holds is its first branch, whatever decides it. -/
theorem ite_pos_inst {α : Sort*} {c : Prop} (i : Decidable c) (hc : c) {a b : α} :
    @ite α c i a b = a := by
  cases i with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

/-- A conditional whose condition fails is its second branch, whatever decides it. -/
theorem ite_neg_inst {α : Sort*} {c : Prop} (i : Decidable c) (hc : ¬ c) {a b : α} :
    @ite α c i a b = b := by
  cases i with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

include hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **The exit relay's reply to the sender's own payload**: the next relay on the backward
path, the header of the reply's first layer, and the padded message under the SURB's payload
key. The key and the message enter through that one encryption. -/
theorem replyOf_body_enc (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (m : Msg geom) (hr : RSOR.Reliable nike cipher macS kdfS streamS geom q r)
    (hb : 0 < q.back.hops.length) (hsh : Vector UInt8 32) (rc : Name) :
    replyOf cipher geom m (some (some (RSOR.body nike macS kdfS streamS geom q r), hsh,
        [RoutingCommand.recipient rc], none))
      = some ((q.back.hops[0]'hb).name,
        ((RSOR.formBack nike cipher macS kdfS streamS geom q r m ⟨0, hb⟩).1,
          Util.Bytes.toVecN _ (RSOR.sealed cipher geom r.2.2.1 m))) := by
  obtain ⟨-, -, x0, sprp, hx0, -, -, -, hxs, -, -, hfirst⟩ :=
    RSOR.reply_spec nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb
  rw [replyOf_body nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb hsh rc]
  refine congrArg (fun z => some ((q.back.hops[0]'hb).name, z)) (Prod.ext rfl ?_)
  unfold RSOR.formBack
  dsimp only
  rw [hx0]
  dsimp only
  show (split geom (x0.extract 0 geom.headerLength
    ++ (RSOR.replyPacket nike cipher macS kdfS streamS geom q r m).1.extract geom.headerLength
      (RSOR.replyPacket nike cipher macS kdfS streamS geom q r m).1.size)).2 = _
  rw [hfirst, split_append_bytes geom _ _ hxs]

include hvalid hmactag h16 in
/-- **The exit relay under its own header.** With the sender's block for the unchanged payload
and a block without the zero tag for any other, the relay delivers the sender's message and
replies with one encryption under the SURB's payload key for the unchanged payload, and does
nothing for any other. -/
theorem lastRes_exit (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (u v : (Vector
    UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom q r) (hb : 0 < q.back.hops.length)
    (hbody : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    (∀ y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)), stepOf geom (lastRes
        geom q.receiver (if y = u then Util.Bytes.toVecN
          (geom.payloadTagLength + geom.forwardPayloadLength)
          ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
            ++ RSOR.body nike macS kdfS streamS geom q r) else v))
        = if y = u then some (.deliver q.msg q.receiver) else none)
    ∧ ∀ (y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (m : Msg geom),
        replyOf cipher geom m (lastRes geom q.receiver (if y = u then
          Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
          ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
            ++ RSOR.body nike macS kdfS streamS geom q r) else v))
        = if y = u then some ((q.back.hops[0]'hb).name,
            ((RSOR.formBack nike cipher macS kdfS streamS geom q r m ⟨0, hb⟩).1,
              Util.Bytes.toVecN _ (RSOR.sealed cipher geom r.2.2.1 m)))
          else none := by
  have hz := KEMSphinx.RSOR.zeroTag_block geom (RSOR.body nike macS kdfS streamS geom q r) hbody
  have hz2 := hz.2
  rw [Util.Bytes.size_ofVector] at hz2
  refine ⟨fun y => ?_, fun y m => ?_⟩
  · by_cases hy : y = u
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold lastRes
      rw [ite_eq_left hz.1, hz2]
      exact congrArg (fun z => some (Protocols.RSOR.Step.deliver z q.receiver))
        (msgOf_body nike macS kdfS streamS geom q r)
    · rw [ite_eq_right hy, ite_eq_right hy]
      unfold lastRes
      rw [ite_eq_right hv]
      rfl
  · by_cases hy : y = u
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold lastRes
      rw [ite_eq_left hz.1, hz2]
      exact replyOf_body_enc nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb
        default q.receiver
    · rw [ite_eq_right hy, ite_eq_right hy]
      unfold lastRes
      rw [ite_eq_right hv]
      rfl

set_option maxHeartbeats 2000000 in
/-- **The exit relay asks for one encryption.** The relay that answers the exit's header as
the last hop, with the sender's block for the unchanged payload and a block without the zero
tag for any other, is a relay whose reply under that header is one encryption under the SURB's
payload key. -/
theorem lastRelay_exit (procO : Role → Onion geom → Option (Protocols.RSOR.Scheme.Step 𝒮))
    (replyO : Role → Msg geom → Onion geom → Option (Name × Onion geom))
    (Hv : Vector UInt8 geom.headerLength) (q : RSOR.Request nike geom)
    (r : RSOR.Randomness nike geom) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom q r) (hb : 0 < q.back.hops.length)
    (hbody : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    lastRelay nike cipher macS kdfS streamS geom hvalid hmactag h16 procO replyO Hv q.receiver (fun
        y => if y = u then Util.Bytes.toVecN
        (geom.payloadTagLength + geom.forwardPayloadLength)
        ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
          ++ RSOR.body nike macS kdfS streamS geom q r) else v) {}
      = Protocols.RSOR.withEnc (S := 𝒮) Role.relay Hv
        (fun (h : Role) (o : Onion geom) => if h = Role.relay ∧ o.1 = Hv then
          (if o.2 = u then some (Protocols.RSOR.Step.deliver q.msg q.receiver) else none)
          else procO h o)
        replyO
        (fun (msg : Msg geom) (_ : Onion geom) => Util.Bytes.toVecN
          (geom.payloadTagLength + geom.forwardPayloadLength)
          ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ KEMSphinx.RSOR.pad geom msg))
        (fun (msg : Msg geom) (o : Onion geom) (y : (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength))) =>
          if o.2 = u then some ((q.back.hops[0]'hb).name,
            ((RSOR.formBack nike cipher macS kdfS streamS geom q r msg ⟨0, hb⟩).1, y)) else none)
        (fun x : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
          (cipher.encrypt ((Util.Bytes.ofVector r.2.2.1).extract 0 48).data
            ((Util.Bytes.ofVector r.2.2.1).extract 48 64) (Util.Bytes.ofVector x))) {} := by
  obtain ⟨hst, hrp⟩ := lastRes_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 q r u v
      hr hb hbody hv
  have hin : ∀ m : Msg geom, ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++
      KEMSphinx.RSOR.pad geom m).size = geom.payloadTagLength + geom.forwardPayloadLength := fun m
          => by
    rw [ByteArray.size_append, (RSOR.reply_spec nike cipher macS kdfS streamS geom hvalid hmactag
      h16 q r m hr hb).2.1]
    exact congrArg (· + geom.forwardPayloadLength) Array.size_replicate
  unfold lastRelay Protocols.RSOR.withEnc
  refine Protocols.RSOR.oracle_patch_congr (S := 𝒮) {} {} _ _ _ _ (fun h o => ?_)
    (fun h m o => ?_)
  · exact congrArg (({} : Protocols.RSOR.Patch 𝒮).proc h o)
      (ite_congr_inst _ _ fun _ => hst o.2)
  · exact congrArg (({} : Protocols.RSOR.Patch 𝒮).reply h m o)
      (ite_congr_inst _ _ fun _ => (hrp o.2 m).trans (ite_congr_inst _ _ fun _ => by
        dsimp only
        rw [Util.Bytes.ofVector_toVecN _ (hin m)]
        rfl))

omit hvalid hmactag h16 in
/-- The layer `i` of an onion whose last hop's keystream, tag and encrypted block are given,
from the forward path's draw. It does not read the sender's payload. -/
def exitOnion (i : ℕ) (q : RSOR.Request nike geom) (f : RSOR.Draw nike geom) (a : ByteArray)
    (ks : List HopKeys) (j : ℕ) (U tag e : ByteArray) : Onion geom :=
  match nikePktFn geom (Function.update (keysKs geom streamS ks.toArray) j U)
      (Function.update (keysTag macS ks.toArray) j fun _ => tag)
      (Function.update (keysEnc cipher ks.toArray) j fun _ => e) (blindElem nike a ks.toArray)
      (RSOR.filler nike geom (RSOR.path nike q.fwd [.recipient q.receiver]) f) (RSOR.path nike
          q.fwd [.recipient q.receiver])
      (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) with
  | some pkt => split geom (peels nike cipher streamS geom ks i pkt)
  | none => default

omit hvalid hmactag h16 in
/-- **The onion with the last hop's encryption given does not read the sender's payload**
beyond its length: it is `exitOnion` on the forward path's draw. -/
theorem onionOfStream_last (i : ℕ) (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (a : ByteArray) (ks : List HopKeys) (j : ℕ) (U tag e : ByteArray) (hj : j + 1 = (RSOR.path nike
        q.fwd [.recipient q.receiver]).size)
    (hb : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength) :
    onionOfStream nike cipher macS kdfS streamS geom i q r a ks j U tag e
      = exitOnion nike cipher macS streamS geom i q r.1 a ks j U tag e := by
  have hz : (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray).size
      = geom.forwardPayloadLength := Array.size_replicate
  have hE := encTrace_front (Function.update (keysEnc cipher ks.toArray) j fun _ => e)
    (Function.update (keysEnc cipher ks.toArray) j fun _ => e) (RSOR.path nike q.fwd [.recipient
        q.receiver]).size (RSOR.path nike q.fwd [.recipient q.receiver]).size
    ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
      ++ RSOR.body nike macS kdfS streamS geom q r)
    ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
      ++ (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray)) j (by omega) (by omega)
    (fun _ _ => rfl)
    ((encTrace_const _ _ _ e j (by omega) fun b =>
        congrFun (Function.update_self j (fun _ => e) (keysEnc cipher ks.toArray)) b).trans
      (encTrace_const _ _ _ e j (by omega) fun b =>
        congrFun (Function.update_self j (fun _ => e) (keysEnc cipher ks.toArray)) b).symm)
    j le_rfl
  rw [Nat.sub_add_cancel (by omega)] at hE
  unfold onionOfStream exitOnion nikePktFn
  unfold encTrace at hE
  rw [ite_pos_inst _ hb, ite_pos_inst _ hz, hE]
  rfl

omit hvalid hmactag h16 in
/-- The block the last hop of the forward path encrypts is the sender's: the zero tag and the
payload. -/
theorem onionBlock_last (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (ks : List HopKeys) (j : ℕ)
    (hj : j + 1 = (RSOR.path nike q.fwd [.recipient q.receiver]).size) :
    onionBlock nike cipher macS kdfS streamS geom q r ks j
      = (⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
        ++ RSOR.body nike macS kdfS streamS geom q r := by
  unfold onionBlock
  rw [show (RSOR.path nike q.fwd [.recipient q.receiver]).size - 1 - j = 0 by omega]
  rfl

omit cipher h16 in
include hvalid in
/-- The bytes under the tag of the last hop of the forward path, its keystream given, have the
length of a header without its tag, when the path's header builds. -/
theorem onionMsgStream_size_last (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (a : ByteArray) (K : List HopKeys) (j : ℕ) (U : ByteArray)
    (hj : j + 1 = q.fwd.hops.length)
    (hU : U.size = geom.routingInfoLength + geom.perHopRoutingInfoLength)
    (ha : a.size = nike.publicKeySize) (hT : pathBuilds geom (RSOR.path nike q.fwd [.recipient
        q.receiver]) 1) :
    (onionMsgStream nike macS streamS geom q r a K j U).size
      = 2 + nike.publicKeySize + geom.routingInfoLength := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hsz := RSOR.path_size nike q.fwd [.recipient q.receiver]
  have hjP : j + 1 = (RSOR.path nike q.fwd [.recipient q.receiver]).size := hj.trans hsz.symm
  have hnP : (RSOR.path nike q.fwd [.recipient q.receiver]).size ≤ geom.nrHops := le_of_eq_of_le
      hsz q.fwd.length_le
  have hks : ∀ k, ((Function.update (keysKs geom streamS K.toArray) j U) k).size =
      geom.routingInfoLength + geom.perHopRoutingInfoLength := fun k => by
    by_cases hk : k = j
    · rw [hk, Function.update_self]
      exact hU
    · rw [Function.update_of_ne hk]
      exact streamS.keystream_size _ _ _
  have hge : ((blindElem nike a K.toArray) j).size = nike.publicKeySize :=
    (blindElem_size nike _ _ _).trans ha
  obtain ⟨F, hF⟩ := pathBuilds_fragment geom (RSOR.path nike q.fwd [.recipient q.receiver]) hT
  rw [show (RSOR.path nike q.fwd [.recipient q.receiver]).size - 1 = j by rw [← hjP]; rfl] at hF
  exact hdrMsg_size_last nike geom (Function.update (keysKs geom streamS K.toArray) j U)
    (keysTag macS K.toArray) (blindElem nike a K.toArray) (RSOR.filler nike geom (RSOR.path nike
        q.fwd [.recipient q.receiver]) r.1) (RSOR.path nike q.fwd [.recipient q.receiver]) j hjP
    hnnh (by omega) hrouting hnP (filler_size nike geom hrouting _ _) hks hge F hF

include hvalid hmactag h16 in
/-- **The header of the last layer of the onion, the last hop's keystream, tag and encrypted
block given**: the bytes under the tag, then the tag. -/
theorem onionOfStream_last_hdr (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (a : ByteArray) (K : List HopKeys) (j : ℕ) (U : ByteArray) (T : Vector UInt8 macS.tagSize)
    (u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (hj : j + 1 =
        q.fwd.hops.length) (hjk : j ≤ K.length)
    (hU : U.size = geom.routingInfoLength + geom.perHopRoutingInfoLength)
    (ha : a.size = nike.publicKeySize) (hT : pathBuilds geom (RSOR.path nike q.fwd [.recipient
        q.receiver]) 1)
    (hb : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength) :
    (onionOfStream nike cipher macS kdfS streamS geom j q r a K j U (Util.Bytes.ofVector T)
        (Util.Bytes.ofVector u)).1
      = Util.Bytes.toVecN _ (onionMsgStream nike macS streamS geom q r a K j U
        ++ Util.Bytes.ofVector T) := by
  have hsz := RSOR.path_size nike q.fwd [.recipient q.receiver]
  have hjP : j + 1 = (RSOR.path nike q.fwd [.recipient q.receiver]).size := hj.trans hsz.symm
  have hM := onionMsgStream_size_last nike macS streamS geom hvalid q r a K j U hj hU ha hT
  rw [onionOfStream_eq_layerFn nike cipher macS kdfS streamS geom j q r a K j U
      (Util.Bytes.ofVector T) (Util.Bytes.ofVector u) hvalid hmactag le_rfl (by omega) hjk hU
      ((Util.Bytes.size_ofVector _).trans hmactag)
      (by rw [Util.Bytes.size_ofVector]; exact h16) ha,
    layerFn_last nike macS kdfS streamS geom hvalid q r
      (Function.update (keysKs geom streamS K.toArray) j U) (keysTag macS K.toArray)
      (keysEnc cipher K.toArray) (blindElem nike a K.toArray) j (Util.Bytes.ofVector T) u hjP hb
      (pathBuilds_route nike geom q.fwd _ hT _) hM ((Util.Bytes.size_ofVector _).trans hmactag)]
  rfl

include hvalid hmactag h16 in
set_option maxHeartbeats 1000000 in
/-- **Every layer of a sender's header-only packet builds and has at least a header's length**,
when the packet builds. -/
theorem layer_hdr_le (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (d : RSOR.Draw nike geom) (i : ℕ) (hi : i < R.hops.length)
    (x0 : ByteArray) (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike R last) d
        (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0) :
    ∃ pkt, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike R last) d
        (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) i = .ok pkt
      ∧ geom.headerLength ≤ pkt.size := by
  obtain ⟨hnnh, hper, hrouting, hhdr, -⟩ := id hvalid
  have hsz := RSOR.path_size nike R last
  have hpn : (RSOR.path nike R last).size ≤ geom.nrHops := by
    rw [hsz]
    exact R.length_le
  have hpos : 0 < (RSOR.path nike R last).size := by
    rw [hsz]
    exact Nat.zero_lt_of_lt hi
  have hi' : i < (RSOR.path nike R last).size := by
    rw [hsz]
    exact hi
  have hmul : (geom.nrHops - (RSOR.path nike R last).size) * geom.perHopRoutingInfoLength
      ≤ geom.routingInfoLength := by
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hfill : (RSOR.filler nike geom (RSOR.path nike R last) d).size = (geom.nrHops - (RSOR.path
      nike R last).size) * geom.perHopRoutingInfoLength := by
    unfold RSOR.filler
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hks : ∀ m, ((keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d)
      (RSOR.path nike R last) (RSOR.path nike R last).size).toArray) m).size =
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun m => streamS.keystream_size _
      _ _
  have htag : ∀ (m : ℕ) (y : ByteArray), ((keysTag macS (RSOR.hopKeys nike kdfS (RSOR.clientKey
      nike geom d) (RSOR.path nike R last) (RSOR.path nike R last).size).toArray) m y).size =
      macLength := fun m y =>
    (Util.Bytes.size_ofVector _).trans hmactag
  have hge : ((groupElem nike (RSOR.clientKey nike geom d) (RSOR.hopKeys nike kdfS (RSOR.clientKey
      nike geom d) (RSOR.path nike R last) (RSOR.path nike R last).size).toArray) 0).size =
      nike.publicKeySize := Util.Bytes.size_ofVector _
  have hcmd : ∀ m, m + 1 < (RSOR.path nike R last).size → (RSOR.path nike R last)[m]!.commands = []
      := fun m hm => by
    have hm1 : m + 1 < R.hops.length := by
      rw [hsz] at hm
      exact hm
    have hm0 : m < R.hops.length := by omega
    rw [RSOR.path_getElem! nike _ _ m hm0]
    exact ite_eq_right (by omega)
  have hz : (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray).size =
      geom.forwardPayloadLength := Array.size_replicate
  have hzt : (⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray).size = geom.payloadTagLength
      := Array.size_replicate
  have hK : i ≤ (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d) (RSOR.path nike R last)
      (RSOR.path nike R last).size).length := by
    rw [← hopKeysWith_hopKey nike kdfS (RSOR.clientKey nike geom d) (RSOR.path nike R last) 0
        (RSOR.path nike R last).size, hopKeysWith_length]
    exact le_of_lt hi'
  have hp := layer_zero_pktFn nike cipher macS kdfS streamS geom (RSOR.path nike R last) d
      (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) x0 hx0
    (RSOR.path_keys nike R last)
  unfold nikePktFn at hp
  rw [ite_eq_left hz] at hp
  cases hs : nikeHdrTrace geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
      geom d) (RSOR.path nike R last) (RSOR.path nike R last).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d) (RSOR.path nike R last) (RSOR.path nike
      R last).size).toArray) (groupElem nike (RSOR.clientKey nike geom d) (RSOR.hopKeys nike kdfS
      (RSOR.clientKey nike geom d) (RSOR.path nike R last) (RSOR.path nike R last).size).toArray)
      (RSOR.filler nike geom (RSOR.path nike R last) d) (RSOR.path nike R last) (RSOR.path nike R
      last).size with
  | none =>
    rw [hs] at hp
    cases hp
  | some s =>
    rw [hs] at hp
    have hH := hdr_size geom nike.publicKeySize _ _ _ _ _ hnnh (by omega) hrouting hpn hpos hfill
      htag hge s hs
    have hE : 0 < ((List.range' 0 (RSOR.path nike R last).size).foldl
        (fun b iRev => keysEnc cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d)
            (RSOR.path nike R last) (RSOR.path nike R last).size).toArray ((RSOR.path nike R
            last).size - 1 - iRev) b)
        ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ (⟨Array.replicate
            geom.forwardPayloadLength 0⟩ : ByteArray))).size := by
      have e := encTrace_keysEnc_size cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d)
          (RSOR.path nike R last) (RSOR.path nike R last).size).toArray (RSOR.path nike R
          last).size ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ (⟨Array.replicate
          geom.forwardPayloadLength 0⟩ : ByteArray)) (RSOR.path nike R last).size
      unfold encTrace at e
      rw [e, ByteArray.size_append, hzt, hz]
      omega
    obtain ⟨P1, -, e1, s1⟩ := peels_append_hdr nike cipher streamS geom (RSOR.hopKeys nike kdfS
        (RSOR.clientKey nike geom d) (RSOR.path nike R last) (RSOR.path nike R last).size) _ _ hH
        hE i hK
    refine ⟨peels nike cipher streamS geom (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom d)
        (RSOR.path nike R last) (RSOR.path nike R last).size) i x0, ?_, ?_⟩
    · rw [layer_peels nike cipher macS kdfS streamS geom _ _ _ i (RSOR.path nike R last).size
        (le_of_lt hi'), hx0]
      rfl
    · have had : adLength = 2 := rfl
      rw [← Option.some.inj hp, e1, ByteArray.size_append, s1, hhdr]
      omega

include hvalid hmactag h16 in
/-- **The header of a reply's layer is the header of the layer of the SURB's packet**, when
that packet builds; a default header when it does not build is not excluded by the
hypothesis, which asks that it build. -/
theorem formBack_hdr (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (m : Msg geom)
    (j : Fin q.back.hops.length) (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike q.back
        [.surbReply r.2.2.2]) r.2.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0 =
            .ok x0) :
    (RSOR.formBack nike cipher macS kdfS streamS geom q r m j).1
      = (match RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike q.back
          [.surbReply r.2.2.2]) r.2.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) j
              with
        | .ok pkt => (split geom pkt).1
        | .error _ => (default : Onion geom).1) := by
  obtain ⟨pkt, hpkt, hsz⟩ := layer_hdr_le nike cipher macS kdfS streamS geom hvalid hmactag h16
    q.back [.surbReply r.2.2.2] r.2.1 j j.isLt x0 hx0
  rw [formBack_fst nike cipher macS kdfS streamS geom q r m j pkt hpkt hsz, hpkt]

omit hvalid hmactag h16 in
/-- The header of layer `i` of a sender's header-only packet over the backward path that ends
in a reply with the ID `sid`, from the draw `d`; a default header when the packet does not
build. -/
def backHdrOf (q : RSOR.Request nike geom) (d : RSOR.Draw nike geom) (sid : Vector UInt8 16)
    (i : ℕ) : Vector UInt8 geom.headerLength :=
  match RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike q.back [.surbReply sid]) d
      (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) i with
  | .ok pkt => (split geom pkt).1
  | .error _ => (default : Onion geom).1

/-- **The onion built like a reply layer, when the honest relay is the exit relay**: its header
and the header that goes with it are the first and the last layer's header of a sender's
header-only packet over the backward path, from the draw and the reply ID it is given, and its
block is the block it is given when that packet builds. -/
theorem replySwap_exit {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.BackwardChallenge hon)
    (xx : RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hp : c.pos.val = 0) :
    ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of c xx).2
        = backHdrOf nike cipher macS kdfS streamS geom c.req xx.1.1 xx.1.2.2.2
          (c.req.back.hops.length - 1)
      ∧ ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of c xx).1.1
        = backHdrOf nike cipher macS kdfS streamS geom c.req xx.1.1 xx.1.2.2.2 0
      ∧ ((∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike c.req.back
          [.surbReply xx.1.2.2.2]) xx.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ :
              ByteArray) 0 = .ok x0) → ((replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16).of c xx).1.2 = xx.2) := by
  have e : ∀ n : ℕ, n = 0 → c.req.back.drop n = c.req.back := by
    rintro _ rfl
    rfl
  have hd := e _ hp
  unfold replySwap backHdrOf
  dsimp only
  rw [hd]
  refine ⟨rfl, ?_, ?_⟩
  · generalize RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike c.req.back
      [.surbReply xx.1.2.2.2]) xx.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0
          = e
    cases e <;> rfl
  · rintro ⟨x0, hx0⟩
    rw [hx0]

omit hvalid hmactag h16 in
/-- The draws at the exit on which the two worlds are the game with one encryption: the forward
path's header builds, the onion and the reply can be built, the sender's payload has a
payload's length, and the block for a changed payload has no zero tag. -/
def backGoodX (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (v : (Vector UInt8
    (geom.payloadTagLength + geom.forwardPayloadLength))) : Prop :=
  pathBuilds geom (RSOR.path nike q.fwd [.recipient q.receiver]) 1
    ∧ RSOR.Reliable nike cipher macS kdfS streamS geom q r
    ∧ (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength
    ∧ ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true

variable (W : Protocols.RSOR.BackSwap (sphinx nike cipher macS kdfS streamS geom hvalid hmactag
  h16))

set_option maxHeartbeats 4000000 in
/-- **World 0 at the exit, played from a uniform keystream, is a game against the last-hop
relay.** Under the header of its layer of the adversary's onion the relay is the last hop for
the request's recipient; the sender refuses the header of the reply's last layer. This holds
when the forward path's header builds. -/
theorem backRun0_last {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A)) (U : KEMSphinx.Keystream geom) (u
        v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (hp :
        x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = (simulateQ (lastRelay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (fun h o => if h = Role.sender ∧ o.1 = (RSOR.formBack nike cipher macS kdfS streamS geom
              x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length - 1,
              Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.2.c.pos.isLt))⟩).1 then none else
              (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS
              geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike cipher macS
              kdfS streamS geom (x.2.2.keys h).2 o) h o)
          (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS
              kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike
              cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o) (Util.Bytes.toVecN _
              (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
              geom.routingInfoLength) (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag
              h16 W x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher
              macS kdfS streamS geom hvalid hmactag h16 W) x U))) x.2.2.c.req.receiver (fun y => if
              y = u then backPlainS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U
              else v) {})
        (A.guess x.2.2.st (backStrExitW0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x
            U (Util.Bytes.ofVector u)).onion)).run'
          x.2.2.log := by
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2)]! = (restKeys (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default).1 default) := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _
      (hopKeysWith_getElem nike kdfS _ _ _ _ _ (backPos_lt nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W x.2.2))
  have key := hdrRelay_onion_last (patch := {}) nike cipher macS kdfS streamS geom hvalid hmactag
      h16
    (fun h o => if h = Role.sender ∧ o.1 = (RSOR.formBack nike cipher macS kdfS streamS geom
        x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length - 1, Nat.sub_one_lt
        (Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.2.c.pos.isLt))⟩).1 then none else (fun h o => if h =
        Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2 (drawElem
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS streamS geom (x.2.2.keys h).2 o) h o)
        (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS
        kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike cipher macS kdfS streamS
        geom (x.2.2.keys h).2 msg o) x.2.2.c.req
    x.2.2.o.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names x) default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U) (propStrTag nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W) x U) (fun y => if y = u then
        backPlainS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U else v) hj
    (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _) hT
  rw [← backMS0_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U hp, hKj] at key
  rw [propStrRun_eq_hdrRelay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) names (backPlace nike cipher macS kdfS streamS geom hvalid
      hmactag h16 W names) A _ _ _ x U u v, backViewS0_exit nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x U u hp]
  have cong : ∀ (impl impl' : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp))
      (oa : OracleComp (Protocols.RSOR.oracleSpec 𝒮) Bool) (log : Protocols.RSOR.Log 𝒮),
      impl = impl' → (simulateQ impl oa).run' log = (simulateQ impl' oa).run' log := by
    rintro _ _ _ _ rfl
    rfl
  exact cong _ _ _ _ ((hdrRelay_refuse nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun h
      o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2
      (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS streamS geom (x.2.2.keys h).2 o) (fun h
      msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS kdfS
      streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike cipher macS kdfS streamS
      geom (x.2.2.keys h).2 msg o) (propStrTag nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W) x U) (Util.Bytes.ofVector U) (restKeys (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names x) default).1 default) (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN (2
      + nike.publicKeySize + geom.routingInfoLength) (backMS0 nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W) x U))) (fun y => if y = u then backPlainS0 nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W x U else v)
    (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg
        ⟨x.2.2.c.req.back.hops.length - 1, Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt
        x.2.2.c.pos.isLt))⟩).1).trans key)

set_option maxHeartbeats 4000000 in
/-- **World 0 at the exit is a game whose relay replies with one encryption given as a
function**: the encryption of the padded message under the SURB's payload key. This holds when
the forward path's header builds, the onion and the reply can be built, the sender's payload
has a payload's length, and the block for a changed payload has no zero tag. -/
theorem backRun0_enc {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A)) (U : KEMSphinx.Keystream geom) (u
        v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (hp :
        x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = (simulateQ (Protocols.RSOR.withEnc (S := 𝒮) Role.relay (Util.Bytes.toVecN _
          (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength)
          (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U)) ++
          Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W) x U)))
          (fun (h : Role) (o : Onion geom) => if h = Role.relay ∧ o.1 = (Util.Bytes.toVecN _
              (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
              geom.routingInfoLength) (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag
              h16 W x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher
              macS kdfS streamS geom hvalid hmactag h16 W) x U))) then
            (if o.2 = u then some (Protocols.RSOR.Step.deliver x.2.2.c.req.msg
                x.2.2.c.req.receiver) else none)
            else (fun h o => if h = Role.sender ∧ o.1 = (RSOR.formBack nike cipher macS kdfS
                streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length -
                1, Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.2.c.pos.isLt))⟩).1 then none
                else (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS
                streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag
                h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike
                cipher macS kdfS streamS geom (x.2.2.keys h).2 o) h o) h o)
          (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS
              kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike
              cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o)
          (fun (msg : Msg geom) (_ : Onion geom) => Util.Bytes.toVecN
            (geom.payloadTagLength + geom.forwardPayloadLength)
            ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
              ++ KEMSphinx.RSOR.pad geom msg))
          (fun (msg : Msg geom) (o : Onion geom) (y : (Vector UInt8 (geom.payloadTagLength +
              geom.forwardPayloadLength))) =>
            if o.2 = u then some ((x.2.2.c.req.back.hops[0]'(Nat.zero_lt_of_lt
                x.2.2.c.pos.isLt)).name,
              ((RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 msg
                ⟨0, Nat.zero_lt_of_lt x.2.2.c.pos.isLt⟩).1, y)) else none)
          (fun y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
              Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
            (cipher.encrypt ((Util.Bytes.ofVector x.2.2.o.1.2.2.1).extract 0 48).data
              ((Util.Bytes.ofVector x.2.2.o.1.2.2.1).extract 48 64) (Util.Bytes.ofVector y))) {})
        (A.guess x.2.2.st (backStrExitW0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x
            U (Util.Bytes.ofVector u)).onion)).run'
          x.2.2.log := by
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hj := hj0.trans (RSOR.path_size nike x.2.2.c.req.fwd
    [.recipient x.2.2.c.req.receiver]).symm
  rw [backRun0_last nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v hp hT,
      backPlainS0_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U hp,
    onionBlock_last nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 (drawKeys nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x) default) default) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) hj,
    lastRelay_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun h o => if h =
        Role.sender ∧ o.1 = (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1
        x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length - 1, Nat.sub_one_lt (Nat.ne_of_gt
        (Nat.zero_lt_of_lt x.2.2.c.pos.isLt))⟩).1 then none else (fun h o => if h = Role.relay then
        stepOf geom (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2 (drawElem nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join o))
        else RSOR.proc nike cipher macS kdfS streamS geom (x.2.2.keys h).2 o) h o) (fun h msg o =>
        if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS kdfS streamS geom
        x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike cipher macS kdfS streamS
        geom (x.2.2.keys h).2 msg o)
      (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
          geom.routingInfoLength) (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W
          x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS0 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W) x U))) x.2.2.c.req x.2.2.o.1 u v hr (Nat.zero_lt_of_lt
          x.2.2.c.pos.isLt) hbody hv]
  rfl

set_option maxHeartbeats 4000000 in
/-- **World 1 at the exit, played from a uniform keystream, is a game against the last-hop
relay under world 1's patch**: the relay's reply under the exit's header is replaced by the
onion sent on, and the sender refuses the header that goes with it. This holds when the
forward path's header builds. -/
theorem backRun1_last {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)) (U :
        KEMSphinx.Keystream geom) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hp : x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = (simulateQ (lastRelay nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun h o => if
          h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2
          (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS
          streamS geom (x.2.2.keys h).2 o) (fun h msg o => if h = Role.relay then replyOf cipher
          geom msg (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join
          o)) else RSOR.reply nike cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o)
          (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
          geom.routingInfoLength) (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W
          x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W) x U))) x.2.2.c.req.receiver (fun y => if y = u then
          backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U else v)
          (backStrExitW1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U
          (Util.Bytes.ofVector u)).patch)
        (A.guess x.2.2.st (backStrExitW1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x
            U (Util.Bytes.ofVector u)).onion)).run' x.2.2.log := by
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hKj : (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray[(drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2)]! = (restKeys (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default).1 default) := by
    unfold drawKeys
    exact toArray_getElem!_of_getElem? _ _ _
      (hopKeysWith_getElem nike kdfS _ _ _ _ _ (backPos_lt nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W x.2.2))
  have key := hdrRelay_onion_last (patch := (backStrExitW1 nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x U (Util.Bytes.ofVector u)).patch) nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS
      kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS streamS
      geom (x.2.2.keys h).2 o) (fun h msg o => if h = Role.relay then replyOf cipher geom msg
      (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike
      cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o) x.2.2.c.req
    x.2.2.o.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names x) default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U) (propStrTag nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS1
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W) x U) (fun y => if y = u then
        backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U else v) hj
    (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _) hT
  rw [← backMS1_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U hp, hKj] at key
  rw [propStrRun_eq_hdrRelay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) names (backPlace nike cipher macS kdfS streamS geom hvalid
      hmactag h16 W names) A _ _ _ x U u v, backViewS1_exit nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x U u hp]
  have cong : ∀ (impl impl' : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp))
      (oa : OracleComp (Protocols.RSOR.oracleSpec 𝒮) Bool) (log : Protocols.RSOR.Log 𝒮),
      impl = impl' → (simulateQ impl oa).run' log = (simulateQ impl' oa).run' log := by
    rintro _ _ _ _ rfl
    rfl
  exact cong _ _ _ _ key

set_option maxHeartbeats 4000000 in
/-- **World 1 at the exit is a game whose relay replies with the onion sent on**, in the form
of world 0's game with one encryption: the block of the onion sent on stands for the
encryption, its header for the header of the reply's first layer, and the sender refuses the
header that goes with it. This holds under the conditions of `backRun0_enc`. -/
theorem backRun1_enc {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)) (U :
        KEMSphinx.Keystream geom) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hp : x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = (simulateQ (Protocols.RSOR.withEnc (S := 𝒮) Role.relay (Util.Bytes.toVecN _
          (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength)
          (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U)) ++
          Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backMS1 nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W) x U)))
          (fun (h : Role) (o : Onion geom) => if h = Role.sender ∧ o.1 = backRefuse nike cipher
              macS kdfS streamS geom hvalid hmactag h16 W x then none
            else if h = Role.relay ∧ o.1 = (Util.Bytes.toVecN _ (Util.Bytes.ofVector
                (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (backMS1 nike
                cipher macS kdfS streamS geom hvalid hmactag h16 W x U)) ++ Util.Bytes.ofVector
                (propStrTag nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.backwardWith W) .relay names (backMS1 nike cipher macS kdfS streamS
                geom hvalid hmactag h16 W) x U))) then
              (if o.2 = u then some (Protocols.RSOR.Step.deliver x.2.2.c.req.msg
                  x.2.2.c.req.receiver) else none)
            else (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS
                streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag
                h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike
                cipher macS kdfS streamS geom (x.2.2.keys h).2 o) h o)
          (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS
              kdfS streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike
              cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o)
          (fun (msg : Msg geom) (_ : Onion geom) => Util.Bytes.toVecN
            (geom.payloadTagLength + geom.forwardPayloadLength)
            ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
              ++ KEMSphinx.RSOR.pad geom msg))
          (fun (_ : Msg geom) (o : Onion geom) (y : (Vector UInt8 (geom.payloadTagLength +
              geom.forwardPayloadLength))) =>
            if o.2 = u then some ((x.2.2.c.req.back.hops[x.2.2.c.pos]).name, ((backSentOn nike
                cipher macS kdfS streamS geom hvalid hmactag h16 W x).1, y)) else none)
          (fun _ : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
              (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W x).2) {})
        (A.guess x.2.2.st (backStrExitW1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x
            U (Util.Bytes.ofVector u)).onion)).run' x.2.2.log := by
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hj := hj0.trans (RSOR.path_size nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]).symm
  have hjk : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) ≤ (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).length := by
    unfold drawKeys
    rw [hopKeysWith_length]
    exact le_of_lt (backPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2)
  have hM := onionMsgStream_size_last nike macS streamS geom hvalid x.2.2.c.req x.2.2.o.1
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2)
    (Util.Bytes.ofVector U) hj0 (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _) hT
  have hMS := backMS1_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U hp
  have hHx : (onionOfStream nike cipher macS kdfS streamS geom (x.2.2.c.req.fwd.hops.length - 1)
      x.2.2.c.req x.2.2.o.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names x) default) default).toArray 0)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U) (Util.Bytes.ofVector
          (macS.mac (Util.Bytes.ofVector x.1) (backMS1 nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W x U))) (Util.Bytes.ofVector u)).1
      = (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
          geom.routingInfoLength) (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W
          x U)) ++ Util.Bytes.ofVector (propStrTag nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backMS1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W) x U))) := by
    rw [← hJ, onionOfStream_last_hdr nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c.req x.2.2.o.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2) (Util.Bytes.ofVector U) (macS.mac (Util.Bytes.ofVector x.1) (backMS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W x U)) u hj0 hjk
      (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _) hT hbody]
    unfold propStrTag
    rw [hMS, Util.Bytes.ofVector_toVecN _ hM]
  obtain ⟨hst, hrp⟩ := lastRes_exit nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c.req x.2.2.o.1 u v hr (Nat.zero_lt_of_lt x.2.2.c.pos.isLt) hbody hv
  have cong : ∀ (impl impl' : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp))
      (oa : OracleComp (Protocols.RSOR.oracleSpec 𝒮) Bool) (log : Protocols.RSOR.Log 𝒮),
      impl = impl' → (simulateQ impl oa).run' log = (simulateQ impl' oa).run' log := by
    rintro _ _ _ _ rfl
    rfl
  rw [backRun1_last nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v hp hT,
      backPlainS1_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U hp,
    onionBlock_last nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 (drawKeys nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x) default) default) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) hj]
  refine cong _ _ _ _ ?_
  unfold lastRelay Protocols.RSOR.withEnc backStrExitW1 Protocols.RSOR.BackwardChallenge.world1With
  refine Protocols.RSOR.oracle_patch_congr (S := 𝒮) _ {} _ _ _ _ (fun h o => ?_)
    (fun h m o => ?_)
  · rcases Classical.em (h = Role.sender ∧ o.1 = backRefuse nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x) with hs | hs
    · exact (ite_pos_inst _ hs).trans (congrArg pure (ite_pos_inst _ hs)).symm
    · refine (ite_neg_inst _ hs).trans ((ite_neg_inst _ (fun h2 => by cases h2.2)).trans ?_)
      exact congrArg pure ((ite_congr_inst _ _ fun _ => hst o.2).trans (ite_neg_inst _ hs).symm)
  · rcases Classical.em (h = Role.relay ∧ o.1 = (Util.Bytes.toVecN _ (Util.Bytes.ofVector
      (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (backMS1 nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W x U)) ++ Util.Bytes.ofVector (propStrTag nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) x U)))) with hc | hc
    · refine (ite_pos_inst _ ⟨hc.1, congrArg some (hHx.trans hc.2.symm)⟩).trans ?_
      refine Eq.trans (congrArg (Option.map _) ((ite_pos_inst _ hc).trans (hrp o.2 m))) ?_
      refine Eq.trans ?_ (ite_pos_inst _ hc).symm
      dsimp only
      rcases Classical.em (o.2 = u) with hy | hy
      · exact (congrArg (Option.map _) (ite_pos_inst _ hy)).trans (ite_pos_inst _ hy).symm
      · exact (congrArg (Option.map _) (ite_neg_inst _ hy)).trans (ite_neg_inst _ hy).symm
    · refine (ite_neg_inst _ (fun h2 => hc ⟨h2.1, (Option.some.inj h2.2).symm.trans hHx⟩)).trans
        ((ite_neg_inst _ hc).trans (ite_neg_inst _ hc).symm)

/-- **The game the two worlds share at the exit.** The relay answers the header of its layer of
the adversary's onion: it delivers the sender's message for the unchanged payload, and replies
to the first relay of the backward path with the header `hdr0` and the block `enc` gives for
the padded message. The sender refuses `refuse`. Of the challenger's randomness the game reads
the forward path's draw `f`. -/
def backExitRun {Oth : Type} {names : Role → Name}
    {A : (Protocols.RSOR.backwardWith W).Adversary} (x : (PropStrX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names Oth A)) (f : RSOR.Draw
        nike geom)
    (U : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (refuse hdr0 : Vector UInt8 geom.headerLength)
    (enc : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) → (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) : ProbComp Bool :=
  (simulateQ (Protocols.RSOR.withEnc (S := 𝒮) Role.relay (Util.Bytes.toVecN _ (Util.Bytes.ofVector
      (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream nike
      macS streamS geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness nike geom)
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2) (Util.Bytes.ofVector U))) ++ Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
      (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength)
      (onionMsgStream nike macS streamS geom x.2.2.c.req ((f, default, default, default) :
      RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U)))))))
      (fun (h : Role) (o : Onion geom) => if h = Role.sender ∧ o.1 = refuse then none
        else if h = Role.relay ∧ o.1 = (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN
            (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream nike macS streamS
            geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness nike geom)
            (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
            default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))) ++
            Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (Util.Bytes.ofVector
            (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream
            nike macS streamS geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness
            nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
            default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))))))) then
          (if o.2 = u then some (Protocols.RSOR.Step.deliver x.2.2.c.req.msg x.2.2.c.req.receiver)
              else none)
        else (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS
            geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS
            streamS geom (x.2.2.keys h).2 o) h o)
      (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS kdfS
          streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike cipher macS kdfS
          streamS geom (x.2.2.keys h).2 msg o)
      (fun (msg : Msg geom) (_ : Onion geom) => Util.Bytes.toVecN
        (geom.payloadTagLength + geom.forwardPayloadLength)
        ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ KEMSphinx.RSOR.pad geom msg))
      (fun (_ : Msg geom) (o : Onion geom) (y : (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength))) =>
        if o.2 = u then some ((x.2.2.c.req.back.hops[x.2.2.c.pos]).name, (hdr0, y)) else none)
      enc {})
    (A.guess x.2.2.st (exitOnion nike cipher macS streamS geom 0 x.2.2.c.req f (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
          (onionMsgStream nike macS streamS geom x.2.2.c.req ((f, default, default, default) :
          RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
          default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))))
      (Util.Bytes.ofVector u)))).run' x.2.2.log

/-- **The game at the exit with the relay's one encryption asked of an oracle.** -/
def backExitOracle {Oth : Type} {names : Role → Name}
    {A : (Protocols.RSOR.backwardWith W).Adversary} (x : (PropStrX nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names Oth A)) (f : RSOR.Draw
        nike geom)
    (U : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (refuse hdr0 : Vector UInt8 geom.headerLength) :
    OracleComp (Primitives.WideBlockCipher.decSpec (geom.payloadTagLength +
      geom.forwardPayloadLength)) Bool :=
  (simulateQ (Protocols.RSOR.viaEnc (S := 𝒮) Role.relay (Util.Bytes.toVecN _ (Util.Bytes.ofVector
      (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream nike
      macS streamS geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness nike geom)
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2) (Util.Bytes.ofVector U))) ++ Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
      (Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength)
      (onionMsgStream nike macS streamS geom x.2.2.c.req ((f, default, default, default) :
      RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names x) default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U)))))))
      (fun (h : Role) (o : Onion geom) => if h = Role.sender ∧ o.1 = refuse then none
        else if h = Role.relay ∧ o.1 = (Util.Bytes.toVecN _ (Util.Bytes.ofVector (Util.Bytes.toVecN
            (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream nike macS streamS
            geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness nike geom)
            (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
            default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))) ++
            Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (Util.Bytes.ofVector
            (Util.Bytes.toVecN (2 + nike.publicKeySize + geom.routingInfoLength) (onionMsgStream
            nike macS streamS geom x.2.2.c.req ((f, default, default, default) : RSOR.Randomness
            nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
            default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))))))) then
          (if o.2 = u then some (Protocols.RSOR.Step.deliver x.2.2.c.req.msg x.2.2.c.req.receiver)
              else none)
        else (fun h o => if h = Role.relay then stepOf geom (noneAns nike cipher macS kdfS streamS
            geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.proc nike cipher macS kdfS
            streamS geom (x.2.2.keys h).2 o) h o)
      (fun h msg o => if h = Role.relay then replyOf cipher geom msg (noneAns nike cipher macS kdfS
          streamS geom x.2.2.k.2 (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (join o)) else RSOR.reply nike cipher macS kdfS
          streamS geom (x.2.2.keys h).2 msg o)
      (fun (msg : Msg geom) (_ : Onion geom) => Util.Bytes.toVecN
        (geom.payloadTagLength + geom.forwardPayloadLength)
        ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ KEMSphinx.RSOR.pad geom msg))
      (fun (_ : Msg geom) (o : Onion geom) (y : (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength))) =>
        if o.2 = u then some ((x.2.2.c.req.back.hops[x.2.2.c.pos]).name, (hdr0, y)) else none) {})
    (A.guess x.2.2.st (exitOnion nike cipher macS streamS geom 0 x.2.2.c.req f (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1)
          (onionMsgStream nike macS streamS geom x.2.2.c.req ((f, default, default, default) :
          RSOR.Randomness nike geom) (groupElem nike (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
          default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U))))
      (Util.Bytes.ofVector u)))).run' x.2.2.log

/-- **The game at the exit asks its oracle once**: with the oracle answering one block by
`enc`, it is the game with the encryption given as the function `enc`. -/
theorem backExitOracle_once {Oth : Type} {names : Role → Name}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth A)
    (f : RSOR.Draw nike geom) (U : KEMSphinx.Keystream geom) (u : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)))
    (refuse hdr0 : Vector UInt8 geom.headerLength) (enc : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hw : x.2.2.log.WF)
    (hn : x.2.2.log.held.Nodup) :
    (simulateQ (Primitives.WideBlockCipher.decOnce enc)
        (backExitOracle nike cipher macS kdfS streamS geom hvalid hmactag h16 W x f U u refuse
            hdr0)).run' none
      = backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x f U u refuse hdr0 enc
          :=
  Protocols.RSOR.viaEnc_once (S := 𝒮) _ _ _ _ _ _ enc {} _ _ hw hn

/-- After the adversary's first phase the relays' log is well-formed and holds no onion
twice. -/
theorem backDraw_log (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary)
    (Oth : Type) (draw : ProbComp Oth) :
    ∀ D ∈ support (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth draw A),
      D.log.WF ∧ D.log.held.Nodup := by
  intro D hD
  unfold propDrawOf at hD
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hD
  obtain ⟨k, -, k₁, -, k₂, -, out, hout, o, -, d, -, rfl⟩ := hD
  exact simulateQ_run_preserves_inv_of_query _
    (fun log : Protocols.RSOR.Log 𝒮 => log.WF ∧ log.held.Nodup)
    (fun t log hw => fun y hy => ⟨Protocols.RSOR.oracle_wf _ _ _ t log hw.1 y hy,
      Protocols.RSOR.oracle_held_nodup _ _ _ t log hw.1 hw.2 y hy⟩) _ _
    ⟨⟨fun _ _ h => absurd h List.not_mem_nil, fun _ _ _ h => absurd h List.not_mem_nil⟩,
      List.nodup_nil⟩ out hout


set_option maxHeartbeats 4000000 in
/-- **World 1 at the exit is that game**: the sender refuses the header that goes with the
onion sent on, and the relay replies with that onion's header and block. This holds under the
conditions of `backRun0_enc`. -/
theorem back1_exitRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)) (U :
        KEMSphinx.Keystream geom) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hp : x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x x.2.2.o.1.1 U u
          (backRefuse nike cipher macS kdfS streamS geom hvalid hmactag h16 W x) (backSentOn nike
          cipher macS kdfS streamS geom hvalid hmactag h16 W x).1
        (fun _ => (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W x).2) := by
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hj := hj0.trans (RSOR.path_size nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]).symm
  have hMS : backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U = onionMsgStream
      nike macS streamS geom x.2.2.c.req
      ((x.2.2.o.1.1, default, default, default) : RSOR.Randomness nike geom) (groupElem nike
          (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
          .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2)
      (Util.Bytes.ofVector U) := backMS1_exit nike cipher macS kdfS streamS geom hvalid hmactag h16
          W x U hp
  have hO : (backStrExitW1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U
      (Util.Bytes.ofVector u)).onion = exitOnion nike cipher macS streamS geom 0 x.2.2.c.req
      x.2.2.o.1.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS1
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U))) (Util.Bytes.ofVector u) :=
    onionOfStream_last nike cipher macS kdfS streamS geom 0 x.2.2.c.req x.2.2.o.1 (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS1
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U))) (Util.Bytes.ofVector u) hj
          hbody
  rw [backRun1_enc nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v hp hT hr hbody
      hv, hO]
  unfold backExitRun propStrTag
  rw [hMS]

set_option maxHeartbeats 4000000 in
/-- **World 0 at the exit is that game too**: the sender refuses the header of the reply's last
layer, and the relay replies with the header of the reply's first layer and the encryption of
the padded message under the SURB's payload key. This holds under the conditions of
`backRun0_enc`. -/
theorem back0_exitRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A)) (U : KEMSphinx.Keystream geom) (u
        v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (hp :
        x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x x.2.2.o.1.1 U u
          (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg
          ⟨x.2.2.c.req.back.hops.length - 1, Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt
          x.2.2.c.pos.isLt))⟩).1 (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req
          x.2.2.o.1 x.2.2.c.req.msg ⟨0, Nat.zero_lt_of_lt x.2.2.c.pos.isLt⟩).1
        (fun y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
          (cipher.encrypt ((Util.Bytes.ofVector x.2.2.o.1.2.2.1).extract 0 48).data
            ((Util.Bytes.ofVector x.2.2.o.1.2.2.1).extract 48 64) (Util.Bytes.ofVector y))) := by
  have hb : 0 < x.2.2.c.req.back.hops.length := Nat.zero_lt_of_lt x.2.2.c.pos.isLt
  have hJ := backPos_exit nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 hp
  have hfl : 0 < x.2.2.c.req.fwd.hops.length := List.length_pos_iff.2 x.2.2.c.req.fwd_ne
  have hj0 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) + 1 = x.2.2.c.req.fwd.hops.length := by
    rw [hJ]
    omega
  have hj := hj0.trans (RSOR.path_size nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]).symm
  have hMS : backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U = onionMsgStream
      nike macS streamS geom x.2.2.c.req
      ((x.2.2.o.1.1, default, default, default) : RSOR.Randomness nike geom) (groupElem nike
          (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
          .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2)
      (Util.Bytes.ofVector U) := backMS0_exit nike cipher macS kdfS streamS geom hvalid hmactag h16
          W x U hp
  have hO : (backStrExitW0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U
      (Util.Bytes.ofVector u)).onion = exitOnion nike cipher macS streamS geom 0 x.2.2.c.req
      x.2.2.o.1.1 (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
      default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS0
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U))) (Util.Bytes.ofVector u) :=
    onionOfStream_last nike cipher macS kdfS streamS geom 0 x.2.2.c.req x.2.2.o.1 (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        x.2.2)
      (Util.Bytes.ofVector U) (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS0
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U))) (Util.Bytes.ofVector u) hj
          hbody
  obtain ⟨-, -, x0, sprp, hx0, -, -, -, hxs, -, -, -⟩ :=
    RSOR.reply_spec nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c.req x.2.2.o.1
        x.2.2.c.req.msg hr hb
  have hx0sz : geom.headerLength ≤ x0.size := by
    rw [ByteArray.size_extract] at hxs
    omega
  have hfst : ∀ m : Msg geom, (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req
      x.2.2.o.1 m
      ⟨0, hb⟩).1 = (RSOR.formBack nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1
          x.2.2.c.req.msg ⟨0, Nat.zero_lt_of_lt x.2.2.c.pos.isLt⟩).1 := fun m =>
    (formBack_fst nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 m ⟨0, hb⟩ x0 hx0
        hx0sz).trans
      (formBack_fst nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg ⟨0,
          hb⟩ x0 hx0 hx0sz).symm
  have hname : (x.2.2.c.req.back.hops[0]'hb).name = (x.2.2.c.req.back.hops[x.2.2.c.pos]).name := by
    have e : ∀ (i : ℕ) (hi : i < x.2.2.c.req.back.hops.length), i = 0 →
        (x.2.2.c.req.back.hops[0]'hb).name = (x.2.2.c.req.back.hops[i]'hi).name := fun i hi h => by
      subst h
      rfl
    exact e x.2.2.c.pos.val x.2.2.c.pos.isLt hp
  have cong : ∀ (Hv : Vector UInt8 geom.headerLength)
      (proc proc' : Role → Onion geom → Option (Protocols.RSOR.Scheme.Step 𝒮))
      (reply : Role → Msg geom → Onion geom → Option (Name × Onion geom))
      (inp : Msg geom → Onion geom → (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)))
      (fin fin' : Msg geom → Onion geom → (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength)) → Option (Name × Onion geom)) (enc : (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)) → (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)))
      (oa : OracleComp (Protocols.RSOR.oracleSpec 𝒮) Bool) (log : Protocols.RSOR.Log 𝒮),
      proc = proc' → fin = fin' →
        (simulateQ (Protocols.RSOR.withEnc (S := 𝒮) Role.relay Hv proc reply inp fin enc {})
          oa).run' log
        = (simulateQ (Protocols.RSOR.withEnc (S := 𝒮) Role.relay Hv proc' reply inp fin' enc {})
          oa).run' log := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl
    rfl
  rw [backRun0_enc nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v hp hT hr hbody
      hv, hO]
  unfold backExitRun propStrTag
  rw [hMS]
  refine cong _ _ _ _ _ _ _ _ _ _ (funext fun h => funext fun o => ?_)
    (funext fun m => funext fun o => funext fun y => ?_)
  · rcases Classical.em (h = Role.relay ∧ o.1 = _) with hc | hc
    · exact (ite_pos_inst _ hc).trans ((ite_neg_inst _
        (fun h2 => Role.noConfusion (hc.1.symm.trans h2.1))).trans (ite_pos_inst _ hc)).symm
    · refine (ite_neg_inst _ hc).trans ?_
      rcases Classical.em (h = Role.sender ∧ o.1 = (RSOR.formBack nike cipher macS kdfS streamS
          geom x.2.2.c.req x.2.2.o.1 x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length - 1,
          Nat.sub_one_lt (Nat.ne_of_gt (Nat.zero_lt_of_lt x.2.2.c.pos.isLt))⟩).1) with hs | hs
      · exact (ite_pos_inst _ hs).trans (ite_pos_inst _ hs).symm
      · exact (ite_neg_inst _ hs).trans ((ite_neg_inst _ hs).trans (ite_neg_inst _ hc)).symm
  · exact ite_congr_inst _ _ fun _ => by rw [hfst m, hname]

set_option maxHeartbeats 4000000 in
/-- World 0 at the exit as the common game, the headers it replies with and refuses from the
backward path's draw and the reply's ID. -/
theorem back0_exitHdr {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names
      (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
          geom.forwardPayloadLength))) A) (U : KEMSphinx.Keystream geom) (u v : (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)))
    (hp : x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike cipher
            macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W) x U u v
      = backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x x.2.2.o.1.1 U u
        (backHdrOf nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1.2.1 x.2.2.o.1.2.2.2
            (x.2.2.c.req.back.hops.length - 1))
        (backHdrOf nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1.2.1 x.2.2.o.1.2.2.2 0)
            (fun y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength) (cipher.encrypt
            ((Util.Bytes.ofVector x.2.2.o.1.2.2.1).extract 0 48).data ((Util.Bytes.ofVector
            x.2.2.o.1.2.2.1).extract 48 64) (Util.Bytes.ofVector y))) := by
  have hb : 0 < x.2.2.c.req.back.hops.length := Nat.zero_lt_of_lt x.2.2.c.pos.isLt
  obtain ⟨-, -, x0, sprp, hx0, -⟩ :=
    RSOR.reply_spec nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c.req x.2.2.o.1
        x.2.2.c.req.msg hr hb
  rw [back0_exitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v hp hT hr hbody
      hv,
    formBack_hdr nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c.req x.2.2.o.1
        x.2.2.c.req.msg ⟨x.2.2.c.req.back.hops.length - 1, Nat.sub_one_lt (Nat.ne_of_gt hb)⟩ x0
      hx0, formBack_hdr nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c.req x.2.2.o.1
          x.2.2.c.req.msg ⟨0, hb⟩ x0 hx0]
  rfl

set_option maxHeartbeats 4000000 in
/-- World 1 with the onion built like a reply layer, at the exit, as the common game: the
headers from the draw and the reply ID it draws for the onion, and the block it draws for the
encryption. This holds also when the onion sent on builds. -/
theorem back1_exitHdr {names : Role → Name}
    {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)).Adversary}
    (x : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names
      (RSOR.Randomness nike geom × (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16).X) A) (U : KEMSphinx.Keystream geom)
    (u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))
    (hp : x.2.2.c.pos.val = 0)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.fwd [.recipient x.2.2.c.req.receiver]) 1)
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1)
    (hbody : (RSOR.body nike macS kdfS streamS geom x.2.2.c.req x.2.2.o.1).size =
        geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true)
    (hx : ∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike x.2.2.c.req.back
      [.surbReply x.2.2.o.2.1.2.2.2]) x.2.2.o.2.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩
          : ByteArray) 0 = .ok x0) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16))
        (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16)) x U u v
      = backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) x x.2.2.o.1.1 U u
        (backHdrOf nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.2.1.1 x.2.2.o.2.1.2.2.2
            (x.2.2.c.req.back.hops.length - 1))
        (backHdrOf nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.2.1.1 x.2.2.o.2.1.2.2.2
            0) (fun _ => x.2.2.o.2.2) := by
  obtain ⟨h1, h2, h3⟩ := replySwap_exit nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c x.2.2.o.2 hp
  rw [back1_exitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x U u v hp hT hr hbody hv]
  unfold backRefuse backSentOn
  rw [h1, h2, h3 hx]

/-- World 0 played from a uniform keystream, after the shared draws: the challenger's draws,
the block for a changed payload, the relay's MAC key and blinding seed, the encrypted block,
and its keystream. -/
def back0Inner {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) : ProbComp Bool := do
  let o ← backDraw0 nike geom
  let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let km ← $ᵗ (Vector UInt8 32)
  let seed ← $ᵗ (Vector UInt8 32)
  let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
      .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
      (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W) (km, seed, backSet nike cipher macS kdfS streamS geom hvalid hmactag
      h16 W D0 o) U u v

/-- **World 0 played from a uniform keystream is the shared draws and then `back0Inner`.** -/
theorem back0_pre (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary) :
    PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names _ (backDraw0 nike geom) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) A (backMS0 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 W) (backPlainS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W)
            (backViewS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W)))
      =ᵈ (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names Unit (pure ()) A >>= back0Inner nike cipher
          macS kdfS streamS geom hvalid hmactag h16 W) := by
  unfold PRGScheme.prgIdealExperiment propStreamAdv back0Inner
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun seed => propDrawOf_set nike cipher macS kdfS streamS geom hvalid
      hmactag h16 W names A _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun D0 => ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
      EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
      EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun u =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  exact EvalDistEq.rfl

/-- The game the two worlds share at the exit, after the shared draws, from the forward path's
draw, a draw and a reply ID for the reply's headers, and an encryption. -/
def backEX {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} (D0 : PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
    names Unit A)
    (km seed : Vector UInt8 32) (f : RSOR.Draw nike geom) (U : KEMSphinx.Keystream geom)
    (u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (d : RSOR.Draw nike
        geom) (sid : Vector UInt8 16) (enc : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    ProbComp Bool :=
  backExitRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D0) : PropStrX
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names Unit A) f U u
    (backHdrOf nike cipher macS kdfS streamS geom D0.c.req d sid (D0.c.req.back.hops.length - 1))
    (backHdrOf nike cipher macS kdfS streamS geom D0.c.req d sid 0) enc

/-- **The adversary against one encryption.** It makes the shared draws. When the relay is the
exit it draws what the exit game reads besides the encryption and plays that game through its
oracle; when the relay is on the backward path it plays world 0 and asks nothing. -/
def backExitAdv (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary) :
    ProbComp (OracleComp (Primitives.WideBlockCipher.decSpec (geom.payloadTagLength +
        geom.forwardPayloadLength)) Bool) :=
  (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
      .relay names Unit (pure ()) A) >>= fun D0 =>
    if D0.c.pos.val = 0 then do
      let f ← $ᵗ (RSOR.Draw nike geom)
      let d ← $ᵗ (RSOR.Draw nike geom)
      let sid ← $ᵗ (Vector UInt8 16)
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      pure (backExitOracle nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D0)
          : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names Unit A) f U u
        (backHdrOf nike cipher macS kdfS streamS geom D0.c.req d sid (D0.c.req.back.hops.length -
            1))
        (backHdrOf nike cipher macS kdfS streamS geom D0.c.req d sid 0))
    else back0Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 >>= fun b => pure
        (pure b)

set_option maxHeartbeats 4000000 in
/-- **The encrypt-once game for that adversary**: after the shared draws, the exit game with
the cipher under a uniform key and IV, or with a uniform block, for the encryption when the
relay is the exit, and world 0 when it is on the backward path. -/
theorem oneEnc_backExitAdv (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary) (b
    : Bool) :
    Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength + geom.forwardPayloadLength)
        (backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 W names A) b
      =ᵈ ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names Unit (pure ()) A) >>= fun D0 =>
        if D0.c.pos.val = 0 then do
          let k ← $ᵗ (Vector UInt8 48)
          let iv ← $ᵗ (Vector UInt8 16)
          let g ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let f ← $ᵗ (RSOR.Draw nike geom)
          let d ← $ᵗ (RSOR.Draw nike geom)
          let sid ← $ᵗ (Vector UInt8 16)
          let km ← $ᵗ (Vector UInt8 32)
          let seed ← $ᵗ (Vector UInt8 32)
          let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let U ← $ᵗ (KEMSphinx.Keystream geom)
          backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed f U u d sid
              (fun x =>
            if b then Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
                (cipher.encrypt k.toArray (Util.Bytes.ofVector iv)
              (Util.Bytes.ofVector x)) else g)
        else back0Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0) := by
  unfold Primitives.WideBlockCipher.oneEncExp backExitAdv
  simp only [bind_assoc]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun iv =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun k =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun D0 hD0 => ?_
  obtain ⟨hw, hn⟩ := backDraw_log nike cipher macS kdfS streamS geom hvalid hmactag h16 W names A
      Unit (pure ()) D0 hD0
  by_cases hp : D0.c.pos.val = 0
  · simp only [hp, ↓reduceIte, bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun iv => EvalDistEq.bind_right
        _ fun g => EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
        EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right
        _ fun seed => EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun U => Eq.mpr
        (congrArg (· =ᵈ _) (backExitOracle_once nike cipher macS kdfS streamS geom hvalid hmactag
        h16 W ((km, seed, D0) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) f U u _ _ _ hw hn)) EvalDistEq.rfl
  · simp only [hp, ↓reduceIte, bind_assoc, pure_bind, simulateQ_pure, StateT.run'_eq,
      StateT.run_pure, map_pure, bind_pure]
    exact (OracleComp.EvalDistEq.bind_const _ _).trans
      ((OracleComp.EvalDistEq.bind_const _ _).trans (OracleComp.EvalDistEq.bind_const _ _))

set_option maxHeartbeats 4000000 in
/-- **At the exit, after the shared draws, world 0 is the exit game with the cipher under a
uniform key and IV**, off the draws that are not good. -/
theorem back0_exit_real {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) (hp : D0.c.pos.val = 0) :
    |(Pr{let b ← back0Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0}[b =
        true]).toReal
      - (Pr{let b ← (do
          let k ← $ᵗ (Vector UInt8 48)
          let iv ← $ᵗ (Vector UInt8 16)
          let g ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let f ← $ᵗ (RSOR.Draw nike geom)
          let d ← $ᵗ (RSOR.Draw nike geom)
          let sid ← $ᵗ (Vector UInt8 16)
          let km ← $ᵗ (Vector UInt8 32)
          let seed ← $ᵗ (Vector UInt8 32)
          let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let U ← $ᵗ (KEMSphinx.Keystream geom)
          backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed f U u d sid
              (fun x =>
            if true then Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
                (cipher.encrypt k.toArray (Util.Bytes.ofVector iv)
              (Util.Bytes.ofVector x)) else g))}[b = true]).toReal|
    ≤ (Pr{let p ← (do
        let o ← backDraw0 nike geom
        let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        pure (o, v))}[¬ backGoodX nike cipher macS kdfS streamS geom D0.c.req p.1.1 p.2]).toReal :=
            by
  have h1 : back0Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0
      = ((do
          let o ← backDraw0 nike geom
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)) >>= fun p => do
        let km ← $ᵗ (Vector UInt8 32)
        let seed ← $ᵗ (Vector UInt8 32)
        let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        let U ← $ᵗ (KEMSphinx.Keystream geom)
        propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) A (backMS0 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 W) (backPlainS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W)
            (backViewS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (km, seed, backSet
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 p.1) U u p.2) := by
    unfold back0Inner
    simp only [bind_assoc, pure_bind]
  have hk : ∀ sk : Vector UInt8 64,
      (Util.Bytes.toVecN 48 ((Util.Bytes.ofVector sk).extract 0 48)).toArray
        = ((Util.Bytes.ofVector sk).extract 0 48).data := fun sk => by
    have hs : ((Util.Bytes.ofVector sk).extract 0 48).size = 48 := by
      rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
      rfl
    generalize (Util.Bytes.ofVector sk).extract 0 48 = X at hs ⊢
    have hd : ∀ v : Vector UInt8 48, v.toArray = (Util.Bytes.ofVector v).data := fun _ => rfl
    rw [hd, Util.Bytes.ofVector_toVecN _ hs]
  have hiv : ∀ sk : Vector UInt8 64,
      Util.Bytes.ofVector (Util.Bytes.toVecN (64 - 48) ((Util.Bytes.ofVector sk).extract 48 64))
        = (Util.Bytes.ofVector sk).extract 48 64 := fun sk => by
    have hs : ((Util.Bytes.ofVector sk).extract 48 64).size = 64 - 48 := by
      rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
      rfl
    exact Util.Bytes.ofVector_toVecN _ hs
  have h2 := KEMSphinx.abs_prEvent_bind_sub_le_bad
    (do
      let o ← backDraw0 nike geom
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      pure (o, v))
    (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          A (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS0 nike
          cipher macS kdfS streamS geom hvalid hmactag h16 W) (backViewS0 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W) (km, seed, backSet nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D0 p.1) U u p.2)
    (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed p.1.1.1 U u
          p.1.1.2.1 p.1.1.2.2.2
        (fun x : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength) (cipher.encrypt
          (Util.Bytes.toVecN 48 ((Util.Bytes.ofVector p.1.1.2.2.1).extract 0 48)).toArray
          (Util.Bytes.ofVector (Util.Bytes.toVecN (64 - 48)
            ((Util.Bytes.ofVector p.1.1.2.2.1).extract 48 64))) (Util.Bytes.ofVector x))))
    (fun p => ¬ backGoodX nike cipher macS kdfS streamS geom D0.c.req p.1.1 p.2) (fun p hg => by
      obtain ⟨hT, hr, hbody, hv⟩ := not_not.mp hg
      refine bind_congr fun km => bind_congr fun seed => bind_congr fun u => bind_congr fun U => ?_
      rw [hk, hiv]
      exact back0_exitHdr nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed,
          backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 p.1) : PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength))) A) U u p.2 hp hT hr hbody hv)
  have h3 : ((do
        let o ← backDraw0 nike geom
        let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        pure (o, v)) >>= fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed p.1.1.1 U u
          p.1.1.2.1 p.1.1.2.2.2
        (fun x : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength) (cipher.encrypt
          (Util.Bytes.toVecN 48 ((Util.Bytes.ofVector p.1.1.2.2.1).extract 0 48)).toArray
          (Util.Bytes.ofVector (Util.Bytes.toVecN (64 - 48)
            ((Util.Bytes.ofVector p.1.1.2.2.1).extract 48 64))) (Util.Bytes.ofVector x))))
      =ᵈ (do
        let k ← $ᵗ (Vector UInt8 48)
        let iv ← $ᵗ (Vector UInt8 16)
        let g ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        let f ← $ᵗ (RSOR.Draw nike geom)
        let d ← $ᵗ (RSOR.Draw nike geom)
        let sid ← $ᵗ (Vector UInt8 16)
        let km ← $ᵗ (Vector UInt8 32)
        let seed ← $ᵗ (Vector UInt8 32)
        let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        let U ← $ᵗ (KEMSphinx.Keystream geom)
        backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed f U u d sid (fun
            x : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength) (cipher.encrypt
            k.toArray (Util.Bytes.ofVector iv) (Util.Bytes.ofVector x)))) := by
    unfold backDraw0
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.trans (evalDistEq_exit0 (fun k iv f d sid km seed u U =>
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 km seed f U u d sid (fun x
          : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) => Util.Bytes.toVecN
          (geom.payloadTagLength + geom.forwardPayloadLength) (cipher.encrypt k.toArray
          (Util.Bytes.ofVector iv) (Util.Bytes.ofVector x))))) ?_
    exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun iv =>
      (OracleComp.EvalDistEq.bind_const _ _).symm
  rw [h1]
  refine le_of_eq_of_le ?_ h2
  rw [h3 (fun b => b = true)]
  rfl

set_option maxHeartbeats 4000000 in
/-- **At the exit, after the shared draws, world 1 with the onion built like a reply layer is
the exit game with a uniform block for the encryption**, off the draws that are not good or on
which the onion sent on does not build. -/
theorem back1_exit_ideal {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike
    cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit A) (hp : D0.c.pos.val = 0) :
    |(Pr{let b ← (do
          let k ← $ᵗ (Vector UInt8 48)
          let iv ← $ᵗ (Vector UInt8 16)
          let g ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let f ← $ᵗ (RSOR.Draw nike geom)
          let d ← $ᵗ (RSOR.Draw nike geom)
          let sid ← $ᵗ (Vector UInt8 16)
          let km ← $ᵗ (Vector UInt8 32)
          let seed ← $ᵗ (Vector UInt8 32)
          let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          let U ← $ᵗ (KEMSphinx.Keystream geom)
          backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
              kdfS streamS geom hvalid hmactag h16) D0 km seed f U u d sid (fun x =>
            if false then Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
                (cipher.encrypt k.toArray (Util.Bytes.ofVector iv)
              (Util.Bytes.ofVector x)) else g))}[b = true]).toReal
      - (Pr{let b ← back1Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap
          nike cipher macS kdfS streamS geom hvalid hmactag h16) D0}[b = true]).toReal|
    ≤ (Pr{let p ← (do
      let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      pure (o, v))}[¬ (backGoodX nike cipher macS kdfS streamS geom D0.c.req p.1.1 p.2 ∧ ∃ x0,
          RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike D0.c.req.back [.surbReply
          p.1.2.1.2.2.2]) p.1.2.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0 =
          Except.ok x0)]).toReal := by
  have h1 : back1Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) D0 =ᵈ ((do
      let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      pure (o, v)) >>= (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16)) (km, seed, backSet nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 p.1) U u
          p.2)) := by
    unfold back1Inner
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun seed => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    exact EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap _ _ _
  have h2 := KEMSphinx.abs_prEvent_bind_sub_le_bad (do
      let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      pure (o, v)) (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16)) (km, seed, backSet nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 p.1) U u
          p.2) (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D0 km seed p.1.1.1 U u p.1.2.1.1 p.1.2.1.2.2.2 (fun _ =>
          p.1.2.2))
    (fun p => ¬ (backGoodX nike cipher macS kdfS streamS geom D0.c.req p.1.1 p.2 ∧ ∃ x0, RSOR.layer
        nike cipher macS kdfS streamS geom (RSOR.path nike D0.c.req.back [.surbReply
        p.1.2.1.2.2.2]) p.1.2.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0 =
        Except.ok x0)) (fun p hg => by
      obtain ⟨⟨hT, hr, hbody, hv⟩, hx⟩ := not_not.mp hg
      refine bind_congr fun km => bind_congr fun seed => bind_congr fun u => bind_congr fun U => ?_
      exact back1_exitHdr nike cipher macS kdfS streamS geom hvalid hmactag h16 ((km, seed, backSet
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D0 p.1) : PropStrX nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16)) .relay names
        (RSOR.Randomness nike geom × (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16).X) A) U u p.2 hp hT hr hbody hv hx)
  have h3 : ((do
      let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      pure (o, v)) >>= (fun p => do
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D0 km seed p.1.1.1 U u p.1.2.1.1 p.1.2.1.2.2.2 (fun _ =>
          p.1.2.2)))
      =ᵈ (do
        let k ← $ᵗ (Vector UInt8 48)
        let iv ← $ᵗ (Vector UInt8 16)
        let g ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        let f ← $ᵗ (RSOR.Draw nike geom)
        let d ← $ᵗ (RSOR.Draw nike geom)
        let sid ← $ᵗ (Vector UInt8 16)
        let km ← $ᵗ (Vector UInt8 32)
        let seed ← $ᵗ (Vector UInt8 32)
        let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        let U ← $ᵗ (KEMSphinx.Keystream geom)
        backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) D0 km seed f U u d sid (fun _ => g)) := by
    simp only [bind_assoc, pure_bind]
    refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (swapDraw_bind nike cipher macS kdfS
      streamS geom _ hvalid hmactag h16)) EvalDistEq.rfl) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun rx =>
      EvalDistEq.bind_right _ fun bx => OracleComp.EvalDistEq.bind_const _ _) ?_
    refine EvalDistEq.trans (evalDistEq_exit1 (fun g f d sid km seed u U =>
      backEX nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D0 km seed f U u d sid (fun _ => g))) ?_
    exact ((OracleComp.EvalDistEq.bind_const _ _).trans
      (OracleComp.EvalDistEq.bind_const _ _)).symm
  rw [abs_sub_comm, h1 (fun b => b = true)]
  refine le_of_eq_of_le ?_ h2
  rw [h3 (fun b => b = true)]
  rfl

/-- The hybrid for the exit case, after the shared draws: world 1 at the exit, world 0 on the
backward path. -/
def backExitMid {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit A) : ProbComp Bool :=
  if D0.c.pos.val = 0 then back1Inner nike cipher macS kdfS streamS geom hvalid hmactag h16
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 else back0Inner nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
      geom hvalid hmactag h16) D0

set_option maxHeartbeats 4000000 in
/-- **The exit.** World 0 played from a uniform keystream differs from the hybrid that plays
world 1 at the exit by at most the advantage of `backExitAdv` against one encryption, the
chance that the relay is the exit and world 0's draws are not good, and the chance that it is
the exit and world 1's draws are not good or the onion sent on does not build. -/
theorem backExit_le (names : Role → Name) (A : (Protocols.RSOR.backwardWith (replySwap nike cipher
    macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    |(Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A) >>= back0Inner nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
        true]).toReal
      - (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names Unit (pure ()) A) >>= backExitMid nike cipher macS kdfS streamS geom
          hvalid hmactag h16)}[b = true]).toReal|
    ≤ (Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun p => (D0, p)) <$> (do
          let o ← backDraw0 nike geom
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2]).toReal
      + (|(Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
          geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A) true)}[b =
          true]).toReal
          - (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
              geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
              A) false)}[b = true]).toReal|
        + (Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun p => (D0, p)) <$> (do
          let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ (backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2 ∧ ∃ x0,
            RSOR.layer nike cipher macS kdfS streamS geom
          (RSOR.path nike z.1.c.req.back [.surbReply z.2.1.2.1.2.2.2]) z.2.1.2.1.1
              (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0
            = Except.ok x0)]).toReal) := by
  have hR : |(Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names Unit (pure ()) A) >>= back0Inner nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
      true]).toReal
      - (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
          geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A) true)}[b =
          true]).toReal| ≤ (Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun p => (D0, p)) <$>
          (do
          let o ← backDraw0 nike geom
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2]).toReal := by
    rw [(oneEnc_backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16) names A true) (fun b => b = true)]
    refine KEMSphinx.abs_prEvent_bind_sub_le _ _ _ _ _ fun D0 => ?_
    by_cases hp : D0.c.pos.val = 0
    · rw [ite_eq_left hp, prEvent_map]
      refine (back0_exit_real nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16) D0 hp).trans
        (le_of_eq (congrArg ENNReal.toReal (prEvent_congr _ _ _ fun p => ?_)))
      exact ⟨fun hg => ⟨hp, hg⟩, fun hg => hg.2⟩
    · rw [ite_eq_right hp, sub_self, abs_zero]
      exact ENNReal.toReal_nonneg
  have hI : |(Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
      geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A) false)}[b =
      true]).toReal
      - (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names Unit (pure ()) A) >>= backExitMid nike cipher macS kdfS streamS geom
          hvalid hmactag h16)}[b = true]).toReal| ≤ (Pr{let z ← ((propDrawOf nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun
          p => (D0, p)) <$> (do
          let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ (backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2 ∧ ∃ x0,
            RSOR.layer nike cipher macS kdfS streamS geom
          (RSOR.path nike z.1.c.req.back [.surbReply z.2.1.2.1.2.2.2]) z.2.1.2.1.1
              (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0
            = Except.ok x0)]).toReal := by
    rw [(oneEnc_backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16) names A false) (fun b => b = true)]
    refine KEMSphinx.abs_prEvent_bind_sub_le _ _ _ _ _ fun D0 => ?_
    unfold backExitMid
    by_cases hp : D0.c.pos.val = 0
    · rw [ite_eq_left hp, ite_eq_left hp, prEvent_map]
      refine (back1_exit_ideal nike cipher macS kdfS streamS geom hvalid hmactag h16 D0 hp).trans
        (le_of_eq (congrArg ENNReal.toReal (prEvent_congr _ _ _ fun p => ?_)))
      exact ⟨fun hg => ⟨hp, hg⟩, fun hg => hg.2⟩
    · rw [ite_eq_right hp, ite_eq_right hp, sub_self, abs_zero]
      exact ENNReal.toReal_nonneg
  exact (abs_sub_le _ (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher
      (geom.payloadTagLength + geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names A) true)}[b = true]).toReal _).trans (add_le_add hR
    ((abs_sub_le _ (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength
        + geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A) false)}[b =
        true]).toReal _).trans
      (add_le_add le_rfl hI)))

set_option maxHeartbeats 4000000 in
/-- The game of the fresh-start step that plays world 1 at the exit is, after the shared draws,
the hybrid for the exit case. -/
theorem back0E_mid (names : Role → Name) (A : (Protocols.RSOR.backwardWith (replySwap nike cipher
    macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    back0E nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16) names A (backE1 nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) =ᵈ
        ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A) >>= backExitMid nike cipher macS kdfS streamS geom
        hvalid hmactag h16) := by
  unfold back0E
  refine (propDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16) names A (backDraw0 nike geom) _).trans
    (EvalDistEq.bind_right _ fun D0 => ?_)
  unfold backExitMid
  by_cases hp : D0.c.pos.val = 0
  · rw [ite_eq_left hp]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun U =>
        EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _
        fun v => EvalDistEq.bind_right _ fun seed => Eq.mpr (congrArg (· =ᵈ _) (ite_pos_inst _ hp))
        EvalDistEq.rfl) ?_
    exact (EvalDistEq.bind_right _ fun o => (EvalDistEq.bind_right _ fun U =>
        (EvalDistEq.bind_right _ fun km => (EvalDistEq.bind_right _ fun u => (EvalDistEq.bind_right
        _ fun v => OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
        D0)).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))
  · rw [ite_eq_right hp]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun U =>
        EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _
        fun v => EvalDistEq.bind_right _ fun seed => Eq.mpr (congrArg (· =ᵈ _) (ite_neg_inst _ hp))
        EvalDistEq.rfl) ?_
    unfold back0Inner
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap
        _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
        OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
        EvalDistEq.bind_right _ fun u => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
        EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v =>
        OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun km =>
        OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap
        _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun v =>
        EvalDistEq.bind_right _ fun km => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    exact EvalDistEq.rfl

set_option maxHeartbeats 4000000 in
/-- **The two worlds from a uniform keystream.** World 0 and world 1 with the onion built like
a reply layer, each played from a uniform header keystream at the honest relay, differ by at
most: at the exit, the advantage against one encryption and the chances of draws that are not
good; for the fresh start after the relay, the advantage in `dropGame` and the chance that the
reply's header does not build from the relay's layer on; and on the backward path, the chance
that the reply's header does not build and the chance that it builds and the onion sent on
does not. -/
theorem backUniform_le (names : Role → Name) (A : (Protocols.RSOR.backwardWith (replySwap nike
    cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16)) .relay names _ (backDraw0 nike geom) A (propStrRun nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16) names) A (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS0 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
        hvalid hmactag h16)) (backViewS0 nike cipher macS kdfS streamS geom hvalid hmactag h16
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal -
        (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) A (backMS1 nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16)) (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16)))))}[b = true]).toReal|
    ≤ ((Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun p => (D0, p)) <$> (do
          let o ← backDraw0 nike geom
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2]).toReal
        + (|(Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
            geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A)
            true)}[b = true]).toReal
            - (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
                geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
                hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
                A) false)}[b = true]).toReal|
          + (Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names Unit (pure ()) A) >>= fun D0 => (fun p => (D0, p)) <$> (do
          let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ (backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2 ∧ ∃ x0,
            RSOR.layer nike cipher macS kdfS streamS geom
          (RSOR.path nike z.1.c.req.back [.surbReply z.2.1.2.1.2.2.2]) z.2.1.2.1.1
              (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0
            = Except.ok x0)]).toReal))
      + (((Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names _ (backDraw0 nike geom) A)}[backBadT nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
            D]).toReal
          + dropAdvantage kdfS (backDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names A (backE1
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
              kdfS streamS geom hvalid hmactag h16))))
        + ((Pr{let D0 ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names Unit (pure ()) A)}[¬ D0.c.pos.val = 0 ∧ ¬ pathBuilds geom
            (RSOR.path nike
              D0.c.req.back [.surbReply default]) 1]).toReal
          + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
              A)}[backBadS nike cipher macS kdfS streamS geom hvalid hmactag h16
              D]).toReal)) := by
  have hX := backExit_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  have hD := back0E_sub_back0F_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap
      nike cipher macS kdfS streamS geom hvalid hmactag h16) names A (backE1 nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16))
  have hB := back0F_sub_back1_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  rw [(back0E_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 names A) (fun b => b =
      true)] at hD
  rw [(back0_pre nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16) names A) (fun b => b = true)]
  exact (abs_sub_le _ (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names Unit (pure ()) A) >>= backExitMid nike cipher macS kdfS streamS geom
      hvalid hmactag h16)}[b = true]).toReal _).trans
    (add_le_add hX ((abs_sub_le _
      (Pr{let b ← (back0F nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
          cipher macS kdfS streamS geom hvalid hmactag h16) names A (backE1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)))}[b = true]).toReal _).trans
      (add_le_add hD hB)))

set_option maxHeartbeats 4000000 in
/-- **SLU← for NIKE Sphinx, down to the comparison at the honest sender.** The advantage is at
most the advantage in telling the fresh forward onion from the onion built like a reply layer
in world 1 (`swapPair`, not bounded here), the terms of `backwardUnlinkable_le_stream` with
that onion sent on, and the terms of `backUniform_le`: at the exit the advantage against one
encryption, for the fresh start after the relay the advantage in `dropGame`, and the chances
of the draws these steps do not cover. -/
theorem backwardUnlinkable_le_sender (names : Role → Name)
    (A : (Protocols.RSOR.backwardWith (Protocols.RSOR.freshSwap (S := 𝒮))).Adversary) :
    ((Protocols.RSOR.backwardWith (Protocols.RSOR.freshSwap (S := 𝒮))).advantage names A).toReal
      ≤ ((Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)).advantage names
          (Protocols.RSOR.swapPair.cast (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16) A)).toReal
        + ((Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[backBad0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[backBad1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (backAdv0 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16) A))
        + keyAdvantage cipher macS kdfS streamS geom (backAdv1 nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16) A))
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) names) _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16) A) (backM0 nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (backViewT0 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[¬ (backM0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) x).size = (2 + nike.publicKeySize +
            geom.routingInfoLength)]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A) (backM1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewT1 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ (backM1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
            nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[¬ backGoodP0
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (backM0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backPlain0 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewE0 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16))).adv true)}[b = true]).toReal -
            (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A) (backM0 nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) (backPlain0 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (backViewE0 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b = true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
            (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) A))}[¬ backGoodP1 nike cipher macS kdfS streamS geom hvalid hmactag h16
            (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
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
            cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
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
            true]).toReal
          - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS
              kdfS streamS geom hvalid hmactag h16) A) (backMS1 nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
              (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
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
            cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal
          - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names _ (backDraw0 nike geom)
              (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
              (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) A) (backMS0 nike cipher macS kdfS streamS geom hvalid hmactag h16
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS0 nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) (backViewS0 nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
              h16)))))}[b = true]).toReal|
        + (((Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) (Protocols.RSOR.backwardWith.cast (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) A)) >>= fun D0 => (fun p => (D0, p)) <$> (do
          let o ← backDraw0 nike geom
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2]).toReal
        + (|(Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
            geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
                (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
                hvalid hmactag h16) A))
            true)}[b = true]).toReal
            - (Pr{let b ← (Primitives.WideBlockCipher.oneEncExp cipher (geom.payloadTagLength +
                geom.forwardPayloadLength) (backExitAdv nike cipher macS kdfS streamS geom hvalid
                hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
                (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
                    hvalid hmactag h16) A)) false)}[b = true]).toReal|
          + (Pr{let z ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names Unit (pure ()) (Protocols.RSOR.backwardWith.cast
                  (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) A)) >>= fun D0
                  => (fun p => (D0, p)) <$> (do
          let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)
          let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
          pure (o, v)))}[z.1.c.pos.val = 0
        ∧ ¬ (backGoodX nike cipher macS kdfS streamS geom z.1.c.req z.2.1.1 z.2.2 ∧ ∃ x0,
            RSOR.layer nike cipher macS kdfS streamS geom
          (RSOR.path nike z.1.c.req.back [.surbReply z.2.1.2.1.2.2.2]) z.2.1.2.1.1
              (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0
            = Except.ok x0)]).toReal))
      + (((Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names _ (backDraw0 nike geom) (Protocols.RSOR.backwardWith.cast (replySwap
              nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[backBadT nike cipher macS
              kdfS streamS
          geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
            D]).toReal
          + dropAdvantage kdfS (backDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names
                  (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
                  hvalid hmactag h16) A) (backE1
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
              kdfS streamS geom hvalid hmactag h16))))
        + ((Pr{let D0 ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names Unit (pure ()) (Protocols.RSOR.backwardWith.cast (replySwap
                nike cipher macS kdfS streamS geom hvalid hmactag h16) A))}[¬ D0.c.pos.val = 0 ∧ ¬
                pathBuilds geom
            (RSOR.path nike
              D0.c.req.back [.surbReply default]) 1]).toReal
          + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
              (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom
                  hvalid hmactag h16) A))}[backBadS nike cipher macS kdfS streamS geom hvalid
                  hmactag h16
              D]).toReal)))) :=
  (backwardUnlinkable_le_split nike cipher macS kdfS streamS geom hvalid hmactag h16 names A).trans
      (add_le_add le_rfl (add_le_add le_rfl (by
    rw [abs_sub_comm]
    exact backUniform_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names
        (Protocols.RSOR.backwardWith.cast (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16) A))))

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
