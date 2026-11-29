/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUShift
import Cryptlib.Protocols.Sphinx.NIKESphinxSLUDraws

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

/-! # SLU← for NIKE Sphinx: the two worlds on the backward path, joined

The fresh-start world of `NIKESphinxSLUDrop.lean` and world 1 with the onion built like a
reply layer, compared through one game. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- **A forwarding relay hands on one fresh block.** The relay answers its header once. So
when the block it hands on is, with `u`, `w` and `v` uniform, `w` for the block `u` and `v`
for any other, it is one uniform block. -/
theorem fwdRelay_fresh (procO : Role → Onion geom → Option (Protocols.RSOR.Scheme.Step 𝒮))
    (replyO : Role → Msg geom → Onion geom → Option (Name × Onion geom))
    (Hv : Protocols.RSOR.Scheme.Header 𝒮) (name : Name) (Lh : ByteArray) {α : Type}
    (oa : OracleComp (Protocols.RSOR.oracleSpec 𝒮) α) (log : Protocols.RSOR.Log 𝒮) :
    (do
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let w ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      (simulateQ (fwdRelay nike cipher macS kdfS streamS geom hvalid hmactag h16 procO replyO Hv
          name Lh (fun y => if y = u then w else v))
        oa).run' log)
      =ᵈ ($ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun g =>
        (simulateQ (fwdRelay nike cipher macS kdfS streamS geom hvalid hmactag h16 procO replyO Hv
            name Lh (fun _ => g)) oa).run' log) := by
  have h := (KEMSphinx.withDec_fresh (S := 𝒮) Role.relay Hv (fun o => o.2)
    (fun (o : Onion geom) (y : Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
      some (.forward name (split geom (Lh ++ Util.Bytes.ofVector y))))
    (fun _ _ _ => none) procO replyO {} (fun _ _ _ _ => rfl) oa log).map Prod.fst
  simp only [map_bind] at h
  exact h

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **Two headers are the same up to hop `j` when what hop `j`'s keystream head masks comes out
the same**, the hops in front are the same, and hop `j` has the same element and tagging
function. What lies after hop `j` may differ. -/
theorem layerHdr_join (ks ks' : ℕ → ByteArray) (tag tag' : ℕ → ByteArray → ByteArray)
    (ge ge' : ℕ → ByteArray) (filler filler' : ByteArray) (path path' : Array PathHop)
    (j : ℕ) (hj : j + 1 < path.size) (hj' : j + 1 < path'.size)
    (h : ∀ i < j, ks i = ks' i ∧ tag i = tag' i ∧ ge i = ge' i
      ∧ path[i]!.commands = path'[i]!.commands ∧ path[i + 1]!.id = path'[i + 1]!.id)
    (hgj : ge j = ge' j) (htj : tag j = tag' j)
    (hX : xorBytes (hopContent nike geom ks tag ge filler path j)
        ((ks j).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
            geom.perHopRoutingInfoLength))
      = xorBytes (hopContent nike geom ks' tag' ge' filler' path' j)
        ((ks' j).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
            geom.perHopRoutingInfoLength)))
    (hT : (nikeHdrTrace geom ks tag ge filler path (path.size - j)).isSome)
    (hT' : (nikeHdrTrace geom ks' tag' ge' filler' path' (path'.size - j)).isSome)
    (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops) (hn' : path'.size ≤ geom.nrHops)
    (hfill : filler.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hfill' : filler'.size = (geom.nrHops - path'.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hks' : ∀ k,
        (ks' k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htag : ∀ i m, (tag i m).size = macLength) (htag' : ∀ i m, (tag' i m).size = macLength)
    (hcmd : path[j]!.commands = []) (hcmd' : path'[j]!.commands = [])
    (hgej : (ge j).size = nike.publicKeySize)
    (hge1 : (ge (j + 1)).size = nike.publicKeySize)
    (hge1' : (ge' (j + 1)).size = nike.publicKeySize) :
    nikeHdrTrace geom ks tag ge filler path path.size
        = nikeHdrTrace geom ks' tag' ge' filler' path' path'.size
      ∧ ∀ i, i ≤ j → layerHdr geom ks tag ge filler path i
        = layerHdr geom ks' tag' ge' filler' path' i := by
  have hpad : (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty)
      = (if j > 0 then KEMSphinx.padAt geom ks' (j - 1) else ByteArray.empty) := by
    by_cases h0 : j > 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      exact KEMSphinx.padAt_congr geom ks ks' (j - 1) fun m hm => (h m (by omega)).1
    · rw [ite_eq_right h0, ite_eq_right h0]
  have hM : hdrMsg geom ks tag ge filler path j = hdrMsg geom ks' tag' ge' filler' path' j := by
    rw [(hdrMsg_content nike geom ks tag ge filler path j hj hnnh hle hrouting hn hfill hks htag
        hcmd hT hge1).1,
      (hdrMsg_content nike geom ks' tag' ge' filler' path' j hj' hnnh hle hrouting hn' hfill'
        hks' htag' hcmd' hT' hge1').1, hX, hpad, hgj]
  exact layerHdr_front nike geom ks ks' tag tag' ge ge' filler filler' path path' j (by omega)
    (by omega) h hM htj hT hT' hnnh hle hn hn' hfill hfill' htag htag' hgej (hgj ▸ hgej)

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- What hop `j`'s keystream masks reads that keystream through its tail only. -/
theorem hopContent_congr_tail (ks ks' : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray)
    (ge : ℕ → ByteArray) (filler : ByteArray) (path : Array PathHop) (j : ℕ)
    (hj : j + 1 < path.size)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (hks' : ∀ k, (ks' k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (h : ∀ i, i ≠ j → ks i = ks' i)
    (hr : (ks j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength) =
        (ks' j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)) :
    hopContent nike geom ks tag ge filler path j = hopContent nike geom ks' tag ge filler path j :=
  hopContent_congr nike geom ks ks' tag tag ge ge filler path j hj
    (fun i hi => ⟨h i (by omega), rfl, rfl⟩)
    (padAt_congr_rest geom ks ks' hks hks' j (fun i hi => h i (by omega)) hr)

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The keystream shift at hop `j`.** Two headers are the same up to hop `j` when the head of
hop `j`'s keystream in one is its head in the other, shifted by the difference of what the two
mask. -/
theorem layerHdr_shift (ks ks' : ℕ → ByteArray) (tag tag' : ℕ → ByteArray → ByteArray)
    (ge ge' : ℕ → ByteArray) (filler filler' : ByteArray) (path path' : Array PathHop)
    (j : ℕ) (hj : j + 1 < path.size) (hj' : j + 1 < path'.size)
    (h : ∀ i < j, ks i = ks' i ∧ tag i = tag' i ∧ ge i = ge' i
      ∧ path[i]!.commands = path'[i]!.commands ∧ path[i + 1]!.id = path'[i + 1]!.id)
    (hgj : ge j = ge' j) (htj : tag j = tag' j)
    (hhead : (ks' j).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength)
      = xorBytes ((ks j).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
          (j + 1) * geom.perHopRoutingInfoLength))
        (xorBytes (hopContent nike geom ks tag ge filler path j)
          (hopContent nike geom ks' tag' ge' filler' path' j)))
    (hT : (nikeHdrTrace geom ks tag ge filler path (path.size - j)).isSome)
    (hT' : (nikeHdrTrace geom ks' tag' ge' filler' path' (path'.size - j)).isSome)
    (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops) (hn' : path'.size ≤ geom.nrHops)
    (hfill : filler.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hfill' : filler'.size = (geom.nrHops - path'.size) * geom.perHopRoutingInfoLength)
    (hks : ∀ k, (ks k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hks' : ∀ k,
        (ks' k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htag : ∀ i m, (tag i m).size = macLength) (htag' : ∀ i m, (tag' i m).size = macLength)
    (hcmd : path[j]!.commands = []) (hcmd' : path'[j]!.commands = [])
    (hgej : (ge j).size = nike.publicKeySize)
    (hge1 : (ge (j + 1)).size = nike.publicKeySize)
    (hge1' : (ge' (j + 1)).size = nike.publicKeySize) :
    nikeHdrTrace geom ks tag ge filler path path.size
        = nikeHdrTrace geom ks' tag' ge' filler' path' path'.size
      ∧ ∀ i, i ≤ j → layerHdr geom ks tag ge filler path i
        = layerHdr geom ks' tag' ge' filler' path' i := by
  have hc := (hdrMsg_content nike geom ks tag ge filler path j hj hnnh hle hrouting hn hfill hks
    htag hcmd hT hge1).2
  have hc' := (hdrMsg_content nike geom ks' tag' ge' filler' path' j hj' hnnh hle hrouting hn'
    hfill' hks' htag' hcmd' hT' hge1').2
  refine layerHdr_join nike geom ks ks' tag tag' ge ge' filler filler' path path' j hj hj' h hgj
    htj ?_ hT hT' hnnh hle hrouting hn hn' hfill hfill' hks hks' htag htag' hcmd hcmd' hgej hge1
    hge1'
  rw [hhead, KEMSphinx.xorBytes_shift _ _ _ (hc'.trans hc.symm) (by
    rw [ByteArray.size_extract, hks, hc']
    omega)]

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- **A header whose hops' functions are spliced at hop `j`**: its layers after hop `j` are
the layers of a header over the rest of the path, built from the spliced-in functions, with the
long filler followed by the front of the padding as its filler. -/
theorem layerHdr_spliceAt_drop (kf kg : ℕ → ByteArray) (tf tg : ℕ → ByteArray → ByteArray)
    (gf gg : ℕ → ByteArray) (fil : ByteArray) (path path' : Array PathHop) (j : ℕ)
    (hsz : path'.size + (j + 1) = path.size) (hn : path.size ≤ geom.nrHops)
    (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hfill : fil.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hkf : ∀ k, (kf k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hkg : ∀ k,
        (kg k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htf : ∀ i m, (tf i m).size = macLength) (htg : ∀ i m, (tg i m).size = macLength)
    (hc : ∀ m, m < path'.size → path'[m]!.commands = path[j + m + 1]!.commands)
    (hid : ∀ m, m + 1 < path'.size → path'[m + 1]!.id = path[j + m + 1 + 1]!.id)
    (r : ℕ) (hr : r < path'.size) :
    layerHdr geom kg tg gg (fil ++ frontPad geom (spliceAt j kf kg) j (path.size - 1)) path' r
      = layerHdr geom (spliceAt j kf kg) (spliceAt j tf tg) (spliceAt j gf gg) fil path
        (j + r + 1) := by
  have e : ∀ {α : Type} (f g : ℕ → α), (fun m => spliceAt j f g (j + m + 1)) = g :=
    fun f g => funext fun m => by
      rw [spliceAt_gt j f g (j + m + 1) (by omega)]
      congr 1
      omega
  have hks : ∀ k, (spliceAt j kf kg k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k ≤ j
    · rw [spliceAt_le j _ _ k hk]
      exact hkf k
    · rw [spliceAt_gt j _ _ k (by omega)]
      exact hkg _
  have htag : ∀ i m, (spliceAt j tf tg i m).size = macLength := fun i m => by
    by_cases hk : i ≤ j
    · rw [spliceAt_le j _ _ i hk]
      exact htf i m
    · rw [spliceAt_gt j _ _ i (by omega)]
      exact htg _ m
  have h := layerHdr_drop geom (spliceAt j kf kg) (spliceAt j tf tg) (spliceAt j gf gg) fil path
    path' j hsz hn hnnh hle hrouting hfill hks htag hc hid r hr
  rw [e kf kg, e tf tg, e gf gg] at h
  exact h

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- The mask between the tail of hop `j`'s keystream and the front of the padding `t` hops
later: the padding in front of hop `j`, then the stretches of the later hops' keystreams that
fall on it. It does not read hop `j`'s keystream. -/
def frontMask (ks : ℕ → ByteArray) (j : ℕ) : ℕ → ByteArray
  | 0 => (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty) ++
      KEMSphinx.zeroBytes geom.perHopRoutingInfoLength
  | t + 1 => xorBytes ((ks (j + t + 1)).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + t + 1 + 1) * geom.perHopRoutingInfoLength)
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + t + 1 + 1) *
          geom.perHopRoutingInfoLength + (j + 1) * geom.perHopRoutingInfoLength)) (frontMask ks j t)

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
theorem frontMask_size (ks : ℕ → ByteArray) (hks : ∀ k, (ks k).size = (geom.routingInfoLength +
    geom.perHopRoutingInfoLength)) (j t : ℕ)
    (hb : (j + t + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength)) : (frontMask geom ks j t).size = (j + 1) *
        geom.perHopRoutingInfoLength := by
  have e1 : (j + 1) * geom.perHopRoutingInfoLength = j * geom.perHopRoutingInfoLength +
      geom.perHopRoutingInfoLength := Nat.succ_mul _ _
  induction t with
  | zero =>
    have hb0 : (j + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := hb
    have hprev : (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty).size = j *
        geom.perHopRoutingInfoLength := by
      cases j with
      | zero => simp
      | succ i =>
        rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel]
        exact padAt_size geom ks hks i
          (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hb0)
    rw [frontMask, ByteArray.size_append, hprev, KEMSphinx.zeroBytes_size, e1]
  | succ t ih =>
    have e2 : (j + (t + 1) + 1) * geom.perHopRoutingInfoLength = (j + t + 1) *
        geom.perHopRoutingInfoLength + geom.perHopRoutingInfoLength := Nat.succ_mul _ _
    have e3 : (j + 1) * geom.perHopRoutingInfoLength ≤ (j + t + 1) * geom.perHopRoutingInfoLength
        := Nat.mul_le_mul_right _ (by omega)
    have e4 : (j + t + 1 + 1) * geom.perHopRoutingInfoLength = (j + t + 1) *
        geom.perHopRoutingInfoLength + geom.perHopRoutingInfoLength := Nat.succ_mul _ _
    have hb' : (j + t + 1 + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := hb
    rw [frontMask, Cryptlib.Protocols.Sphinx.Common.size_xorBytes, ByteArray.size_extract, hks]
    omega

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- The mask reads the keystreams of the hops other than `j` only. -/
theorem frontMask_congr (ks ks' : ℕ → ByteArray) (j t : ℕ) (h : ∀ m, m ≠ j → ks m = ks' m) :
    frontMask geom ks j t = frontMask geom ks' j t := by
  induction t with
  | zero =>
    rw [frontMask, frontMask]
    by_cases h0 : j > 0
    · rw [ite_eq_left h0, ite_eq_left h0,
        KEMSphinx.padAt_congr geom ks ks' (j - 1) fun m hm => h m (by omega)]
    · rw [ite_eq_right h0, ite_eq_right h0]
  | succ t ih => rw [frontMask, frontMask, ih, h (j + t + 1) (by omega)]

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The front of the padding `t` hops after hop `j` is the tail of hop `j`'s keystream under
that mask.** -/
theorem frontPad_mask (ks : ℕ → ByteArray) (hks : ∀ k, (ks k).size = (geom.routingInfoLength +
    geom.perHopRoutingInfoLength)) (j t : ℕ)
    (hb : (j + t + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength)) :
    frontPad geom ks j (j + t)
      = xorBytes ((ks j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1)
          * geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
          (frontMask geom ks j t) := by
  have e1 : (j + 1) * geom.perHopRoutingInfoLength = j * geom.perHopRoutingInfoLength +
      geom.perHopRoutingInfoLength := Nat.succ_mul _ _
  induction t with
  | zero =>
    have hb0 : (j + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := hb
    have hs : (KEMSphinx.padAt geom ks j).size = (j + 1) * geom.perHopRoutingInfoLength :=
      padAt_size geom ks hks j hb0
    have hprev : (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty).size = j *
        geom.perHopRoutingInfoLength := by
      cases j with
      | zero => simp
      | succ i =>
        rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel]
        exact padAt_size geom ks hks i
          (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hb0)
    have hp := padAt_step geom ks hks j
    rw [hks j] at hp
    have hT : ((ks j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size
        = (j + 1) * geom.perHopRoutingInfoLength := by
      rw [ByteArray.size_extract, hks]
      omega
    show (KEMSphinx.padAt geom ks j).extract 0 ((j + 1) * geom.perHopRoutingInfoLength) = _
    have h1 : (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty).size ≤ ((ks
        j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size
        := by
      rw [hprev, hT]
      omega
    have h2 : ((ks j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size
        - (if j > 0 then KEMSphinx.padAt geom ks (j - 1) else ByteArray.empty).size
        ≤ geom.perHopRoutingInfoLength := by
      rw [hprev, hT]
      omega
    rw [KEMSphinx.extract_all _ _ hs, hp, frontMask, xorBytes_pad _ _ geom.perHopRoutingInfoLength
        h1 h2]
  | succ t ih =>
    have e2 : (j + (t + 1) + 1) * geom.perHopRoutingInfoLength = (j + t + 1) *
        geom.perHopRoutingInfoLength + geom.perHopRoutingInfoLength := Nat.succ_mul _ _
    have e3 : (j + 1) * geom.perHopRoutingInfoLength ≤ (j + t + 1) * geom.perHopRoutingInfoLength
        := Nat.mul_le_mul_right _ (by omega)
    have hT : ((ks j).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size
        = (j + 1) * geom.perHopRoutingInfoLength := by
      rw [ByteArray.size_extract, hks]
      omega
    have e4 : (j + t + 1 + 1) * geom.perHopRoutingInfoLength = (j + t + 1) *
        geom.perHopRoutingInfoLength + geom.perHopRoutingInfoLength := Nat.succ_mul _ _
    have hb' : (j + t + 1 + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := hb
    have hK : ((ks (j + t + 1)).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
        (j + t + 1 + 1) * geom.perHopRoutingInfoLength)
        ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + t + 1 + 1) *
            geom.perHopRoutingInfoLength + (j + 1) * geom.perHopRoutingInfoLength)).size = (j + 1)
            * geom.perHopRoutingInfoLength := by
      rw [ByteArray.size_extract, hks]
      omega
    show frontPad geom ks j (j + t + 1) = _
    rw [frontPad_succ geom ks hks j (j + t) (Nat.le_add_right j t) (by omega), ih (by omega),
      frontMask, KEMSphinx.xorBytes_left_comm _ _ _ (hK.trans hT.symm)
        (hT.trans (frontMask_size geom ks hks j t (by omega)).symm)]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The path of a route from its hop `k` on** is the path from that hop on. -/
theorem path_drop_getElem! (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (k m : ℕ) (h : k + m < R.hops.length) :
    (RSOR.path nike (R.drop k) last)[m]! = (RSOR.path nike R last)[k + m]! := by
  have hl : (R.drop k).hops.length = R.hops.length - k := List.length_drop
  have hm : m < (R.drop k).hops.length := by omega
  have hg : (R.drop k).hops[m] = R.hops[k + m] := List.getElem_drop
  rw [RSOR.path_getElem! nike (R.drop k) last m hm, RSOR.path_getElem! nike R last (k + m) h, hg,
    hl]
  by_cases he : k + m + 1 = R.hops.length
  · rw [ite_eq_left he, ite_eq_left (by omega)]
  · rw [ite_eq_right he, ite_eq_right (by omega)]

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- Whether a header builds depends on its path through its length and whether its hops'
fragments build. -/
theorem nikeHdrTrace_isSome_path (ks ks' : ℕ → ByteArray) (tag tag' : ℕ → ByteArray → ByteArray)
    (ge ge' : ℕ → ByteArray) (filler filler' : ByteArray) (path path' : Array PathHop)
    (hs : path.size = path'.size)
    (hfr : ∀ mac mac' i, (nikeFragment geom path mac i).isOk
      = (nikeFragment geom path' mac' i).isOk) (t : ℕ) :
    (nikeHdrTrace geom ks tag ge filler path t).isSome
      = (nikeHdrTrace geom ks' tag' ge' filler' path' t).isSome := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [nikeHdrTrace, nikeHdrTrace]
    cases h : nikeHdrTrace geom ks tag ge filler path t with
    | none =>
      rw [h] at ih
      cases h' : nikeHdrTrace geom ks' tag' ge' filler' path' t with
      | none => rfl
      | some s' => rw [h'] at ih; cases ih
    | some s =>
      rw [h] at ih
      cases h' : nikeHdrTrace geom ks' tag' ge' filler' path' t with
      | none => rw [h'] at ih; cases ih
      | some s' =>
        dsimp only
        have hf : (nikeFragment geom path s.2 (path.size - 1 - t)).isOk
            = (nikeFragment geom path' s'.2 (path'.size - 1 - t)).isOk := by
          rw [← hs]
          exact hfr _ _ _
        cases hf1 : nikeFragment geom path s.2 (path.size - 1 - t) with
        | error e =>
          rw [hf1] at hf
          cases hf2 : nikeFragment geom path' s'.2 (path'.size - 1 - t) with
          | error e' => rfl
          | ok F' => rw [hf2] at hf; cases hf
        | ok F =>
          rw [hf1] at hf
          cases hf2 : nikeFragment geom path' s'.2 (path'.size - 1 - t) with
          | error e' => rw [hf2] at hf; cases hf
          | ok F' => rfl

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **Whether the header of a reply's path builds does not depend on the reply's ID.** -/
theorem pathBuilds_surbReply (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (s s' : Vector UInt8 16) (n : ℕ) :
    pathBuilds geom (RSOR.path nike R [.surbReply s]) n
      ↔ pathBuilds geom (RSOR.path nike R [.surbReply s']) n := by
  have hc : ∀ (b : ℕ) (t t' : Vector UInt8 16),
      (commandsToBytes b [RoutingCommand.surbReply t]).isOk
        = (commandsToBytes b [RoutingCommand.surbReply t']).isOk := fun b t t' => by
    simp only [commandsToBytes, RoutingCommand.toBytes, Except.isOk, Except.toBool, List.foldl,
      ByteArray.size_append, Util.Bytes.size_ofVector]
    split_ifs <;> rfl
  have hfr : ∀ (t t' : Vector UInt8 16) mac mac' i,
      (nikeFragment geom (RSOR.path nike R [.surbReply t]) mac i).isOk
        = (nikeFragment geom (RSOR.path nike R [.surbReply t']) mac' i).isOk :=
      fun t t' mac mac' i => by
    unfold nikeFragment
    rw [RSOR.path_size, RSOR.path_size]
    by_cases hi : i < R.hops.length
    · rw [RSOR.path_getElem! nike R _ i hi, RSOR.path_getElem! nike R _ i hi]
      dsimp only
      by_cases hl : i + 1 = R.hops.length
      · rw [ite_eq_left hl, ite_eq_left hl]
        have := hc (if (i == R.hops.length - 1) = true then geom.perHopRoutingInfoLength
          else geom.perHopRoutingInfoLength - geom.nextNodeHopLength) t t'
        generalize commandsToBytes _ [RoutingCommand.surbReply t] = e at this ⊢
        generalize commandsToBytes _ [RoutingCommand.surbReply t'] = e' at this ⊢
        cases e <;> cases e' <;>
          simp_all [bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]
      · rw [ite_eq_right hl, ite_eq_right hl]
        generalize commandsToBytes _ _ = e
        cases e <;> simp only [bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]
    · have hd : ∀ last, (RSOR.path nike R last)[i]! = default := fun last =>
        getElem!_neg _ _ (by rw [RSOR.path_size]; exact hi)
      rw [hd, hd]
      generalize commandsToBytes _ _ = e
      cases e <;> simp only [bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]
  unfold pathBuilds
  rw [nikeHdrTrace_isSome_path geom _ _ _ _ _ _ _ _ (RSOR.path nike R [.surbReply s])
    (RSOR.path nike R [.surbReply s']) ((RSOR.path_size nike R _).trans
      (RSOR.path_size nike R _).symm) (hfr s s') n]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The header of a route's path builds when its last hop's fragment does**: the hops before
the last have no commands. -/
theorem pathBuilds_route (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (h1 : pathBuilds geom (RSOR.path nike R last) 1) (n : ℕ) :
    pathBuilds geom (RSOR.path nike R last) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pathBuilds at ih ⊢
    rw [nikeHdrTrace]
    cases h : nikeHdrTrace geom (fun _ => ByteArray.empty) (fun _ _ => ByteArray.empty)
        (fun _ => ByteArray.empty) ByteArray.empty (RSOR.path nike R last) n with
    | none =>
      rw [h] at ih
      cases ih
    | some s =>
      dsimp only
      have hf : (nikeFragment geom (RSOR.path nike R last) s.2
          ((RSOR.path nike R last).size - 1 - n)).isOk = true := by
        by_cases hl : (RSOR.path nike R last).size - 1 - n = (RSOR.path nike R last).size - 1
        · obtain ⟨F, hF⟩ := pathBuilds_fragment geom (RSOR.path nike R last) h1
          rw [hl, nikeFragment_isOk geom _ s.2 ByteArray.empty, hF]
          rfl
        · have hsz := RSOR.path_size nike R last
          have hi : (RSOR.path nike R last).size - 1 - n < R.hops.length := by omega
          unfold nikeFragment
          rw [RSOR.path_getElem! nike R last _ hi]
          dsimp only
          rw [ite_eq_right (show ¬ ((RSOR.path nike R last).size - 1 - n + 1 = R.hops.length) by
            omega)]
          simp [commandsToBytes, bind, Except.bind, pure, Except.pure, Except.isOk,
            Except.toBool]
      cases hf1 : nikeFragment geom (RSOR.path nike R last) s.2
          ((RSOR.path nike R last).size - 1 - n) with
      | error e =>
        rw [hf1] at hf
        cases hf
      | ok F => rfl

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- A path changed at hop `k`, from hop `k + 1` on, is the path from there on. -/
theorem path_modify_extract (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (k i : ℕ) (f : PathHop → PathHop)
    (hi : k + 1 + i < R.hops.length) :
    (((RSOR.path nike R last).modify k f).extract (k + 1) R.hops.length)[i]!
      = (RSOR.path nike R last)[k + 1 + i]! := by
  have hps := RSOR.path_size nike R last
  have h1 : i < (((RSOR.path nike R last).modify k f).extract (k + 1) R.hops.length).size := by
    rw [Array.size_extract, Array.size_modify, hps]
    omega
  have h2 : k + 1 + i < (RSOR.path nike R last).size := by omega
  rw [getElem!_pos _ i h1, getElem!_pos _ (k + 1 + i) h2, Array.getElem_extract,
    Array.getElem_modify, ite_eq_right (by omega)]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **A header over a route whose hops' functions are spliced at hop `j`**: its layers after
hop `j` are the layers of a header over the route from hop `j + 1` on. -/
theorem layerHdr_spliceAt_route (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (kf kg : ℕ → ByteArray) (tf tg : ℕ → ByteArray → ByteArray)
    (gf gg : ℕ → ByteArray) (fil : ByteArray) (j : ℕ) (hj : j + 1 ≤ R.hops.length)
    (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hfill : fil.size = (geom.nrHops - R.hops.length) * geom.perHopRoutingInfoLength)
    (hkf : ∀ k, (kf k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hkg : ∀ k,
        (kg k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htf : ∀ i m, (tf i m).size = macLength) (htg : ∀ i m, (tg i m).size = macLength)
    (r : ℕ) (hr : j + 1 + r < R.hops.length) :
    layerHdr geom kg tg gg (fil ++ frontPad geom (spliceAt j kf kg) j (R.hops.length - 1))
        (RSOR.path nike (R.drop (j + 1)) last) r
      = layerHdr geom (spliceAt j kf kg) (spliceAt j tf tg) (spliceAt j gf gg) fil
        (RSOR.path nike R last) (j + r + 1) := by
  have hsz := RSOR.path_size nike R last
  have hsz' : (RSOR.path nike (R.drop (j + 1)) last).size = R.hops.length - (j + 1) :=
    (RSOR.path_size nike (R.drop (j + 1)) last).trans List.length_drop
  have e : ∀ m, j + m + 1 = j + 1 + m := fun m => by omega
  have h := layerHdr_spliceAt_drop geom kf kg tf tg gf gg fil (RSOR.path nike R last)
    (RSOR.path nike (R.drop (j + 1)) last) j (by rw [hsz, hsz']; omega)
    (by rw [hsz]; exact R.length_le) hnnh hle hrouting (by rw [hsz]; exact hfill) hkf hkg htf htg
    (fun m hm => by
      rw [e m, path_drop_getElem! nike geom R last (j + 1) m (by rw [hsz'] at hm; omega)])
    (fun m hm => by
      rw [e m, path_drop_getElem! nike geom R last (j + 1) (m + 1) (by rw [hsz'] at hm; omega)]
      rfl)
    r (by rw [hsz']; omega)
  rw [hsz] at h
  exact h

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **A header spliced at hop `j`, shifted onto a reference header.** The hops up to `j` have
the functions `kf`, `tf`, `gf`, hop `j`'s keystream the head `Uh` and the tail `Ut`; the hops
after have any functions. Up to hop `j` the header is the header from `kf`, `tf`, `gf` alone,
over a path that may differ after `j`, with hop `j`'s keystream the head `Uh` shifted by the
difference of what the two mask, and a zero tail. -/
theorem layerHdr_shift_splice (kf kg : ℕ → ByteArray) (tf tg : ℕ → ByteArray → ByteArray)
    (gf gg : ℕ → ByteArray) (fil fil' : ByteArray) (path path' : Array PathHop) (j : ℕ)
    (Uh Ut : ByteArray) (hUh : Uh.size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
        (j + 1) * geom.perHopRoutingInfoLength)) (hUt : Ut.size = ((j + 1) *
        geom.perHopRoutingInfoLength)) (hjp : ((j + 1) * geom.perHopRoutingInfoLength) ≤
        (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (hj : j + 1 < path.size) (hj' : j + 1 < path'.size)
    (hpath : ∀ i < j, path[i]!.commands = path'[i]!.commands ∧ path[i + 1]!.id = path'[i + 1]!.id)
    (hT : pathBuilds geom path (path.size - j)) (hT' : pathBuilds geom path' (path'.size - j))
    (hnnh : geom.nextNodeHopLength = nextNodeHopLength)
    (hle : geom.nextNodeHopLength ≤ geom.perHopRoutingInfoLength)
    (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hn : path.size ≤ geom.nrHops) (hn' : path'.size ≤ geom.nrHops)
    (hfill : fil.size = (geom.nrHops - path.size) * geom.perHopRoutingInfoLength)
    (hfill' : fil'.size = (geom.nrHops - path'.size) * geom.perHopRoutingInfoLength)
    (hkf : ∀ k, (kf k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hkg : ∀ k,
        (kg k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htf : ∀ i m, (tf i m).size = macLength) (htg : ∀ i m, (tg i m).size = macLength)
    (hcmd : path[j]!.commands = []) (hcmd' : path'[j]!.commands = [])
    (hgf : ∀ i, (gf i).size = nike.publicKeySize)
    (hgg : (spliceAt j gf gg (j + 1)).size = nike.publicKeySize) :
    nikeHdrTrace geom (spliceAt j (Function.update kf j (Uh ++ Ut)) kg) (spliceAt j tf tg)
        (spliceAt j gf gg) fil path path.size
        = nikeHdrTrace geom (Function.update kf j (xorBytes Uh (xorBytes (hopContent nike geom
            (spliceAt j (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg)
            (spliceAt j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom
            (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++
            KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' j)) ++
            KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path'
            path'.size
      ∧ ∀ i, i ≤ j → layerHdr geom (spliceAt j (Function.update kf j (Uh ++ Ut)) kg) (spliceAt j tf
          tg) (spliceAt j gf gg) fil path i
        = layerHdr geom (Function.update kf j (xorBytes Uh (xorBytes (hopContent nike geom
            (spliceAt j (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg)
            (spliceAt j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom
            (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++
            KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' j)) ++
            KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' i := by
  have hz : ∀ n, (KEMSphinx.zeroBytes n).size = n := KEMSphinx.zeroBytes_size
  have hsp : ∀ (V : ByteArray) (k : ℕ), V.size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) →
      (spliceAt j (Function.update kf j V) kg k).size = (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) := fun V k hV => by
    by_cases hk : k ≤ j
    · rw [spliceAt_le j _ _ k hk]
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
        exact hV
      · rw [Function.update_of_ne hkj]
        exact hkf k
    · rw [spliceAt_gt j _ _ k (by omega)]
      exact hkg _
  have hup : ∀ (V : ByteArray) (k : ℕ), V.size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) →
      (Function.update kf j V k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
          fun V k hV => by
    by_cases hkj : k = j
    · rw [hkj, Function.update_self]
      exact hV
    · rw [Function.update_of_ne hkj]
      exact hkf k
  have hsz : ∀ a b : ByteArray, a.size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
      (j + 1) * geom.perHopRoutingInfoLength) → b.size = ((j + 1) * geom.perHopRoutingInfoLength) →
      (a ++ b).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
    fun a b ha hb => by
      rw [ByteArray.size_append, ha, hb]
      omega
  have htl : ∀ a b : ByteArray, a.size = ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
      (j + 1) * geom.perHopRoutingInfoLength) → b.size = ((j + 1) * geom.perHopRoutingInfoLength) →
      (a ++ b).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength) = b :=
    fun a b ha hb => by
      have := Util.Bytes.extract_append_right a b
      rw [ha, hb, show ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
          geom.perHopRoutingInfoLength) + ((j + 1) * geom.perHopRoutingInfoLength) =
          (geom.routingInfoLength + geom.perHopRoutingInfoLength) from by omega] at this
      exact this
  have hx : (xorBytes Uh (xorBytes (hopContent nike geom (spliceAt j (Function.update kf j
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt j tf tg) (spliceAt j gf gg) fil path j)
      (hopContent nike geom (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++
      KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' j))).size =
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) := by
    rw [Cryptlib.Protocols.Sphinx.Common.size_xorBytes, hUh]
  have hcA : hopContent nike geom (spliceAt j (Function.update kf j (Uh ++ Ut)) kg) (spliceAt j tf
      tg) (spliceAt j gf gg) fil path j
      = hopContent nike geom (spliceAt j (Function.update kf j (KEMSphinx.zeroBytes
          ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
          geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt j tf tg) (spliceAt j gf gg) fil path
          j :=
    hopContent_congr_tail nike geom _ _ _ _ fil path j hj
      (fun k => hsp _ k (hsz _ _ hUh hUt)) (fun k => hsp _ k (hsz _ _ (hz _) hUt))
      (fun i hi => by
        by_cases hk : i ≤ j
        · rw [spliceAt_le j _ _ i hk, spliceAt_le j _ _ i hk, Function.update_of_ne hi,
            Function.update_of_ne hi]
        · rw [spliceAt_gt j _ _ i (by omega), spliceAt_gt j _ _ i (by omega)])
      (by
        rw [spliceAt_le j _ _ j le_rfl, spliceAt_le j _ _ j le_rfl, Function.update_self,
          Function.update_self, htl _ _ hUh hUt, htl _ _ (hz _) hUt])
  have hcR : hopContent nike geom (Function.update kf j (xorBytes Uh (xorBytes (hopContent nike
      geom (spliceAt j (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt
      j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom (Function.update kf j
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) tf gf fil' path' j)) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) tf gf fil' path' j
      = hopContent nike geom (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++
          KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' j :=
    hopContent_congr_tail nike geom _ _ _ _ fil' path' j hj'
      (fun k => hup _ k (hsz _ _ hx (hz _))) (fun k => hup _ k (hsz _ _ (hz _) (hz _)))
      (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi])
      (by rw [Function.update_self, Function.update_self, htl _ _ hx (hz _),
        htl _ _ (hz _) (hz _)])
  refine layerHdr_shift nike geom (spliceAt j (Function.update kf j (Uh ++ Ut)) kg)
      (Function.update kf j (xorBytes Uh (xorBytes (hopContent nike geom (spliceAt j
      (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt
      j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom (Function.update kf j
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) tf gf fil' path' j)) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) (spliceAt j tf tg) tf (spliceAt j gf gg) gf fil fil'
    path path' j hj hj'
    (fun i hi => ⟨by rw [spliceAt_le j _ _ i (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)], spliceAt_le j _ _ i (by omega),
      spliceAt_le j _ _ i (by omega), hpath i hi⟩)
    (spliceAt_le j _ _ j le_rfl) (spliceAt_le j _ _ j le_rfl) ?_
    ((nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path _).trans hT)
    ((nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ path' _).trans hT') hnnh hle hrouting hn hn' hfill
    hfill' (fun k => hsp _ k (hsz _ _ hUh hUt)) (fun k => hup _ k (hsz _ _ hx (hz _)))
    (fun i m => by
      by_cases hk : i ≤ j
      · rw [spliceAt_le j _ _ i hk]
        exact htf i m
      · rw [spliceAt_gt j _ _ i (by omega)]
        exact htg _ m) htf hcmd hcmd'
    (by rw [spliceAt_le j _ _ j le_rfl]; exact hgf j) hgg (hgf _)
  have e1 : (xorBytes Uh (xorBytes (hopContent nike geom (spliceAt j (Function.update kf j
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt j tf tg) (spliceAt j gf gg) fil path j)
      (hopContent nike geom (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++
      KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf fil' path' j)) ++
      KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength)).extract 0
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) = xorBytes Uh (xorBytes (hopContent nike geom (spliceAt j
      (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt
      j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom (Function.update kf j
      (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) tf gf fil' path' j)) := by
    have := Util.Bytes.extract_append_left (xorBytes Uh (xorBytes (hopContent nike geom (spliceAt j
        (Function.update kf j (KEMSphinx.zeroBytes ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength) ++ Ut)) kg)
        (spliceAt j tf tg) (spliceAt j gf gg) fil path j) (hopContent nike geom (Function.update kf
        j (KEMSphinx.zeroBytes ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
        geom.perHopRoutingInfoLength) ++ KEMSphinx.zeroBytes ((j + 1) *
        geom.perHopRoutingInfoLength))) tf gf fil' path' j))) (KEMSphinx.zeroBytes ((j + 1) *
        geom.perHopRoutingInfoLength))
    rw [hx] at this
    exact this
  have e2 : (Uh ++ Ut).extract 0 ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1)
      * geom.perHopRoutingInfoLength) = Uh := by
    have := Util.Bytes.extract_append_left Uh Ut
    rw [hUh] at this
    exact this
  rw [Function.update_self, spliceAt_le j _ _ j le_rfl, Function.update_self, e1, e2, hcA, hcR]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The difference of what hop `j`'s keystream masks in the reply's header, its hops' functions
spliced at hop `j`, and in the reference header. It reads hop `j`'s keystream through the tail
`Ut` only. -/
def backDelta (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (j : ℕ)
    (kf kg : ℕ → ByteArray) (tf tg : ℕ → ByteArray → ByteArray) (gf gg : ℕ → ByteArray)
    (Ut : ByteArray) : ByteArray :=
  xorBytes (hopContent nike geom (spliceAt j (Function.update kf j (KEMSphinx.zeroBytes
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ Ut)) kg) (spliceAt j tf tg) (spliceAt j gf gg) (RSOR.filler
      nike geom (RSOR.path nike q.back [.surbReply r.2.2.2]) r.2.1) (RSOR.path nike q.back
      [.surbReply r.2.2.2]) j) (hopContent nike geom (Function.update kf j (KEMSphinx.zeroBytes
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
      geom.perHopRoutingInfoLength) ++ KEMSphinx.zeroBytes ((j + 1) *
      geom.perHopRoutingInfoLength))) tf gf (RSOR.filler nike geom (RSOR.path nike q.back
      [.surbReply default]) default) (RSOR.path nike q.back [.surbReply default]) j)

omit cipher macS kdfS streamS hmactag h16 in
include hvalid in
/-- **The reply's header up to the honest relay, shifted onto the reference header.** With the
    hops' functions spliced at hop `j` of the backward path, the header of the reply's first layer
    and the header of its layer at hop `j` are those of the reference header: the front functions
    alone, a fixed reply ID and filler, and hop `j`'s keystream the shifted head with a zero tail.
    -/
theorem backHdr_shift (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (j : ℕ) (hj : j
    + 1 < q.back.hops.length) (kf kg : ℕ → ByteArray) (tf tg : ℕ → ByteArray → ByteArray) (gf gg :
    ℕ → ByteArray) (Uh Ut : ByteArray) (hUh : Uh.size = ((geom.routingInfoLength +
    geom.perHopRoutingInfoLength) - (j + 1) * geom.perHopRoutingInfoLength)) (hUt : Ut.size = ((j +
    1) * geom.perHopRoutingInfoLength)) (hkf : ∀ k, (kf k).size = (geom.routingInfoLength +
    geom.perHopRoutingInfoLength)) (hkg : ∀ k, (kg k).size = (geom.routingInfoLength +
    geom.perHopRoutingInfoLength)) (htf : ∀ i m, (tf i m).size = macLength) (htg : ∀ i m, (tg i
    m).size = macLength) (hgf : ∀ i, (gf i).size = nike.publicKeySize) (hgg : (gg 0).size =
    nike.publicKeySize) (hT : pathBuilds geom (RSOR.path nike q.back [.surbReply r.2.2.2]) 1) :
    backHdrBytes nike geom q r (spliceAt j (Function.update kf j (Uh ++ Ut)) kg) (spliceAt j tf tg)
    (spliceAt j gf gg) = backHdrBytes nike geom q default (Function.update kf j (xorBytes Uh
    (backDelta nike geom q r j kf kg tf tg gf gg Ut) ++ KEMSphinx.zeroBytes ((j + 1) *
    geom.perHopRoutingInfoLength))) tf gf ∧ layerHdr geom (spliceAt j (Function.update kf j (Uh ++
    Ut)) kg) (spliceAt j tf tg) (spliceAt j gf gg) (RSOR.filler nike geom (RSOR.path nike q.back
    [.surbReply r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) j = layerHdr geom
    (Function.update kf j (xorBytes Uh (backDelta nike geom q r j kf kg tf tg gf gg Ut) ++
    KEMSphinx.zeroBytes ((j + 1) * geom.perHopRoutingInfoLength))) tf gf (RSOR.filler nike geom
    (RSOR.path nike q.back [.surbReply default]) default) (RSOR.path nike q.back [.surbReply
    default]) j := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  unfold backDelta
  have hsz : ∀ last, (RSOR.path nike q.back last).size = q.back.hops.length :=
    RSOR.path_size nike q.back
  have hfil : ∀ (last : List RoutingCommand) (d : RSOR.Draw nike geom),
      (RSOR.filler nike geom (RSOR.path nike q.back last) d).size
        = (geom.nrHops - (RSOR.path nike q.back last).size) * geom.perHopRoutingInfoLength :=
      fun last d => by
    have hmul : (geom.nrHops - (RSOR.path nike q.back last).size) * geom.perHopRoutingInfoLength
        ≤ geom.routingInfoLength := by
      rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    unfold RSOR.filler
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hjp : ((j + 1) * geom.perHopRoutingInfoLength) ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    have h1 : ((j + 1) * geom.perHopRoutingInfoLength) ≤ geom.nrHops * geom.perHopRoutingInfoLength
        :=
      Nat.mul_le_mul_right _ (le_trans (le_of_lt hj) q.back.length_le)
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    omega
  have hcm : ∀ (last : List RoutingCommand) (i : ℕ), i + 1 < q.back.hops.length →
      (RSOR.path nike q.back last)[i]!.commands = [] := fun last i hi => by
    rw [RSOR.path_getElem! nike q.back last i (by omega)]
    exact ite_eq_right (by omega)
  have hid : ∀ (last last' : List RoutingCommand) (i : ℕ), i < q.back.hops.length →
      (RSOR.path nike q.back last)[i]!.id = (RSOR.path nike q.back last')[i]!.id :=
      fun last last' i hi => by
    rw [RSOR.path_getElem! nike q.back last i hi, RSOR.path_getElem! nike q.back last' i hi]
  obtain ⟨hTr, hL⟩ := layerHdr_shift_splice nike geom kf kg tf tg gf gg (RSOR.filler nike geom
      (RSOR.path nike q.back [.surbReply r.2.2.2]) r.2.1) (RSOR.filler nike geom (RSOR.path nike
      q.back [.surbReply default]) default) (RSOR.path nike q.back [.surbReply r.2.2.2]) (RSOR.path
      nike q.back [.surbReply default]) j Uh Ut hUh
    hUt hjp (by rw [hsz]; exact hj) (by rw [hsz]; exact hj)
    (fun i hi => ⟨(hcm _ i (by omega)).trans (hcm _ i (by omega)).symm,
      hid _ _ (i + 1) (by omega)⟩)
    (pathBuilds_route nike geom q.back _ hT _)
    (pathBuilds_route nike geom q.back _
      ((pathBuilds_surbReply nike geom q.back r.2.2.2 default 1).mp hT) _)
    hnnh (by omega) hrouting (by rw [hsz]; exact q.back.length_le)
    (by rw [hsz]; exact q.back.length_le) (hfil _ _) (hfil _ _) hkf hkg htf htg
    (hcm _ j hj) (hcm _ j hj) hgf
    (by rw [spliceAt_gt j _ _ (j + 1) (Nat.lt_succ_self j), Nat.sub_self]; exact hgg)
  refine ⟨?_, hL j le_rfl⟩
  unfold backHdrBytes
  rw [hTr, hL 0 (Nat.zero_le j)]
  rfl

omit nike cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The front of the padding of a header spliced at hop `j`** is the tail of hop `j`'s
keystream under a mask that reads the other hops' keystreams only. -/
theorem frontPad_spliceAt (kf kg : ℕ → ByteArray) (j t : ℕ) (V : ByteArray)
    (hkf : ∀ k, (kf k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hkg : ∀ k,
        (kg k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (hV : V.size =
        (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (hb : (j + t + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength)) :
    frontPad geom (spliceAt j (Function.update kf j V) kg) j (j + t)
      = xorBytes (V.extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (j + 1) *
          geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
        (frontMask geom (spliceAt j kf kg) j t) := by
  have hks : ∀ k, (spliceAt j (Function.update kf j V) kg k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => by
    by_cases hk : k ≤ j
    · rw [spliceAt_le j _ _ k hk]
      by_cases hkj : k = j
      · rw [hkj, Function.update_self]
        exact hV
      · rw [Function.update_of_ne hkj]
        exact hkf k
    · rw [spliceAt_gt j _ _ k (by omega)]
      exact hkg _
  rw [frontPad_mask geom _ hks j t hb, spliceAt_le j _ _ j le_rfl, Function.update_self,
    frontMask_congr geom _ (spliceAt j kf kg) j t (fun m hm => by
      by_cases hk : m ≤ j
      · rw [spliceAt_le j _ _ m hk, spliceAt_le j _ _ m hk, Function.update_of_ne hm]
      · rw [spliceAt_gt j _ _ m (by omega), spliceAt_gt j _ _ m (by omega)])]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- **The header of a route's path from a hop on builds when the route's does.** -/
theorem pathBuilds_drop (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (m : ℕ) (hm : m < R.hops.length)
    (h : pathBuilds geom (RSOR.path nike R last) 1) :
    pathBuilds geom (RSOR.path nike (R.drop m) last) 1 := by
  obtain ⟨F, hF⟩ := pathBuilds_fragment geom _ h
  have hs := RSOR.path_size nike R last
  have hs' : (RSOR.path nike (R.drop m) last).size = R.hops.length - m :=
    (RSOR.path_size nike (R.drop m) last).trans List.length_drop
  have hh : (RSOR.path nike (R.drop m) last)[R.hops.length - m - 1]!
      = (RSOR.path nike R last)[R.hops.length - 1]! := by
    rw [path_drop_getElem! nike geom R last m (R.hops.length - m - 1) (by omega)]
    congr 1
    omega
  have e : nikeFragment geom (RSOR.path nike (R.drop m) last) ByteArray.empty
      ((RSOR.path nike (R.drop m) last).size - 1 - 0) = .ok F := by
    rw [← hF]
    unfold nikeFragment
    rw [hs', hs, Nat.sub_zero, hh]
    simp only [beq_self_eq_true, ↓reduceIte]
  unfold pathBuilds
  rw [nikeHdrTrace, nikeHdrTrace]
  dsimp only
  rw [e]
  rfl

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The filler of a path has the length of its unused hops. -/
theorem filler_size (hrouting : geom.routingInfoLength = geom.perHopRoutingInfoLength * geom.nrHops)
    (hops : Array PathHop) (d : RSOR.Draw nike geom) :
    (RSOR.filler nike geom hops d).size
      = (geom.nrHops - hops.size) * geom.perHopRoutingInfoLength := by
  have hmul : (geom.nrHops - hops.size) * geom.perHopRoutingInfoLength
      ≤ geom.routingInfoLength := by
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold RSOR.filler
  rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
  omega

variable (W : Protocols.RSOR.BackSwap (sphinx nike cipher macS kdfS streamS geom hvalid hmactag
  h16))

/-- The keys of the hops of a draw's path, the honest relay's left open: the keys of the hops in
front of it are the path's own. -/
def backFrontKeys {names : Role → Name} {Oth : Type}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth A) : Array HopKeys :=
  (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (restKeys ((default, default, default),
      default) default)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        D).size).toArray

/-- **The keys of the hops after the honest relay on the backward path, from a fresh secret**
are the keys of the route from the challenge position on. -/
theorem backTail_keys {names : Role → Name} {Oth : Type}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names Oth A) (k : ℕ) (hp : D.c.pos.val = k + 1)
    (c' : nike.PrivateKey) (last : List RoutingCommand) :
    (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D)).2
      = RSOR.hopKeys nike kdfS c' (RSOR.path nike (D.c.req.back.drop D.c.pos) last)
        (RSOR.path nike (D.c.req.back.drop D.c.pos) last).size := by
  have hJ := backPos_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hS := backHops_size_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hlt : k + 1 < D.c.req.back.hops.length := hp ▸ D.c.pos.isLt
  have hl : (RSOR.path nike (D.c.req.back.drop D.c.pos) last).size
      = D.c.req.back.hops.length - (k + 1) := by
    refine (RSOR.path_size nike (D.c.req.back.drop D.c.pos) last).trans ?_
    show (D.c.req.back.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hp]
  unfold freshTail
  rw [hJ, hS, hl]
  refine hopKeys_congr_pub nike kdfS c' _ _ _ fun i hi => ?_
  have hH : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) = (RSOR.path nike D.c.req.back []).modify k fun h =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) } := by
    unfold drawHops
    beta_reduce
    rw [backPlace_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W names (⟨D.keys, D.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
      .relay names D.k.1) k hp]
  have hi' : k + 1 + i < D.c.req.back.hops.length := Nat.add_lt_of_lt_sub' hi
  rw [hH, hp]
  have hx := path_modify_extract nike geom D.c.req.back [] k i (fun h =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) }) hi'
  exact (congrArg (·.publicKey) hx).trans
    ((congrArg (·.publicKey) (RSOR.path_getElem! nike D.c.req.back [] (k + 1 + i) hi')).trans
      ((congrArg (·.publicKey)
          (RSOR.path_getElem! nike D.c.req.back last (k + 1 + i) hi')).symm.trans
        (congrArg (·.publicKey)
          (path_drop_getElem! nike geom D.c.req.back last (k + 1) i hi')).symm))

omit cipher hvalid hmactag h16 in
/-- The header of layer `i` of a sender's packet over a route, from the sender's secret and a
filler. -/
def shortHdr (c' : nike.PrivateKey) (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike))
    (last : List RoutingCommand) (fil : ByteArray) (i : ℕ) : ByteArray :=
  layerHdr geom
    (keysKs geom streamS (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray)
    (keysTag macS (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray)
    (groupElem nike c' (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray) fil (RSOR.path nike R last) i

omit cipher h16 in
include hvalid hmactag in
/-- **The first layer's header of a sender's packet has a header's length**, when the path's
header builds. -/
theorem shortHdr_zero_size (c' : nike.PrivateKey)
    (R : Protocols.RSOR.Route geom.nrHops Name (RSOR.Key nike)) (last : List RoutingCommand)
    (fil : ByteArray) (hpos : 0 < R.hops.length)
    (hfill : fil.size = (geom.nrHops - R.hops.length) * geom.perHopRoutingInfoLength)
    (hT : pathBuilds geom (RSOR.path nike R last) 1) :
    (shortHdr nike macS kdfS streamS geom c' R last fil 0).size = geom.headerLength := by
  obtain ⟨hnnh, hper, hrouting, hhdr, -⟩ := id hvalid
  have hsz := RSOR.path_size nike R last
  unfold shortHdr
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((nikeHdrTrace_isSome geom
    (keysKs geom streamS (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray) _
    (keysTag macS (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray) _
    (groupElem nike c' (RSOR.hopKeys nike kdfS c' (RSOR.path nike R last)
      (RSOR.path nike R last).size).toArray) _ fil _ (RSOR.path nike R last)
    (RSOR.path nike R last).size).trans (pathBuilds_route nike geom R last hT _))
  rw [← layerHdr_zero geom _ _ _ _ _ s (by rw [hsz]; exact hpos) hs]
  exact (hdr_size geom nike.publicKeySize _ _ _ _ _ hnnh (by omega) hrouting
    (by rw [hsz]; exact R.length_le) (by rw [hsz]; exact hpos) (by rw [hsz]; exact hfill)
    (fun m y => (Util.Bytes.size_ofVector _).trans hmactag) (Util.Bytes.size_ofVector _) s
    hs).trans hhdr.symm

include hvalid hmactag in
/-- **World 0's layers after the relay, with a fresh start there**, are the layers of a
sender's packet over the route from the challenge position on, from the fresh secret, with the
long filler followed by the front of the padding as its filler. -/
theorem backFresh_layerHdr {names : Role → Name} {Oth : Type}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names Oth A) (k : ℕ) (hp : D.c.pos.val = k + 1)
    (c' : nike.PrivateKey) (last : List RoutingCommand) (kf : ℕ → ByteArray)
    (tf : ℕ → ByteArray → ByteArray) (gf : ℕ → ByteArray) (fil : ByteArray)
    (hfill : fil.size = (geom.nrHops - D.c.req.back.hops.length) * geom.perHopRoutingInfoLength)
    (hkf : ∀ m, (kf m).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (htf : ∀ i m, (tf i m).size = macLength) (r : ℕ)
    (hr : k + 1 + r < D.c.req.back.hops.length) :
    layerHdr geom (spliceAt k kf (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        D)).2.toArray))
        (spliceAt k tf (keysTag macS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            D)).2.toArray))
        (spliceAt k gf (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).1
            (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) fil
        (RSOR.path nike D.c.req.back last) (k + r + 1)
      = shortHdr nike macS kdfS streamS geom c' (D.c.req.back.drop D.c.pos) last
        (fil ++ frontPad geom (spliceAt k kf (keysKs geom streamS (freshTail nike kdfS c' (drawHops
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D)).2.toArray)) k
          (D.c.req.back.hops.length - 1)) r := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hK := backTail_keys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp c' last
  have h1 : (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D)).1 = groupElem nike c' (freshTail nike kdfS c' (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray 0 :=
      rfl
  have hg : ∀ K : Array HopKeys, blindElem nike (groupElem nike c' K 0) K = groupElem nike c' K :=
    fun K => funext fun i => (groupElem_eq_blindElem nike c' K i).symm
  have h := layerHdr_spliceAt_route nike geom D.c.req.back last kf
    (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray) tf (keysTag macS
        (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D)).2.toArray) gf
    (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        D)).2.toArray) fil k (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ r) hr)) hnnh (by
            omega) hrouting hfill hkf
    (fun m => streamS.keystream_size _ _ _) htf
    (fun m y => (Util.Bytes.size_ofVector _).trans hmactag) r hr
  rw [← h, h1, hg, hK]
  unfold shortHdr
  rw [hp]
  rfl

/-- **World 1 on the backward path, from the hops' functions.** The adversary's onion carries
the header of the reply's first layer; under the header of the layer at the honest relay the
relay forwards the onion sent on; and the sender refuses the header that goes with it. -/
def backFnRun1 {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} (x : PropStrX
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
    names (RSOR.Randomness nike geom × W.X) A)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) :
    ProbComp Bool :=
  (simulateQ (fwdRelay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (fun (h : Role) (o : Onion geom) =>
        if h = Role.sender ∧ o.1 = backRefuse nike cipher macS kdfS streamS geom hvalid hmactag h16
            W x then none
        else (fun h o => if h = Role.relay then
          stepOf geom (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2
            (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) x.2.2) (join o))
        else RSOR.proc nike cipher macS kdfS streamS geom (x.2.2.keys h).2 o) h o)
      (fun h msg o => if h = Role.relay then
          replyOf cipher geom msg (noneAns nike cipher macS kdfS streamS geom x.2.2.k.2
            (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) x.2.2) (join o))
        else RSOR.reply nike cipher macS kdfS streamS geom (x.2.2.keys h).2 msg o)
      (Util.Bytes.toVecN geom.headerLength (layerHdr geom ks tag ge (RSOR.filler nike geom
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path
          nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2)))
      (x.2.2.c.req.back.hops[x.2.2.c.pos].name)
      (Util.Bytes.ofVector (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W
          x).1) (fun _ => (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W x).2))
    (A.guess x.2.2.st (backOnionOfHdr nike cipher macS kdfS streamS geom x.2.2.c.req x.2.2.o.1
      (Nat.zero_lt_of_lt x.2.2.c.pos.isLt)
      (backHdrBytes nike geom x.2.2.c.req x.2.2.o.1 ks tag ge)))).run' x.2.2.log

/-- **World 1 before the end of the backward path is that game** on the hops' keystreams, the
honest relay's replaced by the uniform one; their tags, the relay's its MAC; and their
elements. This holds when the reply's header builds. -/
theorem backRun1_fnMac {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
    .relay names (RSOR.Randomness nike geom × W.X) A)
    (U : KEMSphinx.Keystream geom) (u v : Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) (k : ℕ) (hk : x.2.2.c.pos.val = k + 1)
    (hT : pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) (RSOR.path
        nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]).size) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) x U u v
      = backFnRun1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x (Function.update
          (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U)) (Function.update
          (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) (fun m => Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector x.1) m))) (blindElem nike (groupElem nike (drawKey nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2)
          (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
          default) default).toArray) := by
  have hlt : x.2.2.c.pos.val < x.2.2.c.req.back.hops.length := x.2.2.c.pos.isLt
  have hn : k + 1 < x.2.2.c.req.back.hops.length := by omega
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) = k := backPos_back nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W x.2.2 k hk
  have hsz := RSOR.path_size nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]
  have hJs : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) < (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.1.2.2.2]).size := by
    rw [hsz, hJ]
    exact lt_trans (Nat.lt_succ_self k) hn
  have hMS : (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U) = hdrMsg geom
      (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U)) (keysTag macS (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray) (blindElem nike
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
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) :=
    backMS1_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U k hk
  have hL : layerHdr geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      x) default) default).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2) (Util.Bytes.ofVector U)) (Function.update (keysTag macS
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2) fun _ => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS1 nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W x U))) (blindElem nike (groupElem nike (drawKey
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
      names x.2.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) x.2.2)
      = (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U) ++
          Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (backMS1 nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W x U)) := by
    unfold layerHdr
    rw [hdrMsg_update_tag geom _ _ _ _ _ (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) x.2.2) hJs, Function.update_self, ← hMS]
  rw [backRun1_fwd nike cipher macS kdfS streamS geom hvalid hmactag h16 W x U u v k hk hn hT]
  unfold backFnRun1
  rw [backHdrBytes_tagAt nike geom x.2.2.c.req x.2.2.o.1 (Function.update (keysKs geom streamS
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      x.2.2) (Util.Bytes.ofVector U)) (keysTag macS (drawKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
      default).toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2) (drawKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray 0) (drawKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) hJs (fun m
      => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) m)),
    layerHdr_tagAt geom (Function.update (keysKs geom streamS (drawKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names x) default) default).toArray) (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2)
        (Util.Bytes.ofVector U)) (keysTag macS (drawKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x)
        default) default).toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x.2.2)
        (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (propStrPay nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names x) default)
        default).toArray) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) x.2.2) hJs (fun m => Util.Bytes.ofVector (macS.mac
        (Util.Bytes.ofVector x.1) m)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) x.2.2), ← hMS, hL]

/-- **The game the two worlds share on the backward path**, from what they differ in: the
header `H0` of the reply's first layer, which the adversary's onion carries; the header `Hv`
the honest relay answers, by forwarding to `name` the header `Lh` with the block `g`; and the
header the sender refuses. -/
def backJoinRun {Oth : Type} {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names Oth A) (r : RSOR.Randomness nike geom)
    (H0 : ByteArray) (Hv refuse : Vector UInt8 geom.headerLength) (name : Name) (Lh : ByteArray)
    (dec : Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength) →
      Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) : ProbComp Bool :=
  (simulateQ (fwdRelay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (fun (h : Role) (o : Onion geom) =>
        if h = Role.sender ∧ o.1 = refuse then none
        else (fun h o => if h = Role.relay then
          stepOf geom (noneAns nike cipher macS kdfS streamS geom D.k.2
            (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) D) (join o))
        else RSOR.proc nike cipher macS kdfS streamS geom (D.keys h).2 o) h o)
      (fun h msg o => if h = Role.relay then
          replyOf cipher geom msg (noneAns nike cipher macS kdfS streamS geom D.k.2
            (drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
                (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W names) D) (join o))
        else RSOR.reply nike cipher macS kdfS streamS geom (D.keys h).2 msg o)
      Hv name Lh dec)
    (A.guess D.st (backOnionOfHdr nike cipher macS kdfS streamS geom D.c.req r
      (Nat.zero_lt_of_lt D.c.pos.isLt) H0))).run' D.log

/-- World 0 with one block handed on is that game: the relay forwards the header of the
reply's next layer, and the sender refuses the header of its last. -/
theorem backFnRun0_join {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
    .relay names (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
    geom.forwardPayloadLength))) A)
    (dec : Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength) →
      Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) :
    backFnRun0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x dec ks tag ge
      = backJoinRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 x.2.2.o.1
        (backHdrBytes nike geom x.2.2.c.req x.2.2.o.1 ks tag ge)
        (Util.Bytes.toVecN geom.headerLength (layerHdr geom ks tag ge (RSOR.filler nike geom
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path
          nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2)))
        (backHdrFn nike geom x.2.2.c.req x.2.2.o.1 ks tag ge (x.2.2.c.req.back.hops.length - 1))
        (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2])[(drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2) + 1]!.id
        (layerHdr geom ks tag ge (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back
          [.surbReply x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path nike x.2.2.c.req.back
          [.surbReply x.2.2.o.1.2.2.2]) ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) x.2.2) + 1)) dec :=
  rfl

/-- World 1 is that game: the relay forwards the onion sent on, and the sender refuses the
header that goes with it. -/
theorem backFnRun1_join {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
    .relay names (RSOR.Randomness nike geom × W.X) A)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) :
    backFnRun1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W x ks tag ge
      = backJoinRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W x.2.2 x.2.2.o.1
        (backHdrBytes nike geom x.2.2.c.req x.2.2.o.1 ks tag ge)
        (Util.Bytes.toVecN geom.headerLength (layerHdr geom ks tag ge (RSOR.filler nike geom
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) x.2.2.o.1.2.1) (RSOR.path
          nike x.2.2.c.req.back [.surbReply x.2.2.o.1.2.2.2]) (drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) x.2.2)))
        (backRefuse nike cipher macS kdfS streamS geom hvalid hmactag h16 W x)
        (x.2.2.c.req.back.hops[x.2.2.c.pos].name)
        (Util.Bytes.ofVector (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W
          x).1)
        (fun _ => (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W x).2) :=
  rfl

/-- **The game the two worlds share on the backward path, on the reference header.** The
adversary's onion carries the first layer's header of the reference header, whose keystream at
the honest relay is `X` with a zero tail; the relay answers the header of its layer there, by
forwarding to the next hop the header `Lh` with the block `g`; the sender refuses `refuse`. -/
def backRefRun {Oth : Type} {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth A) (r : RSOR.Randomness nike geom)
    (km : Vector UInt8 32) (X : ByteArray) (refuse : Vector UInt8 geom.headerLength)
    (Lh : ByteArray) (dec : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) →
      (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
        ProbComp Bool :=
  backJoinRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D r
    (backHdrBytes nike geom D.c.req default
      (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D)
        (X ++ KEMSphinx.zeroBytes (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) + 1) * geom.perHopRoutingInfoLength)))
      (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W D)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D)
        (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m)))
      (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D)))
    (Util.Bytes.toVecN geom.headerLength (layerHdr geom
      (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D)
        (X ++ KEMSphinx.zeroBytes (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) + 1) * geom.perHopRoutingInfoLength)))
      (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W D)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D)
        (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m)))
      (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D))
      (RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply default]) default)
      (RSOR.path nike D.c.req.back [.surbReply default]) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
          cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)))
    refuse (D.c.req.back.hops[D.c.pos].name) Lh dec

set_option maxHeartbeats 1000000 in
/-- **World 0 with a fresh start after the relay, on a draw, is that game**: its keystream at
the relay shifted, and what the relay forwards and the sender refuses the first and the last
layer's header of a sender's packet over the route from the challenge position on, from the
fresh secret. This holds when the reply's header builds. -/
theorem back0F_refRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (U : KEMSphinx.Keystream geom)
    (km : Vector UInt8 32) (dec : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) →
      (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))
        (c' : nike.PrivateKey) :
    backFnRun0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, default, D) : PropStrX
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength))) A) dec (spliceAt k (Function.update (keysKs geom
            streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k
            (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
            names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (Function.update (keysTag
            macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun
            m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS
            (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (blindElem
            nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W D)) (blindElem nike (freshTail nike kdfS c' (drawHops nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
            names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            D)).2.toArray))
      = backRefRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D))
          (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
              D)).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac
              (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike kdfS c' (drawHops nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D)).2.toArray) (blindElem nike (groupElem nike
              (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W D))
          (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).1
              (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)
              ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        (Util.Bytes.toVecN geom.headerLength (shortHdr nike macS kdfS streamS geom c'
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.1.2.2.2] ((RSOR.filler nike geom (RSOR.path
              nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1) ++ frontPad geom (spliceAt k
              (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U)) (keysKs geom streamS
              (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k
              (D.c.req.back.hops.length - 1))
          (D.c.req.back.hops.length - 1 - (k + 1))))
        (shortHdr nike macS kdfS streamS geom c' (D.c.req.back.drop D.c.pos)
          [.surbReply D.o.1.2.2.2] ((RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply
              D.o.1.2.2.2]) D.o.1.2.1) ++ frontPad geom (spliceAt k (Function.update (keysKs geom
              streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k
              (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D)).2.toArray)) k (D.c.req.back.hops.length - 1)) 0)
              dec := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hJ := backPos_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hlt : k + 1 < D.c.req.back.hops.length := hp ▸ D.c.pos.isLt
  have hjp : (k + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    have h1 : (k + 1) * geom.perHopRoutingInfoLength
        ≤ geom.nrHops * geom.perHopRoutingInfoLength :=
      Nat.mul_le_mul_right _ (le_trans (le_of_lt hlt) D.c.req.back.length_le)
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    omega
  have hUh : ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)).size =
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
      geom.perHopRoutingInfoLength) := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hUt : ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size = (k + 1) *
      geom.perHopRoutingInfoLength := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hU : ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) ++
      ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
      (k + 1) * geom.perHopRoutingInfoLength) (geom.routingInfoLength +
      geom.perHopRoutingInfoLength)) = Util.Bytes.ofVector U := by
    have := Util.Bytes.append_extract (Util.Bytes.ofVector U) ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (by rw [Util.Bytes.size_ofVector]; omega)
    rw [Util.Bytes.size_ofVector] at this
    exact this
  have hkf : ∀ m, (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 W D) m).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun m
      => streamS.keystream_size _ _ _
  have hkU : ∀ m, (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U) m).size
      = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun m => by
    by_cases hm : m = k
    · rw [hm, Function.update_self]
      exact Util.Bytes.size_ofVector _
    · rw [Function.update_of_ne hm]
      exact hkf m
  have htf : ∀ i m, ((Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
      km) m))) i m).size = macLength := fun i m => by
    by_cases hi : i = k
    · rw [hi, Function.update_self]
      exact (Util.Bytes.size_ofVector _).trans hmactag
    · rw [Function.update_of_ne hi]
      exact (Util.Bytes.size_ofVector _).trans hmactag
  have hgf : ∀ i, ((blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W D)) i).size = nike.publicKeySize := fun i =>
    (blindElem_size nike _ _ i).trans (Util.Bytes.size_ofVector _)
  have hgg : (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray
      0).size = nike.publicKeySize :=
    Util.Bytes.size_ofVector _
  obtain ⟨h1, h2⟩ := backHdr_shift nike geom hvalid D.c.req D.o.1 k hlt
    (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
        (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray) (Function.update (keysTag
        macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m =>
        Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike
        kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D)).2.toArray) (blindElem nike (groupElem nike (drawKey
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names D) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)
        0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
    (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        D)).2.toArray) ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))
        ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
        (k + 1) * geom.perHopRoutingInfoLength) (geom.routingInfoLength +
        geom.perHopRoutingInfoLength)) hUh hUt hkf
    (fun m => streamS.keystream_size _ _ _) htf
    (fun m y => (Util.Bytes.size_ofVector _).trans hmactag) hgf hgg hT
  rw [hU] at h1 h2
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((nikeHdrTrace_isSome geom (spliceAt k
      (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
      c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D)).2.toArray)) _ (spliceAt k (Function.update (keysTag macS
      (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m =>
      Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike
      kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D)).2.toArray)) _ (spliceAt k (blindElem nike (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names D) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)
      0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) (blindElem nike
      (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) _
    (RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1) _
        (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) (RSOR.path nike D.c.req.back
        [.surbReply D.o.1.2.2.2]).size).trans (pathBuilds_route nike geom D.c.req.back _ hT _))
  have hF := fun r hr => backFresh_layerHdr nike cipher macS kdfS streamS geom hvalid hmactag h16 W
      D k hp c' [.surbReply D.o.1.2.2.2]
    (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid
        hmactag h16 W D)) k (Util.Bytes.ofVector U)) (Function.update (keysTag macS (backFrontKeys
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector
        (macS.mac (Util.Bytes.ofVector km) m))) (blindElem nike (groupElem nike (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names D) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D) 0)
        (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) (RSOR.filler
        nike geom (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1)
    ((filler_size nike geom hrouting _ _).trans (congrArg (fun n => (geom.nrHops - n) *
        geom.perHopRoutingInfoLength) (RSOR.path_size nike D.c.req.back _))) hkU htf r hr
  have h3 : backHdrFn nike geom D.c.req D.o.1 (spliceAt k (Function.update (keysKs geom streamS
      (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k
      (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
      (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray))
      (spliceAt k (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km)
      m))) (keysTag macS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (blindElem nike
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid
      hmactag h16 W D)) (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c'
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
      D)).2.toArray)) (D.c.req.back.hops.length - 1)
      = Util.Bytes.toVecN geom.headerLength (shortHdr nike macS kdfS streamS geom c'
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.1.2.2.2] ((RSOR.filler nike geom (RSOR.path
              nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1) ++ frontPad geom (spliceAt k
              (Function.update (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U)) (keysKs geom streamS
              (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k
              (D.c.req.back.hops.length - 1))
          (D.c.req.back.hops.length - 1 - (k + 1))) := by
    unfold backHdrFn
    rw [hs]
    exact congrArg (Util.Bytes.toVecN _)
      ((congrArg (layerHdr geom (spliceAt k (Function.update (keysKs geom streamS (backFrontKeys
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U))
          (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
          macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt
          k (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m)))
          (keysTag macS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
          macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (blindElem
          nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 W D)) (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
          .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          D)).1 (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (RSOR.filler nike geom
          (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1) (RSOR.path nike
          D.c.req.back [.surbReply D.o.1.2.2.2]))
        (show D.c.req.back.hops.length - 1
          = k + (D.c.req.back.hops.length - 1 - (k + 1)) + 1 by omega)).trans
        (hF _ (by omega)))
  have h4 : (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2])[k + 1]!.id =
      D.c.req.back.hops[D.c.pos].name := by
    have e : ∀ (i : ℕ) (hi : i < D.c.req.back.hops.length), i = k + 1 →
        D.c.req.back.hops[k + 1].name = D.c.req.back.hops[i].name := fun i hi h => by
      subst h
      rfl
    rw [RSOR.path_getElem! nike D.c.req.back _ (k + 1) hlt]
    exact e D.c.pos.val D.c.pos.isLt hp
  have hF0 := hF 0 (by omega)
  rw [backFnRun0_join]
  unfold backRefRun
  dsimp only
  rw [hJ] at h1 h2 h3 hF0 ⊢
  rw [h1, h2, h3, h4, hF0]

set_option maxHeartbeats 1000000 in
/-- **World 1, on a draw, is that game too**: its keystream at the relay shifted; the relay
forwards the onion sent on and the sender refuses the header that goes with it. The hops after
the relay are the path's own (`tailOf`). This holds when the reply's header builds. -/
theorem back1_refRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (U : KEMSphinx.Keystream geom)
    (km seed : Vector UInt8 32) :
    backFnRun1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D) : PropStrX
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (RSOR.Randomness nike geom × W.X) A) (spliceAt k (Function.update (keysKs geom
        streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k
        (Util.Bytes.ofVector U)) (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
        (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) seed).2.toArray)) (spliceAt k (Function.update (keysTag
        macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m =>
        Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf nike kdfS
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) seed).2.toArray)) (spliceAt k (blindElem nike
        (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W D)) (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
        D) seed).1 (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed).2.toArray))
      = backRefRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D))
          (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
              (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) seed).2.toArray) (Function.update (keysTag macS
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m
              => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf
              nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
              (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D) 0)
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
          (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
              (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) seed).1 (tailOf nike kdfS (drawKey nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed).2.toArray)
              ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        (backRefuse nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D) :
            PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A))
            (Util.Bytes.ofVector (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16
            W ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)).1)
        (fun _ => (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed,
            D) :
            PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)).2) :=
            by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hJ := backPos_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hlt : k + 1 < D.c.req.back.hops.length := hp ▸ D.c.pos.isLt
  have hjp : (k + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    have h1 : (k + 1) * geom.perHopRoutingInfoLength
        ≤ geom.nrHops * geom.perHopRoutingInfoLength :=
      Nat.mul_le_mul_right _ (le_trans (le_of_lt hlt) D.c.req.back.length_le)
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    omega
  have hUh : ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)).size =
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
      geom.perHopRoutingInfoLength) := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hUt : ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size = (k + 1) *
      geom.perHopRoutingInfoLength := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hU : ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) ++
      ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
      (k + 1) * geom.perHopRoutingInfoLength) (geom.routingInfoLength +
      geom.perHopRoutingInfoLength)) = Util.Bytes.ofVector U := by
    have := Util.Bytes.append_extract (Util.Bytes.ofVector U) ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (by rw [Util.Bytes.size_ofVector]; omega)
    rw [Util.Bytes.size_ofVector] at this
    exact this
  have htf : ∀ i m, ((Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
      km) m))) i m).size = macLength := fun i m => by
    by_cases hi : i = k
    · rw [hi, Function.update_self]
      exact (Util.Bytes.size_ofVector _).trans hmactag
    · rw [Function.update_of_ne hi]
      exact (Util.Bytes.size_ofVector _).trans hmactag
  have hgf : ∀ i, ((blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W D)) i).size = nike.publicKeySize := fun i =>
    (blindElem_size nike _ _ i).trans (Util.Bytes.size_ofVector _)
  have hgg : (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed).1 (tailOf nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W names) D) seed).2.toArray 0).size = nike.publicKeySize :=
    (congrArg ByteArray.size (groupElem_eq_blindElem nike (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) _ ((drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
        names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) +
        1))).trans
      ((blindElem_size nike _ _ _).trans (Util.Bytes.size_ofVector _))
  obtain ⟨h1, h2⟩ := backHdr_shift nike geom hvalid D.c.req D.o.1 k hlt
    (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
        (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
        (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
        seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac
        (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf nike kdfS (drawKey nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
        (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) seed).2.toArray) (blindElem nike (groupElem nike
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names D) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W
        D) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
    (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
        nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed).1 (tailOf nike kdfS
        (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) seed).2.toArray) ((Util.Bytes.ofVector U).extract 0
        ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
        geom.perHopRoutingInfoLength)) ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
        (geom.routingInfoLength + geom.perHopRoutingInfoLength)) hUh hUt (fun m =>
        streamS.keystream_size _ _ _)
    (fun m => streamS.keystream_size _ _ _) htf
    (fun m y => (Util.Bytes.size_ofVector _).trans hmactag) hgf hgg hT
  rw [hU] at h1 h2
  rw [backFnRun1_join]
  unfold backRefRun
  dsimp only
  rw [hJ] at h1 h2 ⊢
  rw [h1, h2]

/-- A draw with the challenger's own draws replaced. -/
def backSet {names : Role → Name} {Oth Oth' : Type}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth A) (o : Oth') : PropDraw nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names Oth' A :=
  ⟨D.k, D.keys, D.c, D.st, D.log, o, D.d⟩

/-- **The draws of a world are the shared draws and then the challenger's own**: the shared
ones are the honest relays' keys, the adversary's first phase and the secret of the path. -/
theorem propDrawOf_set (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary)
    {Oth β : Type} (draw : ProbComp Oth)
    (K : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Oth A → ProbComp β) :
    (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names Oth draw A >>= K)
      =ᵈ (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names Unit (pure ()) A >>= fun D0 =>
        draw >>= fun o => K (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 o))
            := by
  unfold propDrawOf
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- World 1 played from a uniform keystream, after the shared draws. -/
def back1Inner {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) : ProbComp Bool := do
  let o ← swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 W
  let km ← $ᵗ (Vector UInt8 32)
  let seed ← $ᵗ (Vector UInt8 32)
  let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
      .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
      (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
      hvalid hmactag h16 W) (km, seed, backSet nike cipher macS kdfS streamS geom hvalid hmactag
      h16 W D0 o) U u v

/-- **World 1 played from a uniform keystream is the shared draws and then `back1Inner`.** -/
theorem back1_pre (names : Role → Name) (A : (Protocols.RSOR.backwardWith W).Adversary) :
    PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names _ (swapDraw nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) A (backMS1 nike cipher macS kdfS streamS geom hvalid
            hmactag h16 W) (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W)
            (backViewS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W)))
      =ᵈ (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names Unit (pure ()) A >>= back1Inner nike cipher
          macS kdfS streamS geom hvalid hmactag h16 W) := by
  unfold PRGScheme.prgIdealExperiment propStreamAdv back1Inner
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
    EvalDistEq.bind_right _ fun seed => propDrawOf_set nike cipher macS kdfS streamS geom hvalid
        hmactag h16 W names A _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun D0 => ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
    EvalDistEq.bind_right _ fun o => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun seed =>
    EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun u =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

set_option maxHeartbeats 4000000 in
/-- **World 1 played from a uniform keystream, on a draw on the backward path, is the shared
game on the reference header**, when the reply's header builds. -/
theorem back1_run_refRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (U : KEMSphinx.Keystream geom)
    (km seed : Vector UInt8 32) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) A
        (backMS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (backPlainS1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W) ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X)
        A) U
        u v
      = backRefRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D))
          (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
              (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) seed).2.toArray) (Function.update (keysTag macS
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun m
              => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf
              nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
              (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D) 0)
              (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
          (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
              (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) seed).1 (tailOf nike kdfS (drawKey nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed).2.toArray)
              ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        (backRefuse nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D) :
            PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A))
            (Util.Bytes.ofVector (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16
            W ((km, seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)).1)
        (fun _ => (backSentOn nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed,
            D) :
            PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × W.X) A)).2) :=
            by
  have hpos := backPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 W D
  have hJ := backPos_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hsp := tail_splice nike macS kdfS streamS geom (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) seed
    (restKeys ((default, default, default), seed) default)
    (restKeys ((default, default, default), default) default) rfl hpos (Util.Bytes.ofVector U)
    (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))
    (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names D) (hopKeysWith nike kdfS (drawKey nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
        (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) (restKeys ((default, default, default), default)
        default) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D).size).toArray 0) (groupElem_zero nike _ _ _)
  have hA : groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names D) (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
      (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
      (restKeys ((default, default, default), seed) default) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
          nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D).size).toArray 0
      = groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names D) (hopKeysWith nike kdfS (drawKey nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W names) D) (restKeys ((default, default, default),
          default) default) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D).size).toArray 0 := groupElem_zero nike _ _ _
  rw [backRun1_fnMac nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, seed, D) :
      PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      W) .relay names (RSOR.Randomness nike geom × W.X) A) U u v k hp (pathBuilds_route nike geom
      D.c.req.back _ hT _)]
  unfold drawKeys propPayRest propStrPay
  dsimp only
  rw [hA, ← hsp.1, ← hsp.2.1, ← hsp.2.2]
  refine Eq.trans ?_ (back1_refRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
      hT U km seed)
  unfold backFrontKeys
  rw [hJ]

/-- **The shared game with a sender's packet after the relay**: the relay forwards the first
layer's header of a sender's packet over the route from the challenge position on, from the
secret `c'`, the reply ID `sid` and the filler `fil`; the sender refuses its last layer's. -/
def backTailRun {Oth : Type} {names : Role → Name}
    {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith W) .relay names Oth A) (r : RSOR.Randomness nike geom)
    (km : Vector UInt8 32) (X : ByteArray) (c' : nike.PrivateKey) (sid : Vector UInt8 16)
    (fil : ByteArray) (dec : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) →
      (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) :
        ProbComp Bool :=
  backRefRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D r km X
    (Util.Bytes.toVecN geom.headerLength (shortHdr nike macS kdfS streamS geom c'
      (D.c.req.back.drop D.c.pos) [.surbReply sid] fil
      ((D.c.req.back.drop D.c.pos).hops.length - 1)))
    (Util.Bytes.ofVector (Util.Bytes.toVecN geom.headerLength (shortHdr nike macS kdfS streamS
      geom c' (D.c.req.back.drop D.c.pos) [.surbReply sid] fil 0))) dec

set_option maxHeartbeats 1000000 in
/-- **World 1 with the onion built like a reply layer, on a draw on the backward path, is that
game** from what it draws for the onion, when the reply's header and the onion build. -/
theorem back1_tailRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike
    cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16).X) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]) D.o.2.1.1
        (⟨Array.replicate geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0)
    (U : KEMSphinx.Keystream geom) (km seed : Vector UInt8 32) (u v : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) ((km,
        seed, D) : PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16).X) A)
        U u v
      = backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) D))
          (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
              geom hvalid hmactag h16)) .relay names D) (drawHops nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
              D) seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) D)) k (fun m => Util.Bytes.ofVector (macS.mac
              (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf nike kdfS (drawKey nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap
              nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names D) (drawHops
              nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
              (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
              (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16) names) D) (drawPos nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16) names) D) seed).2.toArray) (blindElem nike
              (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names D) (backFrontKeys nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)
              D) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap
              nike cipher macS kdfS streamS geom hvalid hmactag h16) D))
          (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
              geom hvalid hmactag h16)) .relay names D) (drawHops nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
              D) seed).1 (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
              geom hvalid hmactag h16)) .relay names D) (drawHops nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
              D) seed).2.toArray) ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        (RSOR.clientKey nike geom D.o.2.1.1) D.o.2.1.2.2.2
        (RSOR.filler nike geom (RSOR.path nike (D.c.req.back.drop D.c.pos)
          [.surbReply D.o.2.1.2.2.2]) D.o.2.1.1) (fun _ => D.o.2.2) := by
  rw [back1_run_refRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) D k hp hT U km seed u v]
  unfold backTailRun backRefuse backSentOn
  dsimp only
  rw [replySwap_snd nike cipher macS kdfS streamS geom hvalid hmactag h16 D.c D.o.2 x0 hx0,
      replySwap_fst nike cipher macS kdfS streamS geom hvalid hmactag h16 D.c D.o.2 x0 hx0]
  rfl

set_option maxHeartbeats 1000000 in
/-- **World 0 with a fresh start after the relay, on a draw on the backward path, is that game
too** from the fresh secret, the reply's ID, and the long filler followed by the tail of the
relay's keystream under a mask. This holds when the reply's header builds. -/
theorem back0F_tailRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (U : KEMSphinx.Keystream geom)
    (km : Vector UInt8 32) (dec : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) →
      (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))
        (c' : nike.PrivateKey) :
    backFnRun0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W ((km, default, D) : PropStrX
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
        .relay names
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength))) A) dec (spliceAt k (Function.update (keysKs geom
            streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k
            (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
            names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (Function.update (keysTag
            macS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (fun
            m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS
            (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) (spliceAt k (blindElem
            nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W D)) (blindElem nike (freshTail nike kdfS c' (drawHops nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
            names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D)).1 (freshTail nike kdfS c' (drawHops nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
            (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
            .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
            D)).2.toArray))
      = backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D))
          (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
              D)).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac
              (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike kdfS c' (drawHops nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D)).2.toArray) (blindElem nike (groupElem nike
              (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W D))
          (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).1
              (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)
              ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        c' D.o.1.2.2.2 ((RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply
            D.o.1.2.2.2]) D.o.1.2.1) ++ xorBytes ((Util.Bytes.ofVector U).extract
            ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
            geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
            (frontMask geom (spliceAt k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D)) (keysKs geom streamS (freshTail nike kdfS c'
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k
            (D.c.req.back.hops.length - 1 - k))) dec := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hlt : k + 1 < D.c.req.back.hops.length := hp ▸ D.c.pos.isLt
  have hlen : D.c.req.back.hops.length * geom.perHopRoutingInfoLength
      ≤ geom.routingInfoLength := by
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    exact Nat.mul_le_mul_right _ D.c.req.back.length_le
  have hjp : (k + 1) * geom.perHopRoutingInfoLength
      ≤ D.c.req.back.hops.length * geom.perHopRoutingInfoLength :=
    Nat.mul_le_mul_right _ (le_of_lt hlt)
  have hUt : ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)).size = (k + 1) *
      geom.perHopRoutingInfoLength := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have hfp : frontPad geom (spliceAt k (Function.update (keysKs geom streamS (backFrontKeys nike
      cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U)) (keysKs
      geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k (D.c.req.back.hops.length -
      1) = xorBytes ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (frontMask geom (spliceAt k (keysKs
      geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
      (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k (D.c.req.back.hops.length - 1
      - k)) :=
    (congrArg (frontPad geom (spliceAt k (Function.update (keysKs geom streamS (backFrontKeys nike
        cipher macS kdfS streamS geom hvalid hmactag h16 W D)) k (Util.Bytes.ofVector U)) (keysKs
        geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
        kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k)
      (show D.c.req.back.hops.length - 1 = k + (D.c.req.back.hops.length - 1 - k) by omega)).trans
      (frontPad_spliceAt geom (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W D)) (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D)).2.toArray) k
        (D.c.req.back.hops.length - 1 - k) (Util.Bytes.ofVector U)
        (fun m => streamS.keystream_size _ _ _) (fun m => streamS.keystream_size _ _ _)
        (Util.Bytes.size_ofVector _) (by
          rw [show k + (D.c.req.back.hops.length - 1 - k) + 1 = D.c.req.back.hops.length by omega]
          omega))
  have hdl : (D.c.req.back.drop D.c.pos).hops.length = D.c.req.back.hops.length - (k + 1) := by
    show (D.c.req.back.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hp]
  have hidx : (D.c.req.back.drop D.c.pos).hops.length - 1
      = D.c.req.back.hops.length - 1 - (k + 1) := by
    rw [hdl]
    omega
  have hfq : ((RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2])
      D.o.1.2.1) ++ xorBytes ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
      (geom.routingInfoLength + geom.perHopRoutingInfoLength)) (frontMask geom (spliceAt k (keysKs
      geom streamS (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D))
      (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k (D.c.req.back.hops.length - 1
      - k))).size = (geom.nrHops - (D.c.req.back.drop D.c.pos).hops.length) *
      geom.perHopRoutingInfoLength := by
    have hle := D.c.req.back.length_le
    have hfs := (filler_size nike geom hrouting (RSOR.path nike D.c.req.back
      [.surbReply D.o.1.2.2.2]) D.o.1.2.1).trans (congrArg
        (fun n => (geom.nrHops - n) * geom.perHopRoutingInfoLength)
        (RSOR.path_size nike D.c.req.back _))
    have e' : ∀ a b c : ℕ, b ≤ a → c < b → a - b + c = a - (b - c) := fun a b c h1 h2 => by
      omega
    have e := e' geom.nrHops D.c.req.back.hops.length (k + 1) hle hlt
    rw [ByteArray.size_append, Cryptlib.Protocols.Sphinx.Common.size_xorBytes, hUt, hfs,
      ← Nat.add_mul]
    exact (congrArg (· * geom.perHopRoutingInfoLength) e).trans (congrArg
      (fun n => (geom.nrHops - n) * geom.perHopRoutingInfoLength) hdl.symm)
  have hLh := Util.Bytes.ofVector_toVecN _ (shortHdr_zero_size nike macS kdfS streamS geom hvalid
    hmactag c' (D.c.req.back.drop D.c.pos) [.surbReply D.o.1.2.2.2] ((RSOR.filler nike geom
        (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) D.o.1.2.1) ++ xorBytes
        ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
        (k + 1) * geom.perHopRoutingInfoLength) (geom.routingInfoLength +
        geom.perHopRoutingInfoLength)) (frontMask geom (spliceAt k (keysKs geom streamS
        (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D)) (keysKs geom
        streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k (D.c.req.back.hops.length - 1 -
        k))) (lt_of_lt_of_eq (Nat.sub_pos_of_lt hlt) hdl.symm) hfq
    (pathBuilds_drop nike geom D.c.req.back _ D.c.pos D.c.pos.isLt hT))
  rw [back0F_refRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp hT U km dec c']
  unfold backTailRun
  rw [hfp, hidx, hLh]

set_option maxHeartbeats 4000000 in
/-- **What world 0 does with a fresh start after the relay, on a draw on the backward path**
(`backPost0` on `freshTail`), is the shared game with a sender's packet after the relay, when
the reply's header builds. -/
theorem backPost0_tailRun {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (E : (KEMSphinx.Keystream geom × Vector UInt8 32 × PropDraw nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom
        × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) A × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength)) → ProbComp Bool))
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) A) (k : ℕ)
    (hp : D.c.pos.val = k + 1) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        D.o.1.2.2.2]) 1) (U : KEMSphinx.Keystream geom)
    (km : Vector UInt8 32) (u v : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (c' : nike.PrivateKey) :
    backPost0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W E (U, km, D, u, v) (freshTail
        nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
        geom hvalid hmactag h16 W names) D))
      = backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D D.o.1 km
        (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta
            nike geom D.c.req D.o.1 k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D))
          (keysKs geom streamS (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
              D)).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D)) k (fun m => Util.Bytes.ofVector (macS.mac
              (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike kdfS c' (drawHops nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
              .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
              names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W names) D)).2.toArray) (blindElem nike (groupElem nike
              (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.backwardWith W) .relay names D) (backFrontKeys nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W D) 0) (backFrontKeys nike cipher macS kdfS streamS
              geom hvalid hmactag h16 W D))
          (blindElem nike (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher
              macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
              names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).1
              (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
              streamS geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS
              geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
              cipher macS kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)
              ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
        c' D.o.1.2.2.2 ((RSOR.filler nike geom (RSOR.path nike D.c.req.back [.surbReply
            D.o.1.2.2.2]) D.o.1.2.1) ++ xorBytes ((Util.Bytes.ofVector U).extract
            ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
            geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))
            (frontMask geom (spliceAt k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D)) (keysKs geom streamS (freshTail nike kdfS c'
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 W names) D) (drawPos nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
            kdfS streamS geom hvalid hmactag h16 W names) D)).2.toArray)) k
            (D.c.req.back.hops.length - 1 - k))) (fun y => if y = u then D.o.2 else v) := by
  have hJ := backPos_back nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
  have hne : ¬ D.c.pos.val = 0 := fun h => Nat.succ_ne_zero k (hp.symm.trans h)
  have hB : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply D.o.1.2.2.2]) ((RSOR.path nike
      D.c.req.back [.surbReply D.o.1.2.2.2]).size - (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 W names) D)) := pathBuilds_route nike geom D.c.req.back
      _ hT _
  unfold backPost0
  refine (ite_eq_right hne).trans ((ite_eq_left hB).trans ?_)
  refine Eq.trans ?_ (back0F_tailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D k hp
      hT U km (fun y => if y = u then D.o.2 else v) c')
  unfold backFrontKeys
  rw [hJ]

/-- The shared game with a sender's packet after the relay, on the shared draws, from the
draws it reads: the forward path's draw, the reply's payload key, the relay's MAC key, the
head of its keystream, and the secret, reply ID and filler of the packet after the relay. -/
def backH {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) (f : RSOR.Draw nike geom) (sk : Vector
        UInt8 64)
    (km : Vector UInt8 32) (X : ByteArray) (key : Vector UInt8 nike.privateKeySize)
    (sid : Vector UInt8 16) (fil : ByteArray) (dec : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) : ProbComp Bool :=
  backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 (f, default, sk, default)
      km X ((nike.decodePrivateKey key).getD default)
    sid fil dec

set_option maxHeartbeats 4000000 in
/-- **World 0 with a fresh start after the relay, after the shared draws, on the backward
path: its draws are the common form**, when the reply's header builds. -/
theorem back0F_draws {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (E : (KEMSphinx.Keystream geom × Vector UInt8 32 × PropDraw nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom
        × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) A × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength)) → ProbComp Bool)) (D0 : PropDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names Unit A) (k :
        ℕ) (hp : D0.c.pos.val = k + 1)
    (hT : pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply default]) 1) :
    (do
      let o ← backDraw0 nike geom
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      let km ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let d0 ← $ᵗ (Vector UInt8 nike.privateKeySize)
      backPost0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W E (U, km, (backSet nike
          cipher macS kdfS streamS geom hvalid hmactag h16 W D0 o), u, v) (freshTail nike kdfS
        ((nike.decodePrivateKey d0).getD default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 W names) (backSet nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D0 o))
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
            W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
            names) (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 o))))
      =ᵈ drawsCommon (L := ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
          geom.perHopRoutingInfoLength)) (R := geom.routingInfoLength) (fun f sk km X key sid fil g
          =>
        backH nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 f sk km X key sid
            ((Util.Bytes.ofVector fil).extract 0 (((geom.nrHops - D0.c.req.back.hops.length) *
            geom.perHopRoutingInfoLength) + ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))))
          (fun _ => g)) := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hlt : k + 1 < D0.c.req.back.hops.length := hp ▸ D0.c.pos.isLt
  have hle := D0.c.req.back.length_le
  have e2 : ∀ a b c : ℕ, b ≤ a → c < b → a - b + c ≤ a := fun a b c h1 h2 => by omega
  have hab : ((geom.nrHops - D0.c.req.back.hops.length) * geom.perHopRoutingInfoLength) +
      ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) ≤
      geom.routingInfoLength := by
    have h1 : ((geom.nrHops - D0.c.req.back.hops.length) * geom.perHopRoutingInfoLength) + (k + 1)
        * geom.perHopRoutingInfoLength
        ≤ geom.nrHops * geom.perHopRoutingInfoLength := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (e2 _ _ _ hle hlt)
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    omega
  have ha : ∀ (sid : Vector UInt8 16) (d : RSOR.Draw nike geom),
      RSOR.filler nike geom (RSOR.path nike D0.c.req.back [.surbReply sid]) d
        = (Util.Bytes.ofVector d.2).extract 0 ((geom.nrHops - D0.c.req.back.hops.length) *
            geom.perHopRoutingInfoLength) := fun sid d =>
    congrArg (fun m => (Util.Bytes.ofVector d.2).extract 0
      ((geom.nrHops - m) * geom.perHopRoutingInfoLength)) (RSOR.path_size nike D0.c.req.back _)
  unfold backDraw0
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.trans ?_ (evalDistEq_world0 (Bk := Vector UInt8 nike.privateKeySize)
    (Nat.sub_le _ _) hab
    (fun r km d0 t => backDelta nike geom D0.c.req r k (keysKs geom streamS (backFrontKeys nike
        cipher macS kdfS streamS geom hvalid hmactag h16 W D0))
      (keysKs geom streamS (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default) (drawHops
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
          .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D0)).2.toArray) (Function.update (keysTag macS
          (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0)) k (fun m =>
          Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike
          kdfS ((nike.decodePrivateKey d0).getD default) (drawHops nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike
          cipher macS kdfS streamS geom hvalid hmactag h16 W names) D0) (drawPos nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D0)).2.toArray)
          (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names D0) (backFrontKeys nike cipher
          macS kdfS streamS geom hvalid hmactag h16 W D0) 0) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W D0))
      (blindElem nike (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default) (drawHops nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay
          names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D0)).1 (freshTail nike kdfS ((nike.decodePrivateKey
          d0).getD default) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D0) (drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 W names) D0)).2.toArray) t)
    (fun d0 => frontMask geom (spliceAt k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
        streamS geom hvalid hmactag h16 W D0))
      (keysKs geom streamS (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default) (drawHops
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
          .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
          D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W names) D0)).2.toArray)) k (D0.c.req.back.hops.length - 1 - k))
    (backH nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0)
    (fun f sk km X key sid fil => by
      unfold backH backTailRun backRefRun backJoinRun
      exact fwdRelay_fresh nike cipher macS kdfS streamS geom hvalid hmactag h16 _ _ _ _ _ _ _))
  exact EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun w =>
    EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
    EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v =>
    EvalDistEq.bind_right _ fun d0 =>
      Eq.mpr (congrArg (· =ᵈ _) ((backPost0_tailRun nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W E (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 (r,
          w)) k hp
        ((pathBuilds_surbReply nike geom D0.c.req.back default r.2.2.2 1).mp hT) U km u v
        ((nike.decodePrivateKey d0).getD default)).trans
        (congrArg (fun fl => backH nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 r.1
            r.2.2.1 km
          (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))
            (backDelta nike geom D0.c.req r k (keysKs geom streamS (backFrontKeys nike cipher macS
                kdfS streamS geom hvalid hmactag h16 W D0))
              (keysKs geom streamS (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default)
                  (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
                  (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 W names) D0) (drawPos nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
                  (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
                  D0)).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS
                  kdfS streamS geom hvalid hmactag h16 W D0)) k (fun m => Util.Bytes.ofVector
                  (macS.mac (Util.Bytes.ofVector km) m))) (keysTag macS (freshTail nike kdfS
                  ((nike.decodePrivateKey d0).getD default) (drawHops nike cipher macS kdfS streamS
                  geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace
                  nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D0) (drawPos nike
                  cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
                  .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
                  names) D0)).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS
                  kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
                  D0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0) 0)
                  (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0))
              (blindElem nike (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default)
                  (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
                  (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 W names) D0) (drawPos nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
                  (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names) D0)).1
                  (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default) (drawHops nike
                  cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W)
                  .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
                  names) D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
                  (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 W names) D0)).2.toArray) ((Util.Bytes.ofVector
                  U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
                  geom.perHopRoutingInfoLength) (geom.routingInfoLength +
                  geom.perHopRoutingInfoLength))))
          d0 r.2.2.2 (fl ++ xorBytes ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
              geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
              (geom.routingInfoLength + geom.perHopRoutingInfoLength))
            (frontMask geom (spliceAt k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS
                streamS geom hvalid hmactag h16 W D0))
              (keysKs geom streamS (freshTail nike kdfS ((nike.decodePrivateKey d0).getD default)
                  (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
                  (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 W names) D0) (drawPos nike cipher macS kdfS
                  streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names
                  (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W names)
                  D0)).2.toArray)) k (D0.c.req.back.hops.length - 1 - k)))
          (fun y => if y = u then w else v)) (ha r.2.2.2 r.2.1)))) EvalDistEq.rfl

set_option maxHeartbeats 4000000 in
/-- **World 1 with the onion built like a reply layer, after the shared draws, on the backward
path: its draws are the common form too.** -/
theorem back1_draws {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher
    macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit A) (k : ℕ) (hp : D0.c.pos.val = k + 1) :
    (do
      let r ← $ᵗ (RSOR.Randomness nike geom)
      let rx ← $ᵗ (RSOR.Randomness nike geom)
      let bx ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let km ← $ᵗ (Vector UInt8 32)
      let seed ← $ᵗ (Vector UInt8 32)
      let _u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let _v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16) (backSet nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 (r, (rx,
          bx))) r km (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) (backDelta nike
          geom D0.c.req r k (keysKs geom streamS (backFrontKeys nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))
          (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D0)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m)))
          (keysTag macS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16)) .relay names D0) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D0) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0)) (blindElem nike
          (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0) (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) D0) seed).1 (tailOf nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names D0)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0) (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) D0) seed).2.toArray)
          ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength + geom.perHopRoutingInfoLength)
          - (k + 1) * geom.perHopRoutingInfoLength) (geom.routingInfoLength +
          geom.perHopRoutingInfoLength)))) (RSOR.clientKey nike geom rx.1)
        rx.2.2.2 (RSOR.filler nike geom (RSOR.path nike (D0.c.req.back.drop D0.c.pos)
          [.surbReply rx.2.2.2]) rx.1) (fun _ => bx))
      =ᵈ drawsCommon (L := ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
          geom.perHopRoutingInfoLength)) (R := geom.routingInfoLength) (fun f sk km X key sid fil g
          =>
        backH nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
            kdfS streamS geom hvalid hmactag h16) D0 f sk km X key sid ((Util.Bytes.ofVector
            fil).extract 0 (((geom.nrHops - D0.c.req.back.hops.length) *
            geom.perHopRoutingInfoLength) + ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))))
          (fun _ => g)) := by
  obtain ⟨hnnh, hper, hrouting, -, -⟩ := id hvalid
  have hlt : k + 1 < D0.c.req.back.hops.length := hp ▸ D0.c.pos.isLt
  have hle := D0.c.req.back.length_le
  have hjp : (k + 1) * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    have h1 : (k + 1) * geom.perHopRoutingInfoLength
        ≤ geom.nrHops * geom.perHopRoutingInfoLength :=
      Nat.mul_le_mul_right _ (le_trans (le_of_lt hlt) hle)
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    omega
  have hq : (geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
      geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength) = (k + 1) *
      geom.perHopRoutingInfoLength := by omega
  have hdl : (D0.c.req.back.drop D0.c.pos).hops.length
      = D0.c.req.back.hops.length - (k + 1) := by
    show (D0.c.req.back.hops.drop D0.c.pos.val).length = _
    rw [List.length_drop, hp]
  have e' : ∀ a b c : ℕ, b ≤ a → c < b → a - b + c = a - (b - c) := fun a b c h1 h2 => by
    omega
  have hfa : ∀ (sid : Vector UInt8 16) (d : RSOR.Draw nike geom),
      RSOR.filler nike geom (RSOR.path nike (D0.c.req.back.drop D0.c.pos) [.surbReply sid]) d
        = (Util.Bytes.ofVector d.2).extract 0 (((geom.nrHops - D0.c.req.back.hops.length) *
            geom.perHopRoutingInfoLength) + ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))) := fun sid d
            => by
    have hnum : (geom.nrHops - (RSOR.path nike (D0.c.req.back.drop D0.c.pos)
        [.surbReply sid]).size) * geom.perHopRoutingInfoLength = ((geom.nrHops -
            D0.c.req.back.hops.length) * geom.perHopRoutingInfoLength) + ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)) := by
      rw [hq, ← Nat.add_mul]
      exact congrArg (· * geom.perHopRoutingInfoLength)
        ((congrArg (fun m => geom.nrHops - m)
          ((RSOR.path_size nike (D0.c.req.back.drop D0.c.pos) _).trans hdl)).trans
          (e' _ _ _ hle hlt).symm)
    exact congrArg (fun m => (Util.Bytes.ofVector d.2).extract 0 m) hnum
  refine EvalDistEq.trans ?_ (evalDistEq_world1 (B := RSOR.Draw nike geom)
    (SD := Vector UInt8 32) (Nat.sub_le _ _)
    (fun r km seed t => backDelta nike geom D0.c.req r k (keysKs geom streamS (backFrontKeys nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16) D0))
      (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D0)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km) m)))
          (keysTag macS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16)) .relay names D0) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D0) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0))
      (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0) seed).1
          (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0) (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) D0) seed).2.toArray) t)
    (fun f sk km X key sid fil g =>
      backH nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16) D0 f sk km X key sid ((Util.Bytes.ofVector fil).extract
          0 (((geom.nrHops - D0.c.req.back.hops.length) * geom.perHopRoutingInfoLength) +
          ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength))))
        (fun _ => g)))
  exact EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun rx =>
    EvalDistEq.bind_right _ fun bx => EvalDistEq.bind_right _ fun km =>
    EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun U =>
      Eq.mpr (congrArg (· =ᵈ _) (congrArg (fun fl =>
        backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16) (backSet nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0
            (r, (rx, bx))) r km (xorBytes ((Util.Bytes.ofVector U).extract 0
            ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - (k + 1) *
            geom.perHopRoutingInfoLength)) (backDelta nike geom D0.c.req r k (keysKs geom streamS
            (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
            cipher macS kdfS streamS geom hvalid hmactag h16) D0)) (keysKs geom streamS (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
            seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) D0)) k (fun m => Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector km)
            m))) (keysTag macS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
            h16) names) D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
            seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) .relay names D0) (backFrontKeys nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16) D0) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0)) (blindElem
            nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
            seed).1 (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names D0) (drawHops nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            D0) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D0)
            seed).2.toArray) ((Util.Bytes.ofVector U).extract ((geom.routingInfoLength +
            geom.perHopRoutingInfoLength) - (k + 1) * geom.perHopRoutingInfoLength)
            (geom.routingInfoLength + geom.perHopRoutingInfoLength)))) (RSOR.clientKey nike geom
            rx.1)
          rx.2.2.2 fl (fun _ => bx)) (hfa rx.2.2.2 rx.1))) EvalDistEq.rfl

/-- At the exit, the hybrid plays world 1 from the shared draws: it reads nothing else of what
world 0 has drawn. -/
def backE1 {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary} :
    (KEMSphinx.Keystream geom × Vector UInt8 32 × PropDraw nike cipher macS kdfS streamS geom
    hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (RSOR.Randomness nike geom ×
    (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) A × (Vector UInt8
    (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength +
    geom.forwardPayloadLength)) → ProbComp Bool) :=
  fun s => back1Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W (backSet nike cipher
      macS kdfS streamS geom hvalid hmactag h16 W s.2.2.1 ())

/-- **What the two worlds are compared through, after the shared draws**: world 1 at the exit
or when the reply's header does not build, and on the backward path the common draws and the
shared game with a sender's packet after the relay. -/
def backMid {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A) : ProbComp Bool :=
  if D0.c.pos.val = 0
      ∨ ¬ pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply default]) 1 then
    back1Inner nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0
  else drawsCommon (L := ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((D0.c.pos.val
      - 1) + 1) * geom.perHopRoutingInfoLength)) (R := geom.routingInfoLength) (fun f sk km X key
      sid fil g =>
    backH nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 f sk km X key sid
        ((Util.Bytes.ofVector fil).extract 0 (((geom.nrHops - D0.c.req.back.hops.length) *
        geom.perHopRoutingInfoLength) + ((geom.routingInfoLength + geom.perHopRoutingInfoLength) -
        ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((D0.c.pos.val - 1) + 1) *
        geom.perHopRoutingInfoLength))))
      (fun _ => g))

set_option maxHeartbeats 4000000 in
/-- **World 0 with a fresh start, after the shared draws, is that**, off the draws on the
backward path on which the reply's header does not build. -/
theorem back0F_inner_mid {names : Role → Name} {A : (Protocols.RSOR.backwardWith W).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith W) .relay names Unit A)
    (hg : ¬ (¬ D0.c.pos.val = 0
      ∧ ¬ pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply default]) 1)) :
    (do
      let o ← backDraw0 nike geom
      let U ← $ᵗ (KEMSphinx.Keystream geom)
      let km ← $ᵗ (Vector UInt8 32)
      let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
      let d0 ← $ᵗ (Vector UInt8 nike.privateKeySize)
      backPost0 nike cipher macS kdfS streamS geom hvalid hmactag h16 W (backE1 nike cipher macS
          kdfS streamS geom hvalid hmactag h16 W) (U, km, (backSet nike cipher macS kdfS streamS
          geom hvalid hmactag h16 W D0 o), u, v) (freshTail nike kdfS
        ((nike.decodePrivateKey d0).getD default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.backwardWith W) .relay names (backPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 W names) (backSet nike cipher macS kdfS
            streamS geom hvalid hmactag h16 W D0 o))
        (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
            W) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 W
            names) (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 o))))
      =ᵈ backMid nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 := by
  unfold backMid
  by_cases h0 : D0.c.pos.val = 0
  · rw [ite_eq_left (Or.inl h0)]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o => EvalDistEq.bind_right _ fun U =>
      EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun u =>
      EvalDistEq.bind_right _ fun v => EvalDistEq.bind_right _ fun d0 =>
        Eq.mpr (congrArg (· =ᵈ _) (backPost0_exit nike cipher macS kdfS streamS geom hvalid hmactag
            h16 W (backE1 nike cipher macS kdfS streamS geom hvalid hmactag h16 W) (U, km, (backSet
            nike cipher macS kdfS streamS geom hvalid hmactag h16 W D0 o), u, v) _ h0))
          EvalDistEq.rfl) ?_
    exact (EvalDistEq.bind_right _ fun o =>
      (EvalDistEq.bind_right _ fun U =>
        (EvalDistEq.bind_right _ fun km =>
          (EvalDistEq.bind_right _ fun u =>
            (EvalDistEq.bind_right _ fun v =>
              OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom
                  hvalid hmactag h16 W D0)).trans
              (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom
                  hvalid hmactag h16 W D0))).trans
            (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom
                hvalid hmactag h16 W D0))).trans
          (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
              hmactag h16 W D0))).trans
        (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
            hmactag h16 W D0))).trans
      (OracleComp.EvalDistEq.bind_const _ (back1Inner nike cipher macS kdfS streamS geom hvalid
          hmactag h16 W D0))
  · have hT : pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply default]) 1 :=
      not_not.mp fun h => hg ⟨h0, h⟩
    rw [ite_eq_right (not_or.mpr ⟨h0, not_not.mpr hT⟩)]
    exact back0F_draws nike cipher macS kdfS streamS geom hvalid hmactag h16 W (backE1 nike cipher
        macS kdfS streamS geom hvalid hmactag h16 W) D0 (D0.c.pos.val - 1)
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm hT

/-- World 1's draws after the challenger's, and its run from a uniform keystream. -/
def back1Rest {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
    geom hvalid hmactag h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16).X) A)) : ProbComp Bool := do
  let km ← $ᵗ (Vector UInt8 32)
  let seed ← $ᵗ (Vector UInt8 32)
  let u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (backPlainS1
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) (km, seed, D)
      U u v

/-- The same draws, and the shared game with a sender's packet after the relay from what
world 1 draws for the onion it sends on. -/
def back1Tail {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
    geom hvalid hmactag h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16).X) A)) : ProbComp Bool := do
  let km ← $ᵗ (Vector UInt8 32)
  let seed ← $ᵗ (Vector UInt8 32)
  let _u ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let _v ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  backTailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16) D D.o.1 km
    (xorBytes ((Util.Bytes.ofVector U).extract 0 ((geom.routingInfoLength +
        geom.perHopRoutingInfoLength) - ((D.c.pos.val - 1) + 1) * geom.perHopRoutingInfoLength))
        (backDelta nike geom D.c.req D.o.1 (D.c.pos.val - 1) (keysKs geom streamS (backFrontKeys
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16) D))
      (keysKs geom streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names D) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D)
          seed).2.toArray) (Function.update (keysTag macS (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D)) (D.c.pos.val - 1) (fun m => Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector km) m))) (keysTag macS (tailOf nike kdfS (drawKey nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)) .relay names D) (drawHops nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D)
          seed).2.toArray) (blindElem nike (groupElem nike (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
          streamS geom hvalid hmactag h16)) .relay names D) (backFrontKeys nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16) D) 0) (backFrontKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D))
      (blindElem nike (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .relay names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D) (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names
          (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
          macS kdfS streamS geom hvalid hmactag h16) names) D) seed).1 (tailOf nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names D)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names (backPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) names) D) (drawPos nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap
          nike cipher macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16) names) D) seed).2.toArray) ((Util.Bytes.ofVector U).extract
          ((geom.routingInfoLength + geom.perHopRoutingInfoLength) - ((D.c.pos.val - 1) + 1) *
          geom.perHopRoutingInfoLength) (geom.routingInfoLength + geom.perHopRoutingInfoLength))))
    (RSOR.clientKey nike geom D.o.2.1.1) D.o.2.1.2.2.2
    (RSOR.filler nike geom (RSOR.path nike (D.c.req.back.drop D.c.pos)
      [.surbReply D.o.2.1.2.2.2]) D.o.2.1.1) (fun _ => D.o.2.2)

/-- The draws of world 1 on the backward path on which the reply's header builds and the onion
sent on does not. -/
def backBadS {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
    geom hvalid hmactag h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16).X) A)) : Prop :=
  ¬ D.c.pos.val = 0 ∧ pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply default]) 1 ∧ ¬ (∃
      x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.back.drop D.c.pos)
      [.surbReply D.o.2.1.2.2.2]) D.o.2.1.1 (⟨Array.replicate geom.forwardPayloadLength 0⟩ :
      ByteArray) 0 = .ok x0)

set_option maxHeartbeats 4000000 in
/-- On the backward path, when the reply's header and the onion sent on build, the two are the
same. -/
theorem back1Rest_eq_tail {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike
    cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary} (D : (PropDraw nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)) .relay names (RSOR.Randomness nike geom × (replySwap
    nike cipher macS kdfS streamS geom hvalid hmactag h16).X) A))
    (h0 : ¬ D.c.pos.val = 0) (hT : pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        default]) 1) (hL : (∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]) D.o.2.1.1 (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0)) : back1Rest nike cipher macS kdfS
        streamS geom hvalid hmactag h16 D = back1Tail nike cipher macS kdfS streamS geom hvalid
        hmactag h16 D := by
  obtain ⟨x0, hx0⟩ := hL
  unfold back1Rest back1Tail
  exact bind_congr fun km => bind_congr fun seed => bind_congr fun u => bind_congr fun v =>
    bind_congr fun U => back1_tailRun nike cipher macS kdfS streamS geom hvalid hmactag h16 D
        (D.c.pos.val - 1) (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
      ((pathBuilds_surbReply nike geom D.c.req.back default D.o.1.2.2.2 1).mp hT) x0 hx0 U km
      seed u v

omit hvalid hmactag h16 in
/-- The challenger's draws in world 1 with the onion built like a reply layer, one by one. -/
theorem swapDraw_bind {β : Type}
    (K : RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))) → ProbComp β)
    (hvalid : geom.ValidForNIKE nike) (hmactag : macS.tagSize = macLength)
    (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength) :
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16) >>= K)
      = (do
        let r ← $ᵗ (RSOR.Randomness nike geom)
        let rx ← $ᵗ (RSOR.Randomness nike geom)
        let bx ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        K (r, (rx, bx))) := by
  simp only [swapDraw, replySwap, bind_assoc, pure_bind]

/-- World 1 after the challenger's draws, with the shared game on the backward path when the
reply's header builds. -/
def back1Hyb {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
    geom hvalid hmactag h16)) .relay names (RSOR.Randomness nike geom × (replySwap nike cipher macS
    kdfS streamS geom hvalid hmactag h16).X) A)) : ProbComp Bool :=
  if D.c.pos.val = 0 ∨ ¬ pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply default]) 1 then
      back1Rest nike cipher macS kdfS streamS geom hvalid hmactag h16 D else back1Tail nike cipher
      macS kdfS streamS geom hvalid hmactag h16 D

set_option maxHeartbeats 4000000 in
/-- After the shared draws and the challenger's, that is the hybrid. -/
theorem back1Hyb_mid {names : Role → Name} {A : (Protocols.RSOR.backwardWith (replySwap nike cipher
    macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D0 : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit A) :
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16) >>= fun o => back1Hyb nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 o)) =ᵈ backMid nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
        geom hvalid hmactag h16) D0 := by
  unfold backMid
  by_cases hc : D0.c.pos.val = 0 ∨ ¬ pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply
      default]) 1
  · have e : ∀ o, back1Hyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (backSet nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
      geom hvalid hmactag h16) D0 o) = back1Rest nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) D0 o) :=
      fun o => ite_eq_left hc
    rw [ite_eq_left hc]
    exact EvalDistEq.bind_right _ fun o => Eq.mpr (congrArg (· =ᵈ _) (e o)) EvalDistEq.rfl
  · have e : ∀ o, back1Hyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (backSet nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
      geom hvalid hmactag h16) D0 o) = back1Tail nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (backSet nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) D0 o) :=
      fun o => ite_eq_right hc
    rw [ite_eq_right hc]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun o =>
      Eq.mpr (congrArg (· =ᵈ _) (e o)) EvalDistEq.rfl) ?_
    exact Eq.mpr (congrArg (· =ᵈ _) (swapDraw_bind nike cipher macS kdfS streamS geom
      (fun o => back1Tail nike cipher macS kdfS streamS geom hvalid hmactag h16 (backSet nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16) D0 o)) hvalid hmactag h16))
      (back1_draws nike cipher macS kdfS streamS geom hvalid hmactag h16 D0 (D0.c.pos.val - 1)
        (Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => hc (Or.inl h))).symm)

set_option maxHeartbeats 4000000 in
/-- **World 1 played from a uniform keystream is the hybrid**, off the draws on the backward
path on which the reply's header builds and the onion sent on does not. -/
theorem back1_mid_le (names : Role → Name) (A : (Protocols.RSOR.backwardWith (replySwap nike cipher
    macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    |(Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A) >>= back1Inner nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
        true]).toReal
      - (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names Unit (pure ()) A) >>= backMid nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b
          = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A)}[backBadS nike cipher
        macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have h1 : ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names Unit (pure ()) A) >>= back1Inner nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) =ᵈ
      ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A) >>= back1Rest nike
      cipher macS kdfS streamS geom hvalid hmactag h16) :=
    (propDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16) names A (swapDraw nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (back1Rest nike cipher macS kdfS streamS geom hvalid hmactag h16)).symm
  have h2 : ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A) >>= back1Hyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16) =ᵈ ((propDrawOf nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .relay names Unit (pure ()) A) >>= backMid nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) :=
    (propDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
        macS kdfS streamS geom hvalid hmactag h16) names A (swapDraw nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (back1Hyb nike cipher macS kdfS streamS geom hvalid hmactag h16)).trans
      (EvalDistEq.bind_right _ fun D0 => back1Hyb_mid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 D0)
  rw [h1 (fun b => b = true), ← h2 (fun b => b = true)]
  exact KEMSphinx.abs_prEvent_bind_sub_le_bad _ _ _ (fun D => backBadS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 D) fun D hD => by
    unfold back1Hyb
    by_cases hc : D.c.pos.val = 0 ∨ ¬ pathBuilds geom (RSOR.path nike D.c.req.back [.surbReply
        default]) 1
    · exact (ite_eq_left hc).symm
    · exact (back1Rest_eq_tail nike cipher macS kdfS streamS geom hvalid hmactag h16 D (fun h => hc
        (Or.inl h))
        (not_not.mp fun h => hc (Or.inr h))
        (not_not.mp fun h => hD ⟨fun h' => hc (Or.inl h'),
          not_not.mp fun h'' => hc (Or.inr h''), h⟩)).trans (ite_eq_right hc).symm

set_option maxHeartbeats 4000000 in
/-- **The backward path.** World 0 with a fresh start after the relay, playing world 1 at the
exit, differs from world 1 played from a uniform keystream by at most the chance that the
relay is on the backward path and the reply's header does not build, and the chance that it
builds there and the onion sent on does not. -/
theorem back0F_sub_back1_le (names : Role → Name) (A : (Protocols.RSOR.backwardWith (replySwap nike
    cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    |(Pr{let b ← (back0F nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16) names A (backE1 nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)))}[b = true]).toReal
      - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
          geom hvalid hmactag h16)) .relay names _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) A (propStrRun nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) .relay names (backPlace nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) names) A (backMS1 nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))
              (backPlainS1 nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
              cipher macS kdfS streamS geom hvalid hmactag h16)) (backViewS1 nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
              hmactag h16)))))}[b = true]).toReal|
    ≤ (Pr{let D0 ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
        h16)) .relay names Unit (pure ()) A)}[¬ D0.c.pos.val = 0 ∧ ¬ pathBuilds geom (RSOR.path
        nike D0.c.req.back [.surbReply default]) 1]).toReal
      + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
          h16)) .relay names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A)}[backBadS nike
          cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have hA := KEMSphinx.abs_prEvent_bind_sub_le_bad_dist (propDrawOf nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS
      geom hvalid hmactag h16)) .relay names Unit (pure ()) A) _ (backMid nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16))
    (fun D0 => ¬ D0.c.pos.val = 0 ∧ ¬ pathBuilds geom (RSOR.path nike D0.c.req.back [.surbReply
        default]) 1) (fun D0 hg => back0F_inner_mid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16) D0 hg)
  have hB := back1_mid_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  unfold back0F
  rw [(propDrawOf_set nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
      macS kdfS streamS geom hvalid hmactag h16) names A (backDraw0 nike geom) _) (fun b => b =
      true),
    (back1_pre nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16) names A) (fun b => b = true)]
  refine (abs_sub_le _ (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.backwardWith (replySwap nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) .relay names Unit (pure ()) A) >>= backMid nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
      true]).toReal _).trans
    (add_le_add hA ?_)
  rw [abs_sub_comm]
  exact hB

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
