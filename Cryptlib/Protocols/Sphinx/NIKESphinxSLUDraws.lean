/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.KEMSphinxWrap
import Cryptlib.Protocols.Sphinx.KEMSphinxTailGame
import Cryptlib.Protocols.Sphinx.KEMSphinxTailDef6

namespace Cryptlib.Protocols.Sphinx.NIKESphinx

open OracleComp OracleSpec ENNReal
open Cryptlib.Protocols.Sphinx.Common (xorBytes)

/-! # SLU← for NIKE Sphinx: independent uniform draws

Facts about uniform strings and independent draws, with no Sphinx in them, for the last
comparison of the two worlds on the backward path. -/

section ShiftHead

/-- A string masked by `c`. -/
def maskVec {L : ℕ} (c : ByteArray) (h : Vector UInt8 L) : Vector UInt8 L :=
  Util.Bytes.toVecN L (xorBytes (Util.Bytes.ofVector h) c)

theorem ofVector_maskVec {L : ℕ} (c : ByteArray) (h : Vector UInt8 L) :
    Util.Bytes.ofVector (maskVec c h) = xorBytes (Util.Bytes.ofVector h) c :=
  Util.Bytes.ofVector_toVecN _ (by
    rw [Cryptlib.Protocols.Sphinx.Common.size_xorBytes, Util.Bytes.size_ofVector])

/-- Masking by a fixed string is a bijection: it undoes itself. -/
theorem maskVec_bijective {L : ℕ} (c : ByteArray) : Function.Bijective (maskVec (L := L) c) :=
  Function.Involutive.bijective fun h => by
    show Util.Bytes.toVecN L (xorBytes (Util.Bytes.ofVector (maskVec c h)) c) = h
    rw [ofVector_maskVec, Cryptlib.Protocols.Sphinx.Common.xorBytes_xorBytes,
      Util.Bytes.toVecN_ofVector]

end ShiftHead

section Draws

open Cryptlib.Protocols.Sphinx.KEMSphinx (padFiller ofVector_padFiller padFiller_bijective
  evalDistEq_pair_of_bijective)

/-- **A prefix of a uniform string is a uniform string.** -/
theorem evalDistEq_prefix {δ : Type} {R m : ℕ} (hm : m ≤ R) (K : ByteArray → ProbComp δ) :
    ($ᵗ (Vector UInt8 R) >>= fun r => K ((Util.Bytes.ofVector r).extract 0 m))
      =ᵈ ($ᵗ (Vector UInt8 m) >>= fun w => K (Util.Bytes.ofVector w)) := by
  have hc : m + (R - m) = R := Nat.add_sub_cancel' hm
  have e : ∀ (w : Vector UInt8 m) (t : Vector UInt8 (R - m)),
      (Util.Bytes.ofVector (padFiller hc ByteArray.empty w t)).extract 0 m
        = Util.Bytes.ofVector w := fun w t => by
    rw [ofVector_padFiller]
    have := Util.Bytes.extract_append_left (Util.Bytes.ofVector w)
      (xorBytes (Util.Bytes.ofVector t) ByteArray.empty)
    rw [Util.Bytes.size_ofVector] at this
    exact this
  refine EvalDistEq.trans (evalDistEq_pair_of_bijective (padFiller_bijective hc ByteArray.empty)
    (fun r => K ((Util.Bytes.ofVector r).extract 0 m))).symm ?_
  exact EvalDistEq.bind_right _ fun w =>
    (EvalDistEq.bind_right _ fun t => by rw [e w t]).trans
      (OracleComp.EvalDistEq.bind_const _ _)

/-- **A prefix of a uniform string followed by a masked uniform string is a longer prefix of a
uniform string.** -/
theorem evalDistEq_filler {δ : Type} {R a b : ℕ} (hab : a + b ≤ R) (M : ByteArray)
    (K : ByteArray → ProbComp δ) :
    (do
      let r ← $ᵗ (Vector UInt8 R)
      let t ← $ᵗ (Vector UInt8 b)
      K ((Util.Bytes.ofVector r).extract 0 a ++ xorBytes (Util.Bytes.ofVector t) M))
      =ᵈ ($ᵗ (Vector UInt8 R) >>= fun r => K ((Util.Bytes.ofVector r).extract 0 (a + b))) := by
  refine (evalDistEq_prefix (le_trans (Nat.le_add_right a b) hab) (fun f =>
    $ᵗ (Vector UInt8 b) >>= fun t => K (f ++ xorBytes (Util.Bytes.ofVector t) M))).trans ?_
  refine EvalDistEq.trans ?_ (evalDistEq_prefix hab K).symm
  have h := evalDistEq_pair_of_bijective (padFiller_bijective (rfl : a + b = a + b) M)
    (fun w => K (Util.Bytes.ofVector w))
  simpa only [ofVector_padFiller] using h

/-- **A uniform string whose head is masked by a function of its tail** is a uniform head and
a uniform tail. -/
theorem evalDistEq_shiftHead {δ : Type} {n L : ℕ} (hL : L ≤ n) (Δ : ByteArray → ByteArray)
    (K : ByteArray → ByteArray → ProbComp δ) :
    ($ᵗ (Vector UInt8 n) >>= fun U =>
        K (xorBytes ((Util.Bytes.ofVector U).extract 0 L)
          (Δ ((Util.Bytes.ofVector U).extract L n))) ((Util.Bytes.ofVector U).extract L n))
      =ᵈ (do
        let t ← $ᵗ (Vector UInt8 (n - L))
        let X ← $ᵗ (Vector UInt8 L)
        K (Util.Bytes.ofVector X) (Util.Bytes.ofVector t)) := by
  have hc : L + (n - L) = n := Nat.add_sub_cancel' hL
  have e : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      Util.Bytes.ofVector (padFiller hc (KEMSphinx.zeroBytes (n - L)) h t)
        = Util.Bytes.ofVector h ++ Util.Bytes.ofVector t := fun h t => by
    rw [ofVector_padFiller, KEMSphinx.xorBytes_zeroBytes]
  have e1 : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      (Util.Bytes.ofVector h ++ Util.Bytes.ofVector t).extract 0 L = Util.Bytes.ofVector h :=
      fun h t => by
    have := Util.Bytes.extract_append_left (Util.Bytes.ofVector h) (Util.Bytes.ofVector t)
    rw [Util.Bytes.size_ofVector] at this
    exact this
  have e2 : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      (Util.Bytes.ofVector h ++ Util.Bytes.ofVector t).extract L n = Util.Bytes.ofVector t :=
      fun h t => by
    have := Util.Bytes.extract_append_right (Util.Bytes.ofVector h) (Util.Bytes.ofVector t)
    rw [Util.Bytes.size_ofVector, Util.Bytes.size_ofVector, hc] at this
    exact this
  refine EvalDistEq.trans (evalDistEq_pair_of_bijective
    (padFiller_bijective hc (KEMSphinx.zeroBytes (n - L)))
    (fun U => K (xorBytes ((Util.Bytes.ofVector U).extract 0 L)
      (Δ ((Util.Bytes.ofVector U).extract L n))) ((Util.Bytes.ofVector U).extract L n))).symm ?_
  simp only [e, e1, e2]
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.bind_right _ fun t => ?_
  have h := KEMSphinx.evalDistEq_of_bijective
    (maskVec_bijective (L := L) (Δ (Util.Bytes.ofVector t)))
    (fun X => K (Util.Bytes.ofVector X) (Util.Bytes.ofVector t))
  simpa only [ofVector_maskVec] using h

/-- **A uniform string is its head and its tail, drawn apart.** -/
theorem evalDistEq_split {δ : Type} {n L : ℕ} (hL : L ≤ n)
    (K : Vector UInt8 L → Vector UInt8 (n - L) → ProbComp δ) :
    ($ᵗ (Vector UInt8 n) >>= fun U =>
        K (Util.Bytes.toVecN L ((Util.Bytes.ofVector U).extract 0 L))
          (Util.Bytes.toVecN (n - L) ((Util.Bytes.ofVector U).extract L n)))
      =ᵈ (do
        let h ← $ᵗ (Vector UInt8 L)
        let t ← $ᵗ (Vector UInt8 (n - L))
        K h t) := by
  have hc : L + (n - L) = n := Nat.add_sub_cancel' hL
  have e : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      Util.Bytes.ofVector (padFiller hc (KEMSphinx.zeroBytes (n - L)) h t)
        = Util.Bytes.ofVector h ++ Util.Bytes.ofVector t := fun h t => by
    rw [ofVector_padFiller, KEMSphinx.xorBytes_zeroBytes]
  have e1 : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      (Util.Bytes.ofVector h ++ Util.Bytes.ofVector t).extract 0 L = Util.Bytes.ofVector h :=
      fun h t => by
    have := Util.Bytes.extract_append_left (Util.Bytes.ofVector h) (Util.Bytes.ofVector t)
    rw [Util.Bytes.size_ofVector] at this
    exact this
  have e2 : ∀ (h : Vector UInt8 L) (t : Vector UInt8 (n - L)),
      (Util.Bytes.ofVector h ++ Util.Bytes.ofVector t).extract L n = Util.Bytes.ofVector t :=
      fun h t => by
    have := Util.Bytes.extract_append_right (Util.Bytes.ofVector h) (Util.Bytes.ofVector t)
    rw [Util.Bytes.size_ofVector, Util.Bytes.size_ofVector, hc] at this
    exact this
  refine EvalDistEq.trans (evalDistEq_pair_of_bijective
    (padFiller_bijective hc (KEMSphinx.zeroBytes (n - L)))
    (fun U => K (Util.Bytes.toVecN L ((Util.Bytes.ofVector U).extract 0 L))
      (Util.Bytes.toVecN (n - L) ((Util.Bytes.ofVector U).extract L n)))).symm ?_
  simp only [e, e1, e2, Util.Bytes.toVecN_ofVector]
  exact EvalDistEq.rfl

/-- A uniform pair is two uniform draws. -/
theorem evalDistEq_prod {α β δ : Type} [SampleableType α] [SampleableType β]
    (K : α × β → ProbComp δ) :
    ($ᵗ (α × β) >>= K) =ᵈ (do let a ← $ᵗ α; let b ← $ᵗ β; K (a, b)) :=
  (evalDistEq_pair_of_bijective (g := Prod.mk) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩ K).symm

/-- A uniform quadruple is four uniform draws. -/
theorem evalDistEq_quad {α β γ ι δ : Type} [SampleableType α] [SampleableType β]
    [SampleableType γ] [SampleableType ι] (K : α × β × γ × ι → ProbComp δ) :
    ($ᵗ (α × β × γ × ι) >>= K)
      =ᵈ (do
        let a ← $ᵗ α
        let b ← $ᵗ β
        let c ← $ᵗ γ
        let i ← $ᵗ ι
        K (a, b, c, i)) :=
  (evalDistEq_prod K).trans (EvalDistEq.bind_right _ fun a =>
    (evalDistEq_prod fun r => K (a, r)).trans (EvalDistEq.bind_right _ fun b =>
      evalDistEq_prod fun r => K (a, b, r)))

section Worlds

variable {F B S I KM SD Key G : Type} [SampleableType F] [SampleableType B] [SampleableType S]
  [SampleableType I] [SampleableType KM] [SampleableType SD] [SampleableType Key]
  [SampleableType G] {n L R : ℕ}

/-- **The draws both worlds come to on the backward path**: the forward path's draw, the
reply's payload key, then a sender's secret, filler and reply ID for the layers after the
relay, the block handed on, the relay's MAC key, and a uniform head for its keystream. -/
def drawsCommon (H : F → S → KM → ByteArray → Key → I → Vector UInt8 R → G → ProbComp Bool) :
    ProbComp Bool := do
  let f ← $ᵗ F
  let sk ← $ᵗ S
  let key ← $ᵗ Key
  let fil ← $ᵗ (Vector UInt8 R)
  let sid ← $ᵗ I
  let g ← $ᵗ G
  let km ← $ᵗ KM
  let X ← $ᵗ (Vector UInt8 L)
  H f sk km (Util.Bytes.ofVector X) key sid fil g

/-- **World 1's draws are those.** Its keystream's head is shifted by a function of its tail
and of the other draws; the tail, the relay's blinding seed and two blocks are not read
otherwise; of its randomness it reads the forward draw and the payload key, and of the onion's
the first draw and the reply ID. -/
theorem evalDistEq_world1 (hL : L ≤ n) (Δ : F × B × S × I → KM → SD → ByteArray → ByteArray)
    (H : F → S → KM → ByteArray → Key → I → Vector UInt8 R → G → ProbComp Bool) :
    (do
      let r ← $ᵗ (F × B × S × I)
      let rx ← $ᵗ ((Key × Vector UInt8 R) × B × S × I)
      let bx ← $ᵗ G
      let km ← $ᵗ KM
      let seed ← $ᵗ SD
      let _u ← $ᵗ G
      let _v ← $ᵗ G
      let U ← $ᵗ (Vector UInt8 n)
      H r.1 r.2.2.1 km (xorBytes ((Util.Bytes.ofVector U).extract 0 L)
        (Δ r km seed ((Util.Bytes.ofVector U).extract L n))) rx.1.1 rx.2.2.2 rx.1.2 bx)
      =ᵈ drawsCommon (L := L) H := by
  have step : ∀ (r : F × B × S × I) (rx : (Key × Vector UInt8 R) × B × S × I) (bx : G) (km : KM),
      (do
        let seed ← $ᵗ SD
        let _u ← $ᵗ G
        let _v ← $ᵗ G
        let U ← $ᵗ (Vector UInt8 n)
        H r.1 r.2.2.1 km (xorBytes ((Util.Bytes.ofVector U).extract 0 L)
          (Δ r km seed ((Util.Bytes.ofVector U).extract L n))) rx.1.1 rx.2.2.2 rx.1.2 bx)
        =ᵈ ($ᵗ (Vector UInt8 L) >>= fun X =>
          H r.1 r.2.2.1 km (Util.Bytes.ofVector X) rx.1.1 rx.2.2.2 rx.1.2 bx) :=
      fun r rx bx km =>
    (EvalDistEq.bind_right _ fun seed =>
      (EvalDistEq.bind_right _ fun _ =>
        (EvalDistEq.bind_right _ fun _ =>
          (evalDistEq_shiftHead hL (Δ r km seed) (fun X _ =>
            H r.1 r.2.2.1 km X rx.1.1 rx.2.2.2 rx.1.2 bx)).trans
            (OracleComp.EvalDistEq.bind_const _ _)).trans
          (OracleComp.EvalDistEq.bind_const _ _)).trans
        (OracleComp.EvalDistEq.bind_const _ _)).trans
      (OracleComp.EvalDistEq.bind_const _ _)
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun rx =>
    EvalDistEq.bind_right _ fun bx => EvalDistEq.bind_right _ fun km => step r rx bx km) ?_
  refine EvalDistEq.trans (evalDistEq_quad _) ?_
  unfold drawsCommon
  dsimp only
  refine EvalDistEq.bind_right _ fun f => ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.bind_right _ fun sk => ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (evalDistEq_quad _) ?_
  dsimp only
  refine EvalDistEq.trans (evalDistEq_prod _) ?_
  dsimp only
  refine EvalDistEq.bind_right _ fun key => EvalDistEq.bind_right _ fun fil => ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  exact OracleComp.EvalDistEq.bind_const _ _

/-- **World 0's draws, with a fresh start after the relay, are those too.** The relay decrypts
one block, so the block it hands on is fresh (`hfresh`); the keystream's head is shifted by a
function of its tail and of the other draws; and the filler of the layers after the relay, a
prefix of the reply's filler followed by the keystream's tail under a mask, is a longer prefix
of a uniform filler. Of its randomness it reads besides the forward draw, the payload key and
the reply ID. -/
theorem evalDistEq_world0 {Bk : Type} [SampleableType Bk] [DecidableEq G] {a : ℕ} (hL : L ≤ n)
    (hab : a + (n - L) ≤ R)
    (Δ : F × (Bk × Vector UInt8 R) × S × I → KM → Key → ByteArray → ByteArray)
    (M : Key → ByteArray)
    (J : F → S → KM → ByteArray → Key → I → ByteArray → (G → G) → ProbComp Bool)
    (hfresh : ∀ f sk km X key sid fil,
      (do
        let u ← $ᵗ G
        let w ← $ᵗ G
        let v ← $ᵗ G
        J f sk km X key sid fil (fun y => if y = u then w else v))
        =ᵈ ($ᵗ G >>= fun g => J f sk km X key sid fil (fun _ => g))) :
    (do
      let r ← $ᵗ (F × (Bk × Vector UInt8 R) × S × I)
      let w ← $ᵗ G
      let U ← $ᵗ (Vector UInt8 n)
      let km ← $ᵗ KM
      let u ← $ᵗ G
      let v ← $ᵗ G
      let d0 ← $ᵗ Key
      J r.1 r.2.2.1 km (xorBytes ((Util.Bytes.ofVector U).extract 0 L)
          (Δ r km d0 ((Util.Bytes.ofVector U).extract L n))) d0 r.2.2.2
        ((Util.Bytes.ofVector r.2.1.2).extract 0 a
          ++ xorBytes ((Util.Bytes.ofVector U).extract L n) (M d0))
        (fun y => if y = u then w else v))
      =ᵈ drawsCommon (L := L) (R := R) (fun f sk km X key sid fil g =>
        J f sk km X key sid ((Util.Bytes.ofVector fil).extract 0 (a + (n - L)))
          (fun _ => g)) := by
  unfold drawsCommon
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun w =>
      EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _
      fun u => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun w =>
      EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun U =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun U =>
      EvalDistEq.bind_right _ fun km => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun U =>
      EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun d0 =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun d0 => EvalDistEq.bind_right _ fun U => hfresh _ _ _ _ _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun d0 => evalDistEq_shiftHead hL (Δ r km d0) (fun X t =>
    $ᵗ G >>= fun g => J r.1 r.2.2.1 km X d0 r.2.2.2
      ((Util.Bytes.ofVector r.2.1.2).extract 0 a ++ xorBytes t (M d0)) (fun _ => g))) ?_
  refine EvalDistEq.trans (evalDistEq_quad _) ?_
  dsimp only
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => evalDistEq_prod _) ?_
  dsimp only
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun km =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _
      fun d0 => evalDistEq_filler hab (M d0) (fun fl =>
    $ᵗ (Vector UInt8 L) >>= fun X => $ᵗ G >>= fun g =>
      J f sk km (Util.Bytes.ofVector X) d0 sid fl (fun _ => g))) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _
      fun d0 => EvalDistEq.bind_right _ fun fil => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun d0 =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun sid => EvalDistEq.bind_right _ fun d0 => EvalDistEq.bind_right _
      fun fil => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun sk =>
      EvalDistEq.bind_right _ fun d0 => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact EvalDistEq.rfl

/-- **World 0's draws at the exit, in the order of the encrypt-once game with the cipher.** The
key material of the SURB is the cipher's key and IV; the block for a changed payload and the
block the challenger draws for the backward path are not read. -/
theorem evalDistEq_exit0
    (E : Vector UInt8 48 → Vector UInt8 16 → F → B → I → KM → SD → G → Vector UInt8 n →
      ProbComp Bool) :
    (do
      let r ← $ᵗ (F × B × Vector UInt8 64 × I)
      let _w ← $ᵗ G
      let _v ← $ᵗ G
      let km ← $ᵗ KM
      let seed ← $ᵗ SD
      let u ← $ᵗ G
      let U ← $ᵗ (Vector UInt8 n)
      E (Util.Bytes.toVecN 48 ((Util.Bytes.ofVector r.2.2.1).extract 0 48))
        (Util.Bytes.toVecN (64 - 48) ((Util.Bytes.ofVector r.2.2.1).extract 48 64)) r.1 r.2.1
        r.2.2.2 km seed u U)
      =ᵈ (do
        let k ← $ᵗ (Vector UInt8 48)
        let iv ← $ᵗ (Vector UInt8 (64 - 48))
        let f ← $ᵗ F
        let d ← $ᵗ B
        let sid ← $ᵗ I
        let km ← $ᵗ KM
        let seed ← $ᵗ SD
        let u ← $ᵗ G
        let U ← $ᵗ (Vector UInt8 n)
        E k iv f d sid km seed u U) := by
  refine EvalDistEq.trans (evalDistEq_quad _) ?_
  dsimp only
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
      EvalDistEq.bind_right _ fun sk => EvalDistEq.bind_right _ fun sid =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
      EvalDistEq.bind_right _ fun sk => EvalDistEq.bind_right _ fun sid =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact evalDistEq_split (n := 64) (L := 48) (by decide) (fun k iv => do
    let f ← $ᵗ F
    let d ← $ᵗ B
    let sid ← $ᵗ I
    let km ← $ᵗ KM
    let seed ← $ᵗ SD
    let u ← $ᵗ G
    let U ← $ᵗ (Vector UInt8 n)
    E k iv f d sid km seed u U)

/-- **World 1's draws at the exit, in the order of the encrypt-once game with a uniform
block.** Of its randomness it reads the forward draw, and of what it draws for the onion sent
on the first draw, the reply ID and the block. -/
theorem evalDistEq_exit1 {D : Type} [SampleableType D]
    (E : G → F → D → I → KM → SD → G → Vector UInt8 n → ProbComp Bool) :
    (do
      let r ← $ᵗ (F × B × S × I)
      let rx ← $ᵗ (D × B × S × I)
      let bx ← $ᵗ G
      let km ← $ᵗ KM
      let seed ← $ᵗ SD
      let u ← $ᵗ G
      let U ← $ᵗ (Vector UInt8 n)
      E bx r.1 rx.1 rx.2.2.2 km seed u U)
      =ᵈ (do
        let g ← $ᵗ G
        let f ← $ᵗ F
        let d ← $ᵗ D
        let sid ← $ᵗ I
        let km ← $ᵗ KM
        let seed ← $ᵗ SD
        let u ← $ᵗ G
        let U ← $ᵗ (Vector UInt8 n)
        E g f d sid km seed u U) := by
  refine EvalDistEq.trans (evalDistEq_quad _) ?_
  dsimp only
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => evalDistEq_quad _) ?_
  dsimp only
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => EvalDistEq.bind_right _ fun d =>
      OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun f => OracleComp.EvalDistEq.bind_bind_swap _
      _ _) ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

end Worlds

end Draws

end Cryptlib.Protocols.Sphinx.NIKESphinx
