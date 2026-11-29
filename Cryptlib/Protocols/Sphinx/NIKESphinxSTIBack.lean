/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTI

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

/-! # STI↔ for NIKE Sphinx: the whole backward path and the path cut at the honest relay

From a uniform keystream at the honest backward relay, the world of the request with the whole
backward path, at the relay's keystream with its head shifted, is the world of the request with
the path cut at the relay. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The hops' keys of a request's backward path on a draw, the honest backward relay's
replaced. -/
def tbK (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : List HopKeys
    :=
  drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
      : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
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
      hmactag h16) c)) .back names x) default) default

/-- The hops' keystreams. -/
def tbKs (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : ℕ → ByteArray
    :=
  keysKs geom streamS (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

/-- The hops' tagging functions. -/
def tbTg (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) :
    ℕ → ByteArray → ByteArray :=
  keysTag macS (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

/-- The elements that reach the hops. -/
def tbGe (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : ℕ → ByteArray
    :=
  blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2))))
    (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

/-- The path of a draw for the whole backward path is that path: the honest backward relay's
key is already at its place. -/
theorem tbHops_mid {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) names) x.2.2 = (RSOR.path nike x.2.2.c.req.back
        []) := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hrelw : x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk = honAt nike cipher macS kdfS streamS
      geom hvalid hmactag h16 .back names x.2.2.k.1 x.2.2.keys .back :=
    x.2.2.c.backRelay
  have hkeyw : (x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk).key = x.2.2.k.1 := by
    rw [hrelw]
    rfl
  exact modify_publicKey_self (RSOR.path nike x.2.2.c.req.back []) (x.2.2.c.back : ℕ)
    (Util.Bytes.ofVector (nike.encodePublicKey x.2.2.k.1.1))
    (lt_of_lt_of_eq hk (RSOR.path_size nike _ _).symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hk]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkeyw)

/-- The path of a draw for the backward path cut at the relay is that path. -/
theorem tbHops_cut {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) names) x.2.2 = (RSOR.path nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []) := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hkc : (x.2.2.c.back : ℕ) < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length :=
      lt_of_lt_of_eq (Nat.lt_succ_self _) hlenc.symm
  have hrelw : x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk = honAt nike cipher macS kdfS streamS
      geom hvalid hmactag h16 .back names x.2.2.k.1 x.2.2.keys .back :=
    x.2.2.c.backRelay
  have hkeyc : ((x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops[(x.2.2.c.back : ℕ)]'hkc).key =
      x.2.2.k.1 := by
    have h1 : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops[(x.2.2.c.back : ℕ)]'hkc =
        x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk := List.getElem_take
    rw [h1, hrelw]
    rfl
  exact modify_publicKey_self (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [])
      (x.2.2.c.back : ℕ)
    (Util.Bytes.ofVector (nike.encodePublicKey x.2.2.k.1.1))
    (lt_of_lt_of_eq hkc (RSOR.path_size nike _ _).symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hkc]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkeyc)

set_option maxHeartbeats 4000000 in
/-- **The hops up to the honest backward relay have the same keys on the whole backward path
and on the path cut at the relay.** -/
theorem tbK_front {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    ∀ i, i < (x.2.2.c.back : ℕ) + 1 → (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x).toArray[i]! = (tbK nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x).toArray[i]! := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hs0w : (RSOR.path nike x.2.2.c.req.back []).size = x.2.2.c.req.back.hops.length :=
      RSOR.path_size nike _ _
  have hs0c : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []).size = (x.2.2.c.back :
      ℕ) + 1 := (RSOR.path_size nike _ _).trans hlenc
  have hKw : tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) x = hopKeysWith nike kdfS (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (RSOR.path nike x.2.2.c.req.back
      []) (x.2.2.c.back : ℕ) (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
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
      hmactag h16) c)) .back names x) default).1 default) (RSOR.path nike x.2.2.c.req.back []).size
      := by
    unfold tbK drawKeys
    exact congrArg (fun hp : Array PathHop => hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x.2.2) hp (x.2.2.c.back : ℕ) (restKeys (propPayRest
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
        hvalid hmactag h16) c)) .back names x) default).1 default) hp.size)
      (tbHops_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 x)
  have hKc : tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) x = hopKeysWith nike kdfS (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []) (x.2.2.c.back : ℕ) (restKeys (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default).1 default) (RSOR.path nike (x.2.2.c.req.back.take
      (x.2.2.c.back + 1)) []).size := by
    unfold tbK drawKeys
    exact congrArg (fun hp : Array PathHop => hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x.2.2) hp (x.2.2.c.back : ℕ) (restKeys (propPayRest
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
        hvalid hmactag h16) c)) .back names x) default).1 default) hp.size)
      (tbHops_cut nike cipher macS kdfS streamS geom hvalid hmactag h16 x)
  intro i hi
  rw [hKc, hKw]
  exact hopKeysWith_cut nike kdfS _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [])
      (RSOR.path nike x.2.2.c.req.back []) (x.2.2.c.back : ℕ) _ (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []).size (RSOR.path nike x.2.2.c.req.back []).size
    (by rw [hs0c, hs0w]; exact Nat.succ_le_of_lt hk)
    (fun m hm => by
      have hm' : m < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length := lt_of_lt_of_eq hm
          (RSOR.path_size nike _ _)
      have hmw : m < x.2.2.c.req.back.hops.length :=
        lt_of_lt_of_le (lt_of_lt_of_eq hm' hlenc) (Nat.succ_le_of_lt hk)
      rw [RSOR.path_getElem! nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [] m hm',
          RSOR.path_getElem! nike x.2.2.c.req.back [] m hmw]
      exact congrArg (fun h : Protocols.RSOR.Hop Name (RSOR.Key nike) =>
        Util.Bytes.ofVector (nike.encodePublicKey h.key.1)) List.getElem_take)
    i (lt_of_lt_of_eq hi hs0c.symm)

/-- So the hops in front of the relay have the same keystreams, tagging functions and
elements, and the relay the same element. -/
theorem tb_front {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    (∀ m < (x.2.2.c.back : ℕ), (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m = (tbKs nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) x) m ∧ (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) m = (tbTg nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m ∧
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) m = (tbGe nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m)
      ∧ (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) = (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) := by
  have hkeys := tbK_front nike cipher macS kdfS streamS geom hvalid hmactag h16 x
  have hgeAll : ∀ m, m ≤ (x.2.2.c.back : ℕ) → (tbGe nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m = (tbGe nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) m := fun m hm =>
    blindElem_congr_lt nike _ _ _ m fun n hn => by
      rw [hkeys n (lt_of_lt_of_le hn (Nat.le_succ_of_le hm))]
  refine ⟨fun m hm => ⟨?_, ?_, hgeAll m (le_of_lt hm)⟩, hgeAll _ (le_refl _)⟩
  · unfold tbKs keysKs
    rw [hkeys m (Nat.lt_succ_of_lt hm)]
  · funext M
    unfold tbTg keysTag
    rw [hkeys m (Nat.lt_succ_of_lt hm)]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The shifted keystream has a keystream's length. -/
theorem midShiftU_size (kf : ℕ → ByteArray) (tg : ℕ → ByteArray → ByteArray)
    (ge : ℕ → ByteArray) (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ)
    (U : ByteArray) (hU : U.size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) :
    (midShiftU nike geom kf tg ge fil fil' path path' J U).size = (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := by
  unfold midShiftU
  rw [ByteArray.size_append, Cryptlib.Protocols.Sphinx.Common.size_xorBytes,
    ByteArray.size_extract, ByteArray.size_extract, hU]
  omega

/-- **The honest backward relay's keystream for the whole backward path that matches a
keystream for the path cut at the relay**: its head shifted by the difference of what the
relay masks on the two paths. -/
def tailBackShift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) : KEMSphinx.Keystream geom :=
  Util.Bytes.toVecN _ (if (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length then (midShiftU
      nike geom (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take
      (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back
      [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) else (lastShiftU geom
      (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back +
      1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)))

/-- The draws on which the two requests' worlds show the same: both reply headers build. -/
def tailBackGood {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) : Prop :=
  pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size ∧ pathBuilds geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]).size

set_option maxHeartbeats 4000000 in
/-- **The reply's header over the whole backward path, at the shifted keystream, and over the
path cut at the relay.** The bytes under the relay's tag are the same, and with the same tag
there so is the header of every layer up to the relay. -/
theorem tb_hdr_shift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) (hg : tailBackGood nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x) (T : ByteArray)
    (hT : T.size = macLength) :
    hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
        (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
        (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
        U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => T)
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back
        [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
        = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
            (x.2.2.c.back : ℕ) fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike
            geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
            x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
            [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
      ∧ ∀ i, i ≤ (x.2.2.c.back : ℕ) →
        layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag
            h16 x U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path
            nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike
            x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) i
          = layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
              ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
              (x.2.2.c.back : ℕ) fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
              (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
              [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take
              (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) i := by
  obtain ⟨hBw, hBc⟩ := hg
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨hfront, hgeK⟩ := tb_front nike cipher macS kdfS streamS geom hvalid hmactag h16 x
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hszw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size =
      x.2.2.c.req.back.hops.length := RSOR.path_size nike _ _
  have hszc : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size = (x.2.2.c.back : ℕ) + 1 := (RSOR.path_size nike _ _).trans hlenc
  have hpath : ∀ i < (x.2.2.c.back : ℕ), (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2])[i]!.commands = (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2])[i]!.commands
      ∧ (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])[i + 1]!.id = (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])[i + 1]!.id := fun
          i hi => by
    have hiw : i < x.2.2.c.req.back.hops.length := lt_trans hi hk
    have hic : i < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length := lt_of_lt_of_eq
        (Nat.lt_succ_of_lt hi) hlenc.symm
    have hi1w : i + 1 < x.2.2.c.req.back.hops.length := lt_of_le_of_lt (Nat.succ_le_of_lt hi) hk
    have hi1c : i + 1 < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length :=
      lt_of_lt_of_eq (Nat.succ_lt_succ hi) hlenc.symm
    rw [RSOR.path_getElem! nike x.2.2.c.req.back _ i hiw, RSOR.path_getElem! nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ i hic,
      RSOR.path_getElem! nike x.2.2.c.req.back _ (i + 1) hi1w, RSOR.path_getElem! nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ (i + 1) hi1c]
    exact ⟨(ite_eq_right (Nat.ne_of_lt hi1w)).trans (ite_eq_right (Nat.ne_of_lt hi1c)).symm,
      congrArg (fun h : Protocols.RSOR.Hop Name (RSOR.Key nike) => h.name)
        (List.getElem_take (xs := x.2.2.c.req.back.hops)).symm⟩
  have hUs : (Util.Bytes.ofVector U).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)
      := Util.Bytes.size_ofVector _
  have hkfw : ∀ k, ((tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => streamS.keystream_size _ _ _
  have hkfc : ∀ k, ((tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => streamS.keystream_size _ _ _
  have htgw : ∀ i m, ((tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have htgc : ∀ i m, ((tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have hgew : ∀ k, ((tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans (Util.Bytes.size_ofVector _)
  have hnw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size ≤ geom.nrHops :=
      le_of_eq_of_le hszw x.2.2.c.req.back.length_le
  have hfillw : (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size) * geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hfillc : (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]).size) *
      geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hB1c : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ)
      (by
    rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
        [.surbReply x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans hszc.symm]
    exact hBc)
  by_cases hmid : (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length
  · have hSh : (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x U)) = (midShiftU nike geom (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path
      nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector U)) := by
      unfold tailBackShift
      rw [ite_eq_left hmid]
      exact Util.Bytes.ofVector_toVecN _ (midShiftU_size nike geom _ _ _ _ _ _ _ _ _ hUs)
    rw [hSh]
    exact midHdr_shift nike geom hvalid (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
        (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbKs nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike
        geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler
        nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
        x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector U) T (lt_of_lt_of_eq hmid hszw.symm) hszc.symm hfront hgeK hpath (by
        rw [RSOR.path_getElem! nike x.2.2.c.req.back _ (x.2.2.c.back : ℕ) hk]
        exact ite_eq_right (Nat.ne_of_lt hmid))
      hBw hB1c hnw hfillw hfillc hkfw hkfc hUs htgw htgc hT hgew
  · have hlast : (x.2.2.c.back : ℕ) + 1 = x.2.2.c.req.back.hops.length :=
      Nat.le_antisymm (Nat.succ_le_of_lt hk) (Nat.le_of_not_lt hmid)
    have hSh : (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)) = (lastShiftU geom (RSOR.filler nike geom (RSOR.path nike
        x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path
        nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
        (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
        (Util.Bytes.ofVector U)) := by
      unfold tailBackShift
      rw [ite_eq_right hmid]
      exact Util.Bytes.ofVector_toVecN _ (lastShiftU_size geom _ _ _ _ _ _ hUs)
    have hB1w : pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) 1 :=
      nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
          x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ) (by
        rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike x.2.2.c.req.back [.surbReply
            x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans (hlast.trans hszw.symm)]
        exact hBw)
    have hL := lastHdr_shift nike geom hvalid (tbKs nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbKs nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        x.2.2.o.2.1)
      (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
          x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
          (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U) (hlast.trans hszw.symm) hszc.symm hfront hgeK
          hpath hB1w hB1c
      hnw hfillw hfillc hkfc hUs htgw htgc (hgew _)
    rw [hSh]
    exact ⟨hL.1 _ _, hL.2 T hT⟩

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The header of the reply's first layer is that layer of the header function, when the
header builds. -/
theorem backHdrBytes_some (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (h : (nikeHdrTrace geom ks tag ge (RSOR.filler nike geom (RSOR.path nike q.back [.surbReply
      r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) (RSOR.path nike q.back
      [.surbReply r.2.2.2]).size).isSome) :
    backHdrBytes nike geom q r ks tag ge
      = layerHdr geom ks tag ge (RSOR.filler nike geom (RSOR.path nike q.back [.surbReply
        r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) 0 := by
  unfold backHdrBytes
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht]

/-- The first layer of a request around the reply block's header, with the honest backward
relay answering nothing to the header of the reply's layer `k`, both from the hops' functions. -/
def tbWorld (q : RSOR.Request nike geom) (o : (RSOR.Randomness nike geom)) (hb : 0 <
    q.back.hops.length) (k : ℕ)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) :
    Protocols.RSOR.World 𝒮 where
  onion := backOnionOfHdr nike cipher macS kdfS streamS geom q o hb (backHdrBytes nike geom q o ks
      tag ge)
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = backHdrFn nike geom q o ks tag ge k then pure none else pure out }

/-- The bytes under the relay's tag for the whole backward path, in the short forms. -/
theorem tailBackMS_mid {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x V
      = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector V)) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
          x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        (x.2.2.c.back : ℕ) :=
  rfl

/-- The bytes under the relay's tag for the path cut at the relay, in the short forms. -/
theorem tailBackMS_cut {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x V
      = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector V)) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take
          (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
        (x.2.2.c.back : ℕ) :=
  rfl

/-- The world of the request with the whole backward path, in the short forms. -/
theorem tailBackViewS_mid {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) x V u
      = tbWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o (Nat.zero_lt_of_lt (midReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).2.isLt) (x.2.2.c.back : ℕ)
        (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector V))
        (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
            Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x V))) (tbGe nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) x) :=
  rfl

/-- The world of the request with the path cut at the relay, in the short forms. -/
theorem tailBackViewS_cut {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) x V u
      = tbWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o (Nat.zero_lt_of_lt (cutReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).2.isLt) (x.2.2.c.back : ℕ)
        (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector V))
        (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
            Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x V))) (tbGe nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) x) :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **The two requests' worlds from a uniform keystream at the honest backward relay show the
same.** The world of the request with the whole backward path, at the relay's keystream with
its head shifted, has the bytes under the relay's tag and the view of the world of the request
with the path cut at the relay. -/
theorem tailBackView_shift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) (u u' : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hg : tailBackGood nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)
      ∧ tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS
          geom hvalid hmactag h16 x U) u
        = tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) x U u' := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hKPw : (x.2.2.c.back : ℕ) < (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size := lt_of_lt_of_eq hk (RSOR.path_size nike _ _).symm
  have hKPc : (x.2.2.c.back : ℕ) < (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]).size :=
    lt_of_lt_of_eq (Nat.lt_succ_self _) ((RSOR.path_size nike _ _).trans hlenc).symm
  have hZ : (KEMSphinx.zeroBytes macLength).size = macLength := KEMSphinx.zeroBytes_size _
  have hMS : tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x U) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U) := by
    rw [tailBackMS_mid, tailBackMS_cut]
    exact (hdrMsg_update_tag geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back
        : ℕ) (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag
        h16 x U))) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back :
        ℕ) hKPw
        (fun _ => KEMSphinx.zeroBytes macLength)).symm.trans
      ((tb_hdr_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U hg _ hZ).1.trans
          (hdrMsg_update_tag geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (tbTg nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
        (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
            (x.2.2.c.back : ℕ) hKPc (fun _ => KEMSphinx.zeroBytes macLength)))
  refine ⟨hMS, ?_⟩
  have hTAG : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U))).size = macLength := (Util.Bytes.size_ofVector _).trans hmactag
  obtain ⟨-, hL⟩ := tb_hdr_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U hg _ hTAG
  have hTrw : (nikeHdrTrace geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16
      x U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back
      [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.2.2.2]) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size).trans
        hg.1
  have hTrc : (nikeHdrTrace geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back +
        1)) [.surbReply x.2.2.o.2.2.2]).size).trans hg.2
  have hbm : 0 < (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1.back.hops.length := Nat.zero_lt_of_lt (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x.2.2.c).2.isLt
  have hbc : 0 < (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1.back.hops.length := Nat.zero_lt_of_lt (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x.2.2.c).2.isLt
  have hb0 : backHdrBytes nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x)
      = backHdrBytes nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
          x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) :=
    (backHdrBytes_some nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1 x.2.2.o _ _ _ hTrw).trans
      ((hL 0 (Nat.zero_le _)).trans (backHdrBytes_some nike geom (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o _ _ _ hTrc).symm)
  have hbk : backHdrFn nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      = backHdrFn nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
          x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) :=
    (backHdrFn_some nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1 x.2.2.o _ _ _ (x.2.2.c.back : ℕ) hTrw).trans
      ((congrArg (Util.Bytes.toVecN geom.headerLength) (hL (x.2.2.c.back : ℕ) (le_refl _))).trans
        (backHdrFn_some nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
            x.2.2.c).1 x.2.2.o _ _ _ (x.2.2.c.back : ℕ) hTrc).symm)
  have hemp : ∀ {α : Type} (l : List α), 0 < l.length → l.isEmpty = false := fun l h => by
    cases l with
    | nil => exact absurd h (Nat.lt_irrefl 0)
    | cons _ _ => rfl
  have hbd : ∀ hdr : ByteArray, bodyH nike geom (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x.2.2.c).1 x.2.2.o hbm hdr
      = bodyH nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).1
          x.2.2.o hbc hdr := fun hdr => by
    have h0 : ((cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1.back.hops[0]'hbc) = ((midReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16 x.2.2.c).1.back.hops[0]'hbm) := List.getElem_take
    unfold bodyH
    rw [hemp _ hbm, hemp _ hbc, h0]
    rfl
  have hon : ∀ hdr : ByteArray, backOnionOfHdr nike cipher macS kdfS streamS geom (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbm hdr
      = backOnionOfHdr nike cipher macS kdfS streamS geom (cutReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbc hdr := fun hdr =>
    congrArg (fun b : ByteArray =>
      (match RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (x.2.2.c.req.fwd.drop
          x.2.2.c.pos)
          [.recipient x.2.2.c.req.receiver]) x.2.2.o.1 b 0 with
        | .ok pkt => split geom pkt
        | .error _ => (default : Onion geom))) (hbd hdr)
  rw [tailBackViewS_mid, tailBackViewS_cut, hMS]
  unfold tbWorld
  exact congrArg₂ (fun (on : Onion geom) (ls : Vector UInt8 geom.headerLength) =>
    ({ onion := on
       patch := { proc := fun (h : Role) (o' : Onion geom) out =>
         if h = .back ∧ o'.1 = ls then pure none else pure out } } :
      Protocols.RSOR.World 𝒮))
    ((congrArg (backOnionOfHdr nike cipher macS kdfS streamS geom (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbm) hb0).trans (hon _)) hbk

set_option maxHeartbeats 8000000 in
/-- **The two requests' games from a uniform keystream at the honest backward relay are the
same run.** On the good draws, the game of the request with the whole backward path, at the
shifted keystream, is the game of the request with the path cut at the relay, whatever blocks
the two ciphers answer with: the relay refuses the one header it would answer, and replies to
nothing under it, the header being that of a hop in the middle of a path or of the end of a
reply's path. -/
theorem tailBackRun_shift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) (u v u' v' : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hg : tailBackGood nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x) :
    propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) names) A (tailBackMS nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16))
        (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) x (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
            U) u v
      = propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) names) A (tailBackMS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16))
        (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) x U u' v' := by
  obtain ⟨hMS, hV⟩ := tailBackView_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U
      u u' hg
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hkc : (x.2.2.c.back : ℕ) < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length :=
      lt_of_lt_of_eq (Nat.lt_succ_self _) hlenc.symm
  have hszw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size =
      x.2.2.c.req.back.hops.length := RSOR.path_size nike _ _
  have hszc : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size = (x.2.2.c.back : ℕ) + 1 := (RSOR.path_size nike _ _).trans hlenc
  have hKPc : (x.2.2.c.back : ℕ) < (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]).size := lt_of_lt_of_eq (Nat.lt_succ_self _) hszc.symm
  have hUs : (Util.Bytes.ofVector U).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)
      := Util.Bytes.size_ofVector _
  have hnw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size ≤ geom.nrHops :=
      le_of_eq_of_le hszw x.2.2.c.req.back.length_le
  have hnc : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size ≤ geom.nrHops :=
    le_of_eq_of_le hszc (le_trans (Nat.succ_le_of_lt hk) x.2.2.c.req.back.length_le)
  have hfillw : (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size) * geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hfillc : (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]).size) *
      geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hksA : ∀ k, ((Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U))) k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun k => by
    by_cases hkk : k = (x.2.2.c.back : ℕ)
    · rw [hkk, Function.update_self]
      exact Util.Bytes.size_ofVector _
    · rw [Function.update_of_ne hkk]
      exact streamS.keystream_size _ _ _
  have hksB : ∀ k, ((Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector U)) k).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength) :=
      fun k => by
    by_cases hkk : k = (x.2.2.c.back : ℕ)
    · rw [hkk, Function.update_self]
      exact hUs
    · rw [Function.update_of_ne hkk]
      exact streamS.keystream_size _ _ _
  have hTAG : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U))).size = macLength := (Util.Bytes.size_ofVector _).trans hmactag
  have htgA : ∀ m y, ((Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) m y).size = macLength := fun m y => by
    by_cases hkk : m = (x.2.2.c.back : ℕ)
    · rw [hkk, Function.update_self]
      exact hTAG
    · rw [Function.update_of_ne hkk]
      exact (Util.Bytes.size_ofVector _).trans hmactag
  have htgB : ∀ m y, ((Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) m y).size = macLength := fun m y => by
    by_cases hkk : m = (x.2.2.c.back : ℕ)
    · rw [hkk, Function.update_self]
      exact hTAG
    · rw [Function.update_of_ne hkk]
      exact (Util.Bytes.size_ofVector _).trans hmactag
  have hgew : ∀ k, ((tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans (Util.Bytes.size_ofVector _)
  have hgec : ∀ k, ((tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans (Util.Bytes.size_ofVector _)
  have hB1c : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ)
      (by
    rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
        [.surbReply x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans hszc.symm]
    exact hg.2)
  obtain ⟨FR, hFR⟩ := pathBuilds_fragment geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
      + 1)) [.surbReply x.2.2.o.2.2.2]) hB1c
  rw [show (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size - 1 = (x.2.2.c.back : ℕ) from (congrArg (· - 1) hszc).trans
      (Nat.add_sub_cancel _ _)] at hFR
  have hMsz : (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x U).size = (2 + nike.publicKeySize +
      geom.routingInfoLength) := by
    rw [tailBackMS_cut]
    exact hdrMsg_size_last nike geom (Function.update (tbKs nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (tbTg nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take
        (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
        hszc.symm hnnh (by omega)
      hrouting hnc hfillc hksB (hgec (x.2.2.c.back : ℕ)) FR hFR
  have hcut : Util.Bytes.ofVector (Util.Bytes.toVecN (2 + nike.publicKeySize +
      geom.routingInfoLength) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)) = (tailBackMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x U) :=
    Util.Bytes.ofVector_toVecN _ hMsz
  have hTagIndep : hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (x.2.2.c.back : ℕ) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U) := by
    rw [tailBackMS_cut]
    exact hdrMsg_update_tag geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back
        : ℕ) (Util.Bytes.ofVector U)) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take
        (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) hKPc _
  have hLCval : (layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (x.2.2.c.back : ℕ)) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U) ++ (Util.Bytes.ofVector
      (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U))) := by
    unfold layerHdr
    rw [Function.update_self, hTagIndep]
  have hcmdC : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2])[(x.2.2.c.back : ℕ)]!.commands = [RoutingCommand.surbReply x.2.2.o.2.2.2] := by
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ (x.2.2.c.back : ℕ) hkc]
    exact ite_eq_left hlenc.symm
  have hcmd0c : 0 < (x.2.2.c.back : ℕ) → (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2])[0]!.commands = [] := fun h0 => by
    rw [RSOR.path_getElem! nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ 0 (lt_of_lt_of_eq
        (Nat.succ_pos _) hlenc.symm)]
    exact ite_eq_right (Nat.ne_of_lt (lt_of_lt_of_eq (Nat.succ_lt_succ h0) hlenc.symm))
  have hsizeC : (layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (x.2.2.c.back : ℕ)).size = geom.headerLength :=
    layerHdr_size_end nike geom hvalid _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) (x.2.2.c.back : ℕ) (Or.inr rfl)
        hszc.symm hcmd0c hnc
      hfillc hksB htgB hgec hg.2
  have hTrc : (nikeHdrTrace geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back +
        1)) [.surbReply x.2.2.o.2.2.2]).size).trans hg.2
  have rK := backHdrFn_some nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) hTrc
  have hH : Util.Bytes.toVecN geom.headerLength ((tailBackMS nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U) ++
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U))))
      = backHdrFn nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
          x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) :=
    (congrArg (Util.Bytes.toVecN geom.headerLength) hLCval.symm).trans rK.symm
  have hLsh := (tb_hdr_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U hg
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U))) hTAG).2 (x.2.2.c.back : ℕ) (le_refl _)
  have hL0 : 0 < geom.payloadTagLength + geom.forwardPayloadLength :=
    lt_of_lt_of_le (by decide) h16
  have hEl : drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) x.2.2
      = drawElem nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) names) x.2.2 :=
    congrArg (fun ks : List HopKeys => groupElem nike (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names x.2.2) ks.toArray (x.2.2.c.back : ℕ))
      ((congrArg (fun hp : Array PathHop => RSOR.hopKeys nike kdfS (drawKey nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names x.2.2) hp (x.2.2.c.back : ℕ))
          (tbHops_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 x)).trans
        ((hopKeys_congr_pub nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (RSOR.path nike
            x.2.2.c.req.back []) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [])
            (x.2.2.c.back : ℕ) fun i hi => by
            have hiw : i < x.2.2.c.req.back.hops.length := lt_trans hi hk
            have hic : i < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length := lt_of_lt_of_eq
                (Nat.lt_succ_of_lt hi) hlenc.symm
            rw [RSOR.path_getElem! nike x.2.2.c.req.back [] i hiw, RSOR.path_getElem! nike
                (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [] i hic]
            exact congrArg (fun h : Protocols.RSOR.Hop Name (RSOR.Key nike) =>
              Util.Bytes.ofVector (nike.encodePublicKey h.key.1))
              (List.getElem_take (xs := x.2.2.c.req.back.hops)).symm).trans
          (congrArg (fun hp : Array PathHop => RSOR.hopKeys nike kdfS (drawKey nike cipher macS
              kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
              Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
              .back names x.2.2) hp (x.2.2.c.back : ℕ))
            (tbHops_cut nike cipher macS kdfS streamS geom hvalid hmactag h16 x)).symm))
  unfold propStrRun propStrTag
  rw [hMS, hV, hcut, hEl]
  refine congrArg (fun (impl : QueryImpl (Protocols.RSOR.oracleSpec 𝒮)
      (StateT (Protocols.RSOR.Log 𝒮) ProbComp)) => (simulateQ impl
    (A.guess x.2.2.st (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x U u').onion)).run' x.2.2.log) ?_
  refine withDec_eq_of_patch Role.back _ _ _ _ _ _ _ _ _ _ _ (fun o ho => ?_)
    (fun msg o ho => ?_)
  · have hc : Role.back = Role.back
        ∧ o.1 = backHdrFn nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
            x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
            (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac
            (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) := ⟨rfl, ho.trans hH⟩
    rw [tailBackViewS_cut]
    unfold tbWorld
    dsimp only
    exact (ite_pos_inst _ hc).trans (ite_pos_inst _ hc).symm
  · have hpass : ∀ X, (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x U u').patch.reply Role.back msg o X
      = X :=
      fun _ => rfl
    refine (hpass _).trans (Eq.trans ?_ (hpass _).symm)
    have hoC : Util.Bytes.ofVector o.1 = (layerHdr geom (Function.update (tbKs nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) x) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac
        (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take
        (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)) :=
      (congrArg Util.Bytes.ofVector (ho.trans
        (congrArg (Util.Bytes.toVecN geom.headerLength) hLCval.symm))).trans
        (Util.Bytes.ofVector_toVecN _ hsizeC)
    have hoM := hoC.trans hLsh.symm
    have h2 := replyOf_join_reply nike cipher geom (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) x U)) (Util.Bytes.ofVector U) (restKeys (propPayRest nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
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
        hvalid hmactag h16) c)) .back names x) default).1 default) ((fun y : (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) => if y = u' then tailBackPlainS nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x U else v') o.2) (Function.update (tbKs nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
        x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
        [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
          (x.2.2.c.back : ℕ) o hszc.symm hnnh (by omega) hrouting hnc hfillc hksB htgB (hgec
          (x.2.2.c.back : ℕ)) FR hFR
      x.2.2.o.2.2.2 hcmdC (by rw [Function.update_self]) (by rw [Function.update_self]) hoC msg
    have h1 : replyOf cipher geom msg (procD nike (Primitives.MAC.MAC.const (macS.mac
        (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)))
        (constStream (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid
            hmactag h16 x U))) geom (fun _ => .ok (restKeys (propPayRest nike cipher macS kdfS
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
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default).1 default)) (fun
            _ _ => ((fun y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) =>
            if y = u then tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x U) else v) o.2)) (join o)) = none :=
            by
      by_cases hmid : (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length
      · have hKj : (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16) x).toArray[(x.2.2.c.back : ℕ)]! = (restKeys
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
          hvalid hmactag h16) c)) .back names x) default).1 default) := by
          unfold tbK drawKeys
          exact toArray_getElem!_of_getElem? _ _ _ (hopKeysWith_getElem nike kdfS _ _ _ _ _
            (tailBackPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
                cipher macS kdfS streamS geom hvalid hmactag h16) x.2.2))
        have hblind : nikeBlind nike ((tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ))
            (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names x) default).1 default).blindingFactor = (tbGe nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            x) ((x.2.2.c.back : ℕ) + 1) := by
          rw [← hKj]
          rfl
        exact replyOf_layerHdr nike geom cipher msg (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) x U)) (Util.Bytes.ofVector (tailBackShift nike cipher
            macS kdfS streamS geom hvalid hmactag h16 x U)) (restKeys (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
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
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default).1 default) ((fun
            y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) => if y = u then
            tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x U) else v) o.2) (Function.update (tbKs nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector (tailBackShift nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x U))) (Function.update (tbTg nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac
            (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x)
          (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
              x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
              (x.2.2.c.back : ℕ) o (lt_of_lt_of_eq hmid hszw.symm) hnnh (by omega) hrouting hnw
              hfillw
          hksA htgA (hgew (x.2.2.c.back : ℕ)) (by
            rw [RSOR.path_getElem! nike x.2.2.c.req.back _ (x.2.2.c.back : ℕ) hk]
            exact ite_eq_right (Nat.ne_of_lt hmid))
          (nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
              x.2.2.o.2.2.2]) ((RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size -
              (x.2.2.c.back : ℕ)) (x.2.2.c.back : ℕ) (by
            rw [show (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size -
                (x.2.2.c.back : ℕ) + (x.2.2.c.back : ℕ) = (RSOR.path nike x.2.2.c.req.back
                [.surbReply x.2.2.o.2.2.2]).size from
              Nat.sub_add_cancel (le_of_lt (lt_of_lt_of_eq hk hszw.symm))]
            exact (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike x.2.2.c.req.back
                [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike x.2.2.c.req.back [.surbReply
                x.2.2.o.2.2.2]).size).trans hg.1))
          (by rw [Function.update_self]) (by rw [Function.update_self]) hblind hoM hL0
      · have hlast : (x.2.2.c.back : ℕ) + 1 = x.2.2.c.req.back.hops.length :=
          Nat.le_antisymm (Nat.succ_le_of_lt hk) (Nat.le_of_not_lt hmid)
        have hB1w : pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) 1
            :=
          nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
              x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ) (by
            rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike x.2.2.c.req.back [.surbReply
                x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans (hlast.trans hszw.symm)]
            exact hg.1)
        obtain ⟨FW, hFW⟩ := pathBuilds_fragment geom (RSOR.path nike x.2.2.c.req.back [.surbReply
            x.2.2.o.2.2.2]) hB1w
        rw [show (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size - 1 =
            (x.2.2.c.back : ℕ) from
          (congrArg (· - 1) (hszw.trans hlast.symm)).trans (Nat.add_sub_cancel _ _)] at hFW
        exact replyOf_join_reply nike cipher geom (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) x U)) (Util.Bytes.ofVector (tailBackShift nike cipher
            macS kdfS streamS geom hvalid hmactag h16 x U)) (restKeys (propPayRest nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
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
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names x) default).1 default) ((fun
            y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) => if y = u then
            tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS
            kdfS streamS geom hvalid hmactag h16 x U) else v) o.2) (Function.update (tbKs nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector (tailBackShift nike
            cipher macS kdfS streamS geom hvalid hmactag h16 x U))) (Function.update (tbTg nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac
            (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back
            [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) o
              (hlast.trans hszw.symm) hnnh (by omega) hrouting hnw hfillw hksA htgA
          (hgew (x.2.2.c.back : ℕ)) FW hFW x.2.2.o.2.2.2 (by
            rw [RSOR.path_getElem! nike x.2.2.c.req.back _ (x.2.2.c.back : ℕ) hk]
            exact ite_eq_left hlast)
          (by rw [Function.update_self]) (by rw [Function.update_self]) hoM msg
    exact h1.trans h2.symm

/-! ### The draws, and the second half -/

/-- **The shifted keystream of a uniform keystream is uniform.** -/
theorem evalDistEq_tailBackShift {δ : Type} {names : Role → Name} {A : (Protocols.RSOR.tailPair
    (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
    cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
    hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS
    streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (G : (KEMSphinx.Keystream geom) → ProbComp δ) :
    ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => G (tailBackShift nike cipher macS kdfS streamS geom
        hvalid hmactag h16 x U)) =ᵈ ($ᵗ (KEMSphinx.Keystream geom) >>= G) := by
  by_cases hmid : (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length
  · have h : ∀ U : (KEMSphinx.Keystream geom), tailBackShift nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x U = Util.Bytes.toVecN _
        (midShiftU nike geom (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
            nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
            nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
              x.2.2.o.2.1)
          (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
            [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
          (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
              (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector U)) := fun U => by
      unfold tailBackShift
      rw [ite_eq_left hmid]
    simp only [h]
    unfold midShiftU
    exact evalDistEq_headMask (Nat.sub_le _ _) (fun t => xorBytes _ (hopContent nike geom
      (Function.update _ _ (KEMSphinx.zeroBytes _ ++ t)) _ _ _ _ _)) G
  · have h : ∀ U : (KEMSphinx.Keystream geom), tailBackShift nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x U = Util.Bytes.toVecN _
        (lastShiftU geom
          (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
              x.2.2.o.2.1)
          (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
            [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
          (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
          (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
              (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector U)) := fun U => by
      unfold tailBackShift
      rw [ite_eq_right hmid]
    simp only [h]
    unfold lastShiftU
    exact evalDistEq_headMask (Nat.sub_le _ _) (fun _ => _) G

/-- The draws of the two requests' games played from a uniform keystream at the honest
backward relay. -/
def tailBackFinalDraw (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    ProbComp ((PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (RSOR.Randomness nike geom) A × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength)) × (Vector UInt8 (geom.payloadTagLength
        + geom.forwardPayloadLength))) × (KEMSphinx.Keystream geom)) := do
  let z ← (propZ nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names A ($ᵗ (RSOR.Randomness nike geom)))
  let U ← $ᵗ (KEMSphinx.Keystream geom)
  return (z, U)

set_option maxHeartbeats 4000000 in
/-- The game of the request with the whole backward path, from a uniform keystream, on the
common draws and at the shifted keystream. -/
theorem tailBackIdeal_mid (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A (propStrRun nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16))))) =ᵈ tailBackFinalDraw nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names A >>= fun ω =>
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) names) A (tailBackMS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16))) ω.1.1 (tailBackShift nike cipher macS kdfS streamS geom hvalid
          hmactag h16 ω.1.1 ω.2) ω.1.2.1 ω.1.2.2 := by
  refine (propIdeal_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .back
      names A _ _).trans ?_
  unfold tailBackFinalDraw
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_right _ fun z =>
    (evalDistEq_tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 z.1 fun U =>
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
        A (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16))) z.1 U z.2.1 z.2.2).symm


set_option maxHeartbeats 4000000 in
/-- The game of the request with the path cut at the relay, from a uniform keystream, on the
common draws. -/
theorem tailBackIdeal_cut (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A (propStrRun nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16))))) =ᵈ tailBackFinalDraw nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names A >>= fun ω =>
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) names) A (tailBackMS nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16))) ω.1.1 ω.2 ω.1.2.1 ω.1.2.2 := by
  refine (propIdeal_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .back
      names A _ _).trans ?_
  unfold tailBackFinalDraw
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.rfl


set_option maxHeartbeats 4000000 in
/-- **The two requests with the honest backward relay's layer uniform.** The two games played
from a uniform keystream at the relay differ by at most the chance of a draw on which a reply
header does not build. -/
theorem tailBack_uniform_le (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A (propStrRun nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
        (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A (propStrRun nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) names) A (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal|
      ≤ (Pr{let ω ← (tailBackFinalDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 names
          A)}[¬ tailBackGood nike cipher macS kdfS streamS geom hvalid hmactag h16 ω.1.1]).toReal :=
          by
  have eM := tailBackIdeal_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  have eC := tailBackIdeal_cut nike cipher macS kdfS streamS geom hvalid hmactag h16 names A
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
    (eC.prEvent_eq (fun b => b = true)) (eM.prEvent_eq (fun b => b = true))) ?_
  exact KEMSphinx.abs_prEvent_bind_sub_le_bad (tailBackFinalDraw nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names A)
    (fun ω => (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) A
        (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16))) ω.1.1 ω.2 ω.1.2.1 ω.1.2.2)
    (fun ω => (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) A
        (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
        (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16))) ω.1.1 (tailBackShift nike cipher macS kdfS
        streamS geom hvalid hmactag h16 ω.1.1 ω.2) ω.1.2.1 ω.1.2.2)
    (fun ω => ¬ tailBackGood nike cipher macS kdfS streamS geom hvalid hmactag h16 ω.1.1)
    (fun ω hω => (tailBackRun_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 ω.1.1 ω.2
        ω.1.2.1 ω.1.2.2 ω.1.2.1 ω.1.2.2
      (Classical.not_not.mp hω)).symm)

set_option maxHeartbeats 4000000 in
/-- **The second half of STI↔ for NIKE Sphinx.** The world in the middle and world 1 are told
apart with at most, for each of the two requests (the whole backward path, and the path cut at
its honest relay): the chance that the reply's packet does not build, the key game advantage,
a MAC forgery and the chance that the bytes under the relay's tag do not have a header's
length, the chance of a draw on which the payload game is not exact and a one-query advantage
against the payload cipher, the advantage against the keystream generator; and then the
chance of a draw on which a reply header does not build. -/
theorem tailSecond_le (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom))
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) A))}[tailBackBad nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[tailBackBad nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom))
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ (tailBackM nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) x).size = (2 + nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
            hvalid hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom))
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal
        + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ (tailBackM nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) x).size = (2 + nike.publicKeySize + geom.routingInfoLength)]).toReal
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ tailBackGoodP nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) A)
            (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv true)}[b =
            true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) A)
            (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b =
            true]).toReal|
        + (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ tailBackGoodP nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) z.2]).toReal
        + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) A)
            (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv true)}[b =
            true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
            streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
            (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) A)
            (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b =
            true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16)))))}[b = true]).toReal|
        + |(Pr{let b ← (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom)
            (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
            (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c))
            .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16)) (tailBackPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackViewS nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
            geom hvalid hmactag h16)))))}[b = true]).toReal|
        + (Pr{let ω ← (tailBackFinalDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
            names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ tailBackGood nike cipher macS kdfS
            streamS geom hvalid hmactag h16 ω.1.1]).toReal := by
  refine (tailSecond_advantage_eq nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).le.trans ?_
  exact (tailBack_le_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 names _).trans
    (add_le_add le_rfl (tailBack_uniform_le nike cipher macS kdfS streamS geom hvalid hmactag h16
        names _))

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
