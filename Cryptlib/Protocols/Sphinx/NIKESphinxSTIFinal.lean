/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTIStep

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

The two halves joined: the honest relay on the backward path (`tailSecond_le`), and the relay
before the shown layer, one step of a hybrid for each honest role (`tailFront_step_le`). -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- **The cost of the honest relay on the backward path**: the bound of `tailSecond_le`. -/
noncomputable def tailBackCost (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS
    kdfS streamS geom hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
    true)).Adversary) : ℝ :=
  (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A))}[tailBackBad nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
      D]).toReal + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A))}[tailBackBad nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
      D]).toReal + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A)) + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A)) + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
      (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal + (Pr{let x ← (macDraw nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom))
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A))}[¬ (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
      nike.publicKeySize + geom.routingInfoLength)]).toReal + (Pr{let b ← (Primitives.MAC.forgeExp
      macS (macForge nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
      (tailBackViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16))))}[b = true]).toReal + (Pr{let x ← (macDraw nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom))
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A))}[¬ (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
      (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x).size = (2 +
      nike.publicKeySize + geom.routingInfoLength)]).toReal + (Pr{let z ← (propPayDraw nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom))
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A))}[¬ tailBackGoodP nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) z.2]).toReal + |(Pr{let b ←
      (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
      (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest
      𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv true)}[b = true]).toReal -
      (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names) _ ($ᵗ
      (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest
      𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS geom hvalid hmactag h16
      (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlain nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv false)}[b = true]).toReal| +
      (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A))}[¬ tailBackGoodP nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) z.2]).toReal + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
      (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv
      true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
      (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) names) _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A) (tailBackM nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))
      (tailBackPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) (tailBackViewE nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16))).adv
      false)}[b = true]).toReal| + |(Pr{let b ← (PRGScheme.prgRealExperiment
      (KEMSphinx.keystreamPRG streamS geom) (propStreamAdv nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
      (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal| + |(Pr{let b ←
      (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom) (propStreamAdv nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom))
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A) (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal - (Pr{let b ←
      (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) (Protocols.RSOR.tailPair.cast
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c) A) (propStrRun nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) names)
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16)) (tailBackPlainS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16)) (tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16)))))}[b = true]).toReal| + (Pr{let ω ←
      (tailBackFinalDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) A))}[¬ tailBackGood nike cipher macS kdfS streamS geom hvalid hmactag h16
      ω.1.1]).toReal

/-- **The cost of one step of the hybrid** for the relay before the shown layer: the bound of
`tailFront_step_le`. -/
noncomputable def tailStepCost (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) : ℝ :=
  (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A)}[tailFrontBad nike cipher macS kdfS streamS geom
      hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) D]).toReal + (Pr{let D ← (propDrawOf nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom)
      A)}[tailFrontBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn D]).toReal +
      keyAdvantage cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r
      => dn r || r == ρ) names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A) + keyAdvantage
      cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) _ (tailFrontDraw nike geom) (tailFrontView nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dn names) A) + (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom) A (tailFrontM nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontViewT nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn ρ dn)))}[b = true]).toReal + (Pr{let x ← (macDraw
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ :
      (Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => True) x]).toReal +
      (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r
      => dn r || r == ρ) names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewT nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))))}[b =
      true]).toReal + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ : (Rest × PropDraw nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => True) x]).toReal +
      (Pr{let z ← (propPayDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ : (PropPayX nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => True) z.2]).toReal +
      |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _ (propPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dn) (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ dn) (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)).adv
      true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
      (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) _ (tailFrontDraw nike geom) A (tailFrontM nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlain nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontViewE nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dn)).adv false)}[b = true]).toReal| + (Pr{let z ← (propPayDraw
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)}[¬ (fun _ :
      (PropPayX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
      nike geom)) A) => True) z.2]).toReal + |(Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp
      cipher _ (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r
      => dn r || r == ρ) names) _ (tailFrontDraw nike geom) A (tailFrontM nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlain nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewE
      nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))).adv
      true)}[b = true]).toReal - (Pr{let b ← (Primitives.WideBlockCipher.oneQueryExp cipher _
      (propPay nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) _ (tailFrontDraw nike
      geom) A (tailFrontM nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r
      || r == ρ)) (tailFrontPlain nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r
      => dn r || r == ρ)) (tailFrontViewE nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ (fun r => dn r || r == ρ))).adv false)}[b = true]).toReal| + |(Pr{let b ←
      (PRGScheme.prgRealExperiment (KEMSphinx.keystreamPRG streamS geom) (propStreamAdv nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A (tailFrontMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
      (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r ||
      r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
      dn r || r == ρ)))))}[b = true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment
      (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ) names) A (tailFrontMS nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))
      (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r ||
      r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r =>
      dn r || r == ρ)))))}[b = true]).toReal| + |(Pr{let b ← (PRGScheme.prgRealExperiment
      (KEMSphinx.keystreamPRG streamS geom) (propStreamAdv nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
      (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
      (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn))))}[b =
      true]).toReal - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ dn))))}[b = true]).toReal| + (dropAdvantage kdfS (tailFrontDropAdv nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ names A) + (Pr{let D ← (propDrawOf nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A)}[tailFrontMidBad nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ D]).toReal)

/-- **The cost of the relay before the shown layer**: a step of the hybrid for each honest
role. -/
noncomputable def tailHalfCost (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world
        c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
        tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).Adversary) : ℝ :=
  tailStepCost nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay) .back
      names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)
    + tailStepCost nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) .relay
        names (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun ρ => ρ == .relay) c) A)

/-- **STI↔ for NIKE Sphinx.** The adversary tells the layer of its onion that leaves an honest
relay from the first layer of an onion over the rest of the forward path and the backward path
up to its honest relay with at most the cost of the two halves: the honest relay on the
backward path, and the relay before the shown layer. Each cost is a sum of advantages against
the primitives (the key game on the Diffie-Hellman assumption, MAC forgery, the payload
cipher, the keystream generator, the game of a fresh start after a relay) and of chances of
draws on which a packet or a header does not build. -/
theorem tailIndistinguishable_le (names : Role → Name)
    (A : (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).Adversary) :
    ((Protocols.RSOR.tailIndistinguishable (S := 𝒮)).advantage names A).toReal
      ≤ tailBackCost nike cipher macS kdfS streamS geom hvalid hmactag h16 names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)
          (Protocols.RSOR.tailPair.ofTail A))
        + tailHalfCost nike cipher macS kdfS streamS geom hvalid hmactag h16 names
            (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
            𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
            hmactag h16 c)
          (Protocols.RSOR.tailPair.ofTail A)) :=
  (tailIndistinguishable_le_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 names A).trans
    (add_le_add (tailSecond_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names _)
      ((tailFirst_le_steps nike cipher macS kdfS streamS geom hvalid hmactag h16 names _).trans
        (add_le_add (tailFront_step_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ
            => ρ == .relay) .back names _)
          (tailFront_step_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false)
              .relay names _))))

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
