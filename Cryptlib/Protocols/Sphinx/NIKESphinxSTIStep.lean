/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTIFront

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

/-! # STI↔ for NIKE Sphinx: a step of the hybrid from a uniform keystream

What is left of a step of the hybrid once the relay before the shown layer has a uniform
keystream: the layer after the relay against the first layer of an onion over the rest of the
path. The relay's blinding seed is uniform, so what lies after the relay starts afresh
(`dropGame`), and the keystream's tail with the filler is the filler of the rest of the
path. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- **The world a hybrid shows where the relay still waits, from what lies after the relay.**
The layer after the relay, from the hops' functions: those up to the relay from the hops' keys
with the relay's keystream `U`, those after it from `tail`, the element that reaches the hop
after the relay and the keys of the hops from there on. -/
noncomputable def tailFrontWT (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (r : RSOR.Randomness nike geom)
    (U : KEMSphinx.Keystream geom)
    (tail : ByteArray × List HopKeys) : Protocols.RSOR.World 𝒮 where
  onion := layerFn nike macS kdfS streamS geom D.c.req r
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U))
      (keysKs geom streamS tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS
        tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
        tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike tail.1
        tail.2.toArray))
    ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1)
  patch := (Protocols.RSOR.tailWorld (S := 𝒮) D.c.req r D.c.pos D.c.back).patch

set_option maxHeartbeats 4000000 in
/-- **With what lies after the relay on the sender's own secret, that is the hybrid's world.**
Where the relay `ρ` still waits for its step, the world the hybrid shows in its game from a
uniform keystream is `tailFrontWT` on the tail of the forward path after the relay, from the
sender's secret through the relay's blinding seed. -/
theorem tailFrontWT_real (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (km seed : Vector
    UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A))
    (U : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ D.c) :
    tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed, D) :
        (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) U u
      = tailFrontWT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D D.o.1 U (tailOf
          nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed) := by
  obtain ⟨k, hk, -⟩ := hon.1
  have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
  have hpos1 : D.c.pos.val - 1 = k :=
    (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
  have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
    unfold tailFrontPlace
    rw [ite_pos_inst _ hon, hpos1]
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length := RSOR.path_size nike _ _
  have hposlt : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D).size := tailFrontPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      dn D
  have hj1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 < (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size := by
    rw [hJ, hszF]
    exact hk1
  have hjk : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) < (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).length := by
    rw [hopKeysWith_length]
    exact hposlt
  have hT2 : (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2 = (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).drop ((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) :=
    congrArg Prod.snd (tailOf_hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) seed (restKeys (((default, default, default), seed) : Rest) default) hposlt
        rfl)
  have hts := tail_splice nike macS kdfS streamS geom (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed (restKeys (((default, default, default), seed) : Rest) default) (restKeys
      (((default, default, default), default) : Rest) default) rfl hposlt
    (Util.Bytes.ofVector U) (fun b => b) (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) rfl
  have e1 := nextOfStream_eq_layerFn nike cipher macS kdfS streamS geom D.c.req D.o.1
      (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Util.Bytes.ofVector U) hvalid hmactag hj1
    hjk (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _)
  have e2 : layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U))
        (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray)
        (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1)
      = layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U))
        (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray)) (spliceAt
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray))
            (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) :=
    layerFn_succ_congr nike macS kdfS streamS geom D.c.req D.o.1 _ _ _ _ _ _ (drawPos nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) hj1
      (fun i hi => by
        rw [spliceAt_gt _ _ _ i hi, hT2]
        funext m
        unfold keysTag
        rw [toArray_drop_getElem!, Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)])
      (fun i hi => by
        rw [spliceAt_gt _ _ _ i hi, hT2]
        funext m
        unfold keysEnc
        rw [toArray_drop_getElem!, Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)])
  have e3 : layerFn nike macS kdfS streamS geom D.c.req D.o.1 (spliceAt (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).1 (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1)
      = layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U))
        (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray)) (spliceAt
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray))
            (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) := by
    rw [hts.1, hts.2.2]
  have e0 : nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
      (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size) (D.c.pos.val - 1)
      (Util.Bytes.ofVector U)
      = nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
          (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U) := by
    rw [hpos1, hJ]
  unfold tailFrontViewS tailFrontViewU tailFrontWT
  rw [ite_pos_inst _ hon]
  exact congrArg (fun on : Onion geom => ({ onion := on, patch := (Protocols.RSOR.tailWorld (S :=
      𝒮) D.c.req D.o.1 D.c.pos D.c.back).patch } :
    Protocols.RSOR.World 𝒮)) (e0.trans (e1.trans (e2.trans e3.symm)))

open Classical in
/-- **The world a hybrid shows, from what lies after the relay**: `tailFrontWT` where the relay
`ρ` still waits for its step, and the hybrid's world elsewhere, which reads no keys of that
relay. -/
noncomputable def tailFrontPostW (dn : Role → Bool) (ρ : Role) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (U :
        (KEMSphinx.Keystream geom)) (tail : ByteArray × List HopKeys) :
    Protocols.RSOR.World 𝒮 :=
  if tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c then tailFrontWT
      nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D D.o.1 U tail else (tailHybWorld
          nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn D.c D.o.1 D.o.2)

/-- **The adversary on `dropGame` that a step of the hybrid gives.** It draws what the game
from a uniform keystream draws besides the relay's blinding seed, names the secret of the
forward path, the path and the relay's place, and plays the game on the world shown from what
it is given. -/
noncomputable def tailFrontDropAdv (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) : BlindAdversary nike where
  St := (KEMSphinx.Keystream geom) × Vector UInt8 32 × (PropDraw nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)
  pre := do
    let U ← $ᵗ (KEMSphinx.Keystream geom)
    let km ← $ᵗ (Vector UInt8 32)
    let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)
    return (((drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D), (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D), (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)), (U, km, D))
  post := fun s tail => tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      s.2.1 s.2.2 (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ s.2.2
      s.1
    tail)

set_option maxHeartbeats 4000000 in
/-- **The hybrid's game from a uniform keystream is the game's side with the sender's own
secret.** -/
theorem tailFrontIdeal_evalDistEq_drop (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) A
            (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)))
      =ᵈ dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
          names A) false := by
  have hL : PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _
        (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn)))
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km =>
        $ᵗ (Vector UInt8 32) >>= fun seed => (propDrawOf nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>=
            fun D =>
        $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun u => $ᵗ
            (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun v =>
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn)) ((km, seed, D) : (PropStrX nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A)) U u v) := by
    unfold PRGScheme.prgIdealExperiment propStreamAdv
    rfl
  have hR : dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ names A) false
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km => (propDrawOf
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= fun
          D =>
        $ᵗ (Vector UInt8 32) >>= fun seed => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun _ =>
        tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
            (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed))) := by
    unfold dropGame tailFrontDropAdv
    simp only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  rw [hL, hR]
  refine EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun D => EvalDistEq.bind_right _ fun seed => ?_
  have hW : ∀ u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)),
      tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed, D) :
      (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
      nike geom)) A)) U u
      = tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed) := fun u => by
    unfold tailFrontPostW
    by_cases hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c
    · rw [ite_pos_inst _ hon]
      exact tailFrontWT_real nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km seed D U
          u hon
    · rw [ite_neg_inst _ hon]
      unfold tailFrontViewS tailFrontViewU
      exact ite_neg_inst _ hon
  have hrun : ∀ u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)),
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ dn)) ((km, seed, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) U u v
      = tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
          (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf
          nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed)) := fun u v =>
    (tailFrontRun_world nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed,
        D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) U u v).trans
      (congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D) (hW
          u))
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v =>
    Eq.mpr (congrArg (· =ᵈ _) (hrun u v)) EvalDistEq.rfl) ?_
  exact ((OracleComp.EvalDistEq.bind_const _ _).trans
    (OracleComp.EvalDistEq.bind_const _ _)).trans (OracleComp.EvalDistEq.bind_const _ _).symm

/-! ## A fresh start after the relay: the first layer over the rest of the path -/

/-- The payload's encryptions by the last hops read those hops' functions only, wherever they
are counted from. -/
theorem encTrace_shift (enc enc' : ℕ → ByteArray → ByteArray) (n n' : ℕ) (init : ByteArray)
    (m : ℕ) (h : ∀ i < m, enc (n - 1 - i) = enc' (n' - 1 - i)) :
    encTrace enc n init m = encTrace enc' n' init m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [encTrace_succ, encTrace_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h m (Nat.lt_succ_self m)]

/-- **The keys of the hops after the relay, from a fresh secret**, are the keys of the route
from the shown position on. -/
theorem tailFrontTail_keys (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (k : ℕ) (hp : D.c.pos.val = k + 1)
    (hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k))
    (c' : nike.PrivateKey) (last : List RoutingCommand) :
    (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2
      = RSOR.hopKeys nike kdfS c' (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last)
        (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last).size := by
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hH : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) = (RSOR.path nike D.c.req.fwd []).modify k (fun h : PathHop =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) }) := by
    unfold drawHops
    beta_reduce
    rw [hpl]
  have hS : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D).size = D.c.req.fwd.hops.length := by
    rw [hH, Array.size_modify]
    exact RSOR.path_size nike _ _
  have hl : (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last).size = D.c.req.fwd.hops.length - (k +
      1) := by
    refine (RSOR.path_size nike (D.c.req.fwd.drop D.c.pos) last).trans ?_
    show (D.c.req.fwd.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hp]
  unfold freshTail
  rw [hJ, hS, hl]
  refine hopKeys_congr_pub nike kdfS c' _ _ _ fun i hi => ?_
  have hi' : k + 1 + i < D.c.req.fwd.hops.length := Nat.add_lt_of_lt_sub' hi
  rw [hH, hp]
  have hx := path_modify_extract nike geom D.c.req.fwd [] k i (fun h : PathHop =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) }) hi'
  exact (congrArg (·.publicKey) hx).trans
    ((congrArg (·.publicKey) (RSOR.path_getElem! nike D.c.req.fwd [] (k + 1 + i) hi')).trans
      ((congrArg (·.publicKey)
          (RSOR.path_getElem! nike D.c.req.fwd last (k + 1 + i) hi')).symm.trans
        (congrArg (·.publicKey)
          (path_drop_getElem! nike geom D.c.req.fwd last (k + 1) i hi')).symm))

set_option maxHeartbeats 8000000 in
/-- **With a fresh start after the relay, the shown layer is the first layer of an onion over
the rest of the path.** Where the relay `ρ` still waits for its step, `tailFrontWT` on a fresh
secret's tail is the world in the middle with that secret, when the middle world's onion
builds and its filler is the forward path's filler followed by the front of the padding. -/
theorem tailFrontWT_fresh (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (r : RSOR.Randomness nike geom) (U : KEMSphinx.Keystream geom)
    (dm : RSOR.Draw nike geom) (hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag
        h16 dn ρ D.c)
    (hB1 : pathBuilds geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]) 1) (pkt :
        ByteArray)
    (hpkt : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]) dm (RSOR.body nike macS kdfS streamS geom D.c.req
        r) 0 = .ok pkt)
    (hfil : RSOR.filler nike geom (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]) dm
      = (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]) r.1)
          ++ frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1)) :
    tailFrontWT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D r U (freshTail nike
        kdfS
        (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)) = tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 D.c
        r dm := by
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨k, hk, -⟩ := hon.1
  have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
  have hpos1 : D.c.pos.val - 1 = k :=
    (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
  have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
    unfold tailFrontPlace
    rw [ite_pos_inst _ hon, hpos1]
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hJk1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt (congrArg (· + 1) hJ) hk1
  have hJpos : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 = D.c.pos.val := (congrArg (· + 1) hJ).trans hk
  have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length := RSOR.path_size nike _ _
  have hlP : (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length - ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) := by
    refine (RSOR.path_size nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).trans ?_
    show (D.c.req.fwd.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hJpos]
  have hKT : (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2 = (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike
      (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]).size) := tailFrontTail_keys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ D k hk.symm hpl (RSOR.clientKey nike geom dm)
      [.recipient D.c.req.receiver]
  have hp0 := layer_zero_pktFn nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) dm (RSOR.body nike macS kdfS streamS geom D.c.req
      r) pkt hpkt
    (RSOR.path_keys nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
  unfold nikePktFn at hp0
  by_cases hb : (RSOR.body nike macS kdfS streamS geom D.c.req r).size =
      geom.forwardPayloadLength
  swap
  · rw [ite_eq_right hb] at hp0
    cases hp0
  rw [ite_eq_left hb] at hp0
  obtain ⟨s, hs, hpk⟩ := Option.map_eq_some_iff.mp hp0
  have hposP : 0 < (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size
      := by
    rw [hlP]
    exact Nat.sub_pos_of_lt hJk1
  have hz := layerHdr_zero geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
      geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
      nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
    (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom
        dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
        nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.filler
        nike geom (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm)
        (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) s hposP hs
  have hpk' : pkt = layerHdr geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
      geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
      nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
        (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
            geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
            (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
            D.c.req.receiver]).size).toArray) (RSOR.filler nike geom (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm) (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) 0
      ++ encTrace (keysEnc cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path
          nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size ((⟨Array.replicate
          geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS geom D.c.req
          r)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size :=
          by
    rw [← hz]
    exact hpk.symm
  have hT : (nikeHdrTrace geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
      D.c.req.receiver]) r.1) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver])
      (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size).trans
      (pathBuilds_route nike geom D.c.req.fwd _ hB1 _)
  have hLF := layerFn_eq nike macS kdfS streamS geom D.c.req r (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray))
    ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) hb hT
  have hfill : (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver])
      r.1).size = (geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength := by
    rw [filler_size nike geom hrouting, hszF]
  have hkf : ∀ m, ((Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) m).size =
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun m => by
    by_cases hm : m = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)
    · rw [hm, Function.update_self]
      exact Util.Bytes.size_ofVector _
    · rw [Function.update_of_ne hm]
      exact streamS.keystream_size _ _ _
  have hH := layerHdr_spliceAt_route nike geom D.c.req.fwd [.recipient D.c.req.receiver]
      (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)
    (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) r.1) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)
    (le_of_lt hJk1) hnnh (by omega) hrouting hfill hkf
    (fun m => streamS.keystream_size _ _ _)
    (fun i m => (Util.Bytes.size_ofVector _).trans hmactag)
    (fun i m => (Util.Bytes.size_ofVector _).trans hmactag) 0 hJk1
  rw [hJpos] at hH
  have hH' : layerHdr geom (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) ((RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
      D.c.req.receiver]) r.1) ++ frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]) 0
      = layerHdr geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
          (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd
          [.recipient D.c.req.receiver]) r.1) (RSOR.path nike D.c.req.fwd [.recipient
          D.c.req.receiver]) ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) :=
    hH.trans (congrArg (layerHdr geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
        streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) r.1) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]))
        hJpos.symm)
  have hgg : (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) = groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS
      (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]).size).toArray := by
    rw [hKT]
    funext i
    exact (groupElem_eq_blindElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS
        (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]).size).toArray i).symm
  have hdrR : layerHdr geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom
      dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
      (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
        (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
            geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
            (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
            D.c.req.receiver]).size).toArray) (RSOR.filler nike geom (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm) (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) 0
      = layerHdr geom (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).2.toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike
          geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray) ((RSOR.filler nike geom (RSOR.path nike D.c.req.fwd
          [.recipient D.c.req.receiver]) r.1) ++ frontPad geom (spliceAt (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1)) (RSOR.path nike (D.c.req.fwd.drop
          D.c.pos) [.recipient D.c.req.receiver]) 0 := by
    rw [hfil, ← hgg, hKT]
  have har : ∀ (n j i : ℕ), i < n - (j + 1) →
      j < n - 1 - i ∧ n - 1 - i - (j + 1) = n - (j + 1) - 1 - i := by
    intro n j i h
    omega
  have hEnc : encTrace (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size
      ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS
      geom D.c.req r)) ((RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size -
      ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1))
      = encTrace (keysEnc cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path
          nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size ((⟨Array.replicate
          geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS geom D.c.req
          r)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size :=
          by
    rw [show (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size - ((drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) = (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]).size from by rw [hszF, hlP]]
    refine encTrace_shift _ _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, h2⟩ := har D.c.req.fwd.hops.length (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) i (lt_of_lt_of_eq hi hlP)
    rw [hszF, spliceAt_gt _ _ _ _ h1, h2, hKT, ← hlP]
  have hfinal := hLF.trans (congrArg (split geom)
    ((congrArg₂ (· ++ ·) (hH'.symm.trans hdrR.symm) hEnc).trans hpk'.symm))
  unfold tailFrontWT tailMidWorld
  refine congrArg (fun on : Onion geom => ({ onion := on, patch := (Protocols.RSOR.tailWorld (S :=
      𝒮) D.c.req r D.c.pos D.c.back).patch } :
    Protocols.RSOR.World 𝒮)) ?_
  rw [hpkt]
  exact hfinal

/-! ## The keystream's tail and the middle of a filler draw, exchanged -/

/-- **The middle of one string and the tail of another, exchanged under a mask.** Of a string
of `n` bytes and one of `N`: the first keeps its bytes but those from `a` to `a + b`, which
become the last `b` bytes of the second under the mask; the second keeps its bytes but the
last `b`, which become those bytes of the first under the mask. -/
def swapMid (n N a b : ℕ) (M : ByteArray) (p : Vector UInt8 n × Vector UInt8 N) :
    Vector UInt8 n × Vector UInt8 N :=
  (Util.Bytes.toVecN n ((Util.Bytes.ofVector p.1).extract 0 a
      ++ xorBytes ((Util.Bytes.ofVector p.2).extract (N - b) N) M
      ++ (Util.Bytes.ofVector p.1).extract (a + b) n),
    Util.Bytes.toVecN N ((Util.Bytes.ofVector p.2).extract 0 (N - b)
      ++ xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M))

/-- The three parts of a string. -/
theorem extract_three (A B C : ByteArray) (a b c : ℕ) (hA : A.size = a) (hB : B.size = b)
    (hC : C.size = c) :
    (A ++ B ++ C).extract 0 a = A ∧ (A ++ B ++ C).extract a (a + b) = B
      ∧ (A ++ B ++ C).extract (a + b) (a + b + c) = C := by
  subst hA hB hC
  refine ⟨?_, ?_, ?_⟩
  · rw [Util.Bytes.extract_append_of_le _ _ (by
      rw [ByteArray.size_append]
      omega)]
    exact Util.Bytes.extract_append_left A B
  · rw [Util.Bytes.extract_append_of_le _ _ (by rw [ByteArray.size_append])]
    exact Util.Bytes.extract_append_right A B
  · have h := Util.Bytes.extract_append_right (A ++ B) C
    rw [ByteArray.size_append] at h
    exact h

/-- The first string of the exchange, as bytes. -/
theorem swapMid_fst (n N a b : ℕ) (M : ByteArray) (hab : a + b ≤ n) (hb : b ≤ N)
    (p : Vector UInt8 n × Vector UInt8 N) :
    Util.Bytes.ofVector (swapMid n N a b M p).1
      = (Util.Bytes.ofVector p.1).extract 0 a
        ++ xorBytes ((Util.Bytes.ofVector p.2).extract (N - b) N) M
        ++ (Util.Bytes.ofVector p.1).extract (a + b) n := by
  refine Util.Bytes.ofVector_toVecN _ ?_
  rw [ByteArray.size_append, ByteArray.size_append, Common.size_xorBytes, ByteArray.size_extract,
    ByteArray.size_extract, ByteArray.size_extract, Util.Bytes.size_ofVector,
    Util.Bytes.size_ofVector]
  omega

/-- The second string of the exchange, as bytes. -/
theorem swapMid_snd (n N a b : ℕ) (M : ByteArray) (hab : a + b ≤ n) (hb : b ≤ N)
    (p : Vector UInt8 n × Vector UInt8 N) :
    Util.Bytes.ofVector (swapMid n N a b M p).2
      = (Util.Bytes.ofVector p.2).extract 0 (N - b)
        ++ xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M := by
  refine Util.Bytes.ofVector_toVecN _ ?_
  rw [ByteArray.size_append, Common.size_xorBytes, ByteArray.size_extract, ByteArray.size_extract,
    Util.Bytes.size_ofVector, Util.Bytes.size_ofVector]
  omega

/-- **The exchange undoes itself.** -/
theorem swapMid_involutive (n N a b : ℕ) (M : ByteArray) (hab : a + b ≤ n) (hb : b ≤ N) :
    Function.Involutive (swapMid n N a b M) := by
  intro p
  have h1 := swapMid_fst n N a b M hab hb p
  have h2 := swapMid_snd n N a b M hab hb p
  have s1 : ((Util.Bytes.ofVector p.1).extract 0 a).size = a := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s2 : (xorBytes ((Util.Bytes.ofVector p.2).extract (N - b) N) M).size = b := by
    rw [Common.size_xorBytes, ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s3 : ((Util.Bytes.ofVector p.1).extract (a + b) n).size = n - (a + b) := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s4 : ((Util.Bytes.ofVector p.2).extract 0 (N - b)).size = N - b := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s5 : (xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M).size = b := by
    rw [Common.size_xorBytes, ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  obtain ⟨e1, e2, e3⟩ := extract_three _ _ _ a b (n - (a + b)) s1 s2 s3
  rw [show a + b + (n - (a + b)) = n from by omega] at e3
  have e4 : ((Util.Bytes.ofVector p.2).extract 0 (N - b)
      ++ xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M).extract 0 (N - b)
      = (Util.Bytes.ofVector p.2).extract 0 (N - b) := by
    have h := Util.Bytes.extract_append_left ((Util.Bytes.ofVector p.2).extract 0 (N - b))
      (xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M)
    rw [s4] at h
    exact h
  have e5 : ((Util.Bytes.ofVector p.2).extract 0 (N - b)
      ++ xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M).extract (N - b) N
      = xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M := by
    have h := Util.Bytes.extract_append_right ((Util.Bytes.ofVector p.2).extract 0 (N - b))
      (xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M)
    rw [s4, s5, show N - b + b = N from by omega] at h
    exact h
  have r1 : (Util.Bytes.ofVector p.1).extract 0 a ++ (Util.Bytes.ofVector p.1).extract a (a + b)
      ++ (Util.Bytes.ofVector p.1).extract (a + b) n = Util.Bytes.ofVector p.1 := by
    rw [← extract_split _ a b (by
      rw [Util.Bytes.size_ofVector]
      exact hab)]
    have h := Util.Bytes.append_extract (Util.Bytes.ofVector p.1) (a + b) (by
      rw [Util.Bytes.size_ofVector]
      exact hab)
    rw [Util.Bytes.size_ofVector] at h
    exact h
  have r2 : (Util.Bytes.ofVector p.2).extract 0 (N - b) ++ (Util.Bytes.ofVector p.2).extract (N - b)
      N = Util.Bytes.ofVector p.2 := by
    have h := Util.Bytes.append_extract (Util.Bytes.ofVector p.2) (N - b) (by
      rw [Util.Bytes.size_ofVector]
      omega)
    rw [Util.Bytes.size_ofVector] at h
    exact h
  refine Prod.ext ?_ ?_
  · show Util.Bytes.toVecN n _ = p.1
    rw [h1, h2, e1, e3, e5, Common.xorBytes_xorBytes, r1]
    exact Util.Bytes.toVecN_ofVector p.1
  · show Util.Bytes.toVecN N _ = p.2
    rw [h1, h2, e2, e4, Common.xorBytes_xorBytes, r2]
    exact Util.Bytes.toVecN_ofVector p.2

/-- **After the exchange, the head of the first string followed by the masked tail of the
second is the head of the first string before.** -/
theorem swapMid_filler (n N a b : ℕ) (M : ByteArray) (hab : a + b ≤ n) (hb : b ≤ N)
    (p : Vector UInt8 n × Vector UInt8 N) :
    (Util.Bytes.ofVector (swapMid n N a b M p).1).extract 0 a
        ++ xorBytes ((Util.Bytes.ofVector (swapMid n N a b M p).2).extract (N - b) N) M
      = (Util.Bytes.ofVector p.1).extract 0 (a + b) := by
  have s1 : ((Util.Bytes.ofVector p.1).extract 0 a).size = a := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s2 : (xorBytes ((Util.Bytes.ofVector p.2).extract (N - b) N) M).size = b := by
    rw [Common.size_xorBytes, ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s3 : ((Util.Bytes.ofVector p.1).extract (a + b) n).size = n - (a + b) := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s4 : ((Util.Bytes.ofVector p.2).extract 0 (N - b)).size = N - b := by
    rw [ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  have s5 : (xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M).size = b := by
    rw [Common.size_xorBytes, ByteArray.size_extract, Util.Bytes.size_ofVector]
    omega
  obtain ⟨e1, -, -⟩ := extract_three _ _ _ a b (n - (a + b)) s1 s2 s3
  have e5 : ((Util.Bytes.ofVector p.2).extract 0 (N - b)
      ++ xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M).extract (N - b) N
      = xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M := by
    have h := Util.Bytes.extract_append_right ((Util.Bytes.ofVector p.2).extract 0 (N - b))
      (xorBytes ((Util.Bytes.ofVector p.1).extract a (a + b)) M)
    rw [s4, s5, show N - b + b = N from by omega] at h
    exact h
  rw [swapMid_fst n N a b M hab hb p, swapMid_snd n N a b M hab hb p, e1, e5,
      Common.xorBytes_xorBytes]
  exact (extract_split _ a b (by
    rw [Util.Bytes.size_ofVector]
    exact hab)).symm

set_option maxHeartbeats 2000000 in
/-- **The exchanged draws are uniform.** A game that reads the challenger's randomness with
the forward filler from the exchange of a draw's filler and a keystream, the exchanged
keystream, and the draw's secret, reads the challenger's randomness, a keystream and a
secret. The mask may depend on the secret. -/
theorem evalDistEq_swapFiller {δ : Type} (a b : ℕ) (hab : a + b ≤ geom.routingInfoLength) (hb : b ≤
    (geom.routingInfoLength + geom.perHopRoutingInfoLength))
    (M : (Vector UInt8 nike.privateKeySize) → ByteArray) (K : (RSOR.Randomness nike geom) →
        (KEMSphinx.Keystream geom) → (Vector UInt8 nike.privateKeySize) → ProbComp δ) :
    ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm => $ᵗ
        (KEMSphinx.Keystream geom) >>= fun U =>
      K ((r.1.1, (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) a b (M dm.1) (dm.2, U)).1), r.2) (swapMid
          geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M
          dm.1) (dm.2, U)).2 dm.1)
    =ᵈ ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ
        (Vector UInt8 nike.privateKeySize) >>= fun d => K r U d) := by
  have hL : ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm => $ᵗ
      (KEMSphinx.Keystream geom) >>= fun U =>
      K ((r.1.1, (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) a b (M dm.1) (dm.2, U)).1), r.2) (swapMid
          geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M
          dm.1) (dm.2, U)).2 dm.1)
      =ᵈ ($ᵗ (Vector UInt8 nike.privateKeySize) >>= fun s => $ᵗ (RSOR.Draw nike geom × Vector UInt8
          64 × Vector UInt8 16) >>= fun r2 => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d =>
        $ᵗ (Vector UInt8 geom.routingInfoLength) >>= fun ψ => $ᵗ (KEMSphinx.Keystream geom) >>= fun
            U =>
        K ((s, (swapMid geom.routingInfoLength (geom.routingInfoLength +
            geom.perHopRoutingInfoLength) a b (M d) (ψ, U)).1), r2) (swapMid geom.routingInfoLength
            (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M d) (ψ, U)).2 d) := by
    refine (evalDistEq_prod (α := (RSOR.Draw nike geom)) (β := (RSOR.Draw nike geom × Vector UInt8
        64 × Vector UInt8 16)) _).trans ?_
    refine (evalDistEq_prod (α := (Vector UInt8 nike.privateKeySize)) (β := Vector UInt8
        geom.routingInfoLength) _).trans ?_
    refine EvalDistEq.bind_right _ fun s => ?_
    show ($ᵗ (Vector UInt8 geom.routingInfoLength) >>= fun _ => ($ᵗ (RSOR.Draw nike geom × Vector
        UInt8 64 × Vector UInt8 16) >>= fun r2 => $ᵗ (RSOR.Draw nike geom) >>= fun dm =>
      $ᵗ (KEMSphinx.Keystream geom) >>= fun U =>
      K ((s, (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) a b (M dm.1) (dm.2, U)).1), r2) (swapMid
          geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M
          dm.1) (dm.2, U)).2 dm.1)) =ᵈ _
    refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
    refine EvalDistEq.bind_right _ fun r2 => ?_
    exact evalDistEq_prod (α := (Vector UInt8 nike.privateKeySize)) (β := Vector UInt8
        geom.routingInfoLength) (fun dm => $ᵗ (KEMSphinx.Keystream geom) >>= fun U =>
      K ((s, (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) a b (M dm.1) (dm.2, U)).1), r2) (swapMid
          geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M
          dm.1) (dm.2, U)).2 dm.1)
  have hR : ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (KEMSphinx.Keystream geom) >>= fun U =>
      $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d => K r U d)
      =ᵈ ($ᵗ (Vector UInt8 nike.privateKeySize) >>= fun s => $ᵗ (RSOR.Draw nike geom × Vector UInt8
          64 × Vector UInt8 16) >>= fun r2 => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d =>
        $ᵗ (Vector UInt8 geom.routingInfoLength) >>= fun φ => $ᵗ (KEMSphinx.Keystream geom) >>= fun
            U => K ((s, φ), r2) U d) := by
    refine (evalDistEq_prod (α := (RSOR.Draw nike geom)) (β := (RSOR.Draw nike geom × Vector UInt8
        64 × Vector UInt8 16)) _).trans ?_
    refine (evalDistEq_prod (α := (Vector UInt8 nike.privateKeySize)) (β := Vector UInt8
        geom.routingInfoLength) _).trans ?_
    show ($ᵗ (Vector UInt8 nike.privateKeySize) >>= fun s => $ᵗ (Vector UInt8
        geom.routingInfoLength) >>= fun φ => $ᵗ (RSOR.Draw nike geom × Vector UInt8 64 × Vector
        UInt8 16) >>= fun r2 =>
      $ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d =>
          K ((s, φ), r2) U d) =ᵈ _
    refine EvalDistEq.bind_right _ fun s => ?_
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_right _ fun r2 => ?_
    refine (EvalDistEq.bind_right _ fun φ => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine hL.trans (EvalDistEq.trans ?_ hR.symm)
  refine EvalDistEq.bind_right _ fun s => EvalDistEq.bind_right _ fun r2 =>
    EvalDistEq.bind_right _ fun d => ?_
  refine (KEMSphinx.evalDistEq_pair_of_bijective
    (g := fun (ψ : Vector UInt8 geom.routingInfoLength) (U : (KEMSphinx.Keystream geom)) => swapMid
        geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) a b (M d)
        (ψ, U))
    (swapMid_involutive geom.routingInfoLength (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) a b (M d) hab hb).bijective
    (fun p => K ((s, p.1), r2) p.2 d)).trans ?_
  exact evalDistEq_prod (fun p : Vector UInt8 geom.routingInfoLength × (KEMSphinx.Keystream geom)
      => K ((s, p.1), r2) p.2 d)

/-! ## The fresh-secret side, on the draws of the hybrid with the role handled -/

open Classical in
/-- **The world of the fresh-secret side, on the draws of the hybrid with the role handled.**
Where the relay `ρ` still waits for its step: `tailFrontWT` on the tail from the middle draw's
secret, with the forward filler and the keystream from the exchange of the middle draw's
filler and the keystream `U`, under the mask of the other hops' keystreams. Elsewhere the
hybrid's world. -/
noncomputable def tailFrontSwapW (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (U : (KEMSphinx.Keystream geom)) : Protocols.RSOR.World 𝒮 :=
  if tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c then tailFrontWT
      nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (((D.o.1.1.1, (swapMid
      geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) ((geom.nrHops
      - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).1), D.o.1.2) : RSOR.Randomness nike geom) (swapMid
      geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) ((geom.nrHops
      - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).2 (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)) else (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dn D.c
      D.o.1 D.o.2)

/-- The draws on which a step's last comparison is not exact: the relay `ρ` still waits for
its step, and the forward path's header or the middle world's onion does not build. -/
def tailFrontMidBad (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) : Prop :=
  tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c ∧ ¬ (pathBuilds geom
      (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]) 1
    ∧ ∃ pkt, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]) D.o.2 (RSOR.body nike macS kdfS streamS geom
        D.c.req D.o.1) 0 = .ok pkt)

set_option maxHeartbeats 8000000 in
/-- **Off those draws, that world is the world of the hybrid with the role handled.** -/
theorem tailFrontSwapW_mid (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (U : (KEMSphinx.Keystream geom))
    (hg : ¬ tailFrontMidBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D) :
    tailFrontSwapW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U = tailHybWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) D.c D.o.1
        D.o.2 := by
  rw [tailHybWorld_step nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c D.o.1 D.o.2]
  unfold tailFrontSwapW
  by_cases hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c
  swap
  · rw [ite_neg_inst _ hon, ite_neg_inst _ hon]
  rw [ite_pos_inst _ hon, ite_pos_inst _ hon]
  obtain ⟨hB1, pkt, hpkt⟩ := Classical.not_not.mp (fun h => hg ⟨hon, h⟩)
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨k, hk, -⟩ := hon.1
  have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
  have hpos1 : D.c.pos.val - 1 = k :=
    (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
  have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
    unfold tailFrontPlace
    rw [ite_pos_inst _ hon, hpos1]
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hJk1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt (congrArg (· + 1) hJ) hk1
  have hJpos : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 = D.c.pos.val := (congrArg (· + 1) hJ).trans hk
  have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length := RSOR.path_size nike _ _
  have hlP : (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length - ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) := by
    refine (RSOR.path_size nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).trans ?_
    show (D.c.req.fwd.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hJpos]
  have hnle : D.c.req.fwd.hops.length ≤ geom.nrHops := D.c.req.fwd.length_le
  have har : ∀ (H n j : ℕ), n ≤ H → j + 1 < n →
      H - (n - (j + 1)) = (H - n) + (j + 1) ∧ j + (n - 1 - j) = n - 1
        ∧ j + (n - 1 - j) + 1 = n ∧ j + 1 ≤ H := by
    intro H n j h1 h2
    omega
  obtain ⟨ha1, ha2, ha3, ha4⟩ := har _ _ _ hnle hJk1
  have hAB : (geom.nrHops - (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]).size) * geom.perHopRoutingInfoLength = ((geom.nrHops -
      D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) + (((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) := by
    rw [hlP, ha1, Nat.add_mul]
  have hab : ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) + (((drawPos
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) ≤
      geom.routingInfoLength := by
    rw [← hAB, hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hnw : geom.nrHops * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := by
    rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
    exact Nat.le_add_right _ _
  have hb : (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) ≤ (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := (Nat.mul_le_mul_right _ ha4).trans hnw
  have hsw := swapMid_filler geom.routingInfoLength (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
      geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) hab hb (D.o.2.2, U)
  have hfp := frontPad_spliceAt geom (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))
    (Util.Bytes.ofVector (swapMid geom.routingInfoLength (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
        geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike
        kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
        (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D))) (D.o.2.2, U)).2) (fun m => streamS.keystream_size _ _ _) (fun m =>
        streamS.keystream_size _ _ _)
    (Util.Bytes.size_ofVector _) (by
      rw [ha3]
      exact (Nat.mul_le_mul_right _ hnle).trans hnw)
  have hfp' : frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector (swapMid
      geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) ((geom.nrHops
      - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).2)) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike
      geom D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1)
      = xorBytes ((Util.Bytes.ofVector (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
          geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom
          D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D))) (D.o.2.2, U)).2).extract ((geom.routingInfoLength +
          geom.perHopRoutingInfoLength) - (((drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength)) (geom.routingInfoLength +
          geom.perHopRoutingInfoLength)) (frontMask geom (spliceAt (drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom
          D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D))) :=
    (congrArg (frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector (swapMid
        geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength)
        ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength)
        (frontMask geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
        (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D))) (D.o.2.2, U)).2)) (keysKs geom streamS (freshTail nike kdfS
        (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)) ha2.symm).trans hfp
  have hfil : RSOR.filler nike geom (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]) D.o.2
      = RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver])
          (((D.o.1.1.1, (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
          geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom
          D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D))) (D.o.2.2, U)).1), D.o.1.2) : RSOR.Randomness nike geom).1 ++ frontPad
          geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector (swapMid geom.routingInfoLength
          (geom.routingInfoLength + geom.perHopRoutingInfoLength) ((geom.nrHops -
          D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength)
          (frontMask geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom
          D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D))) (D.o.2.2, U)).2)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1) := by
    show (Util.Bytes.ofVector D.o.2.2).extract 0 ((geom.nrHops - (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]).size) * geom.perHopRoutingInfoLength)
      = (Util.Bytes.ofVector (swapMid geom.routingInfoLength (geom.routingInfoLength +
          geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
          geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom
          D.o.2) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D))) (D.o.2.2, U)).1).extract 0 ((geom.nrHops - (RSOR.path nike
          D.c.req.fwd [.recipient D.c.req.receiver]).size) * geom.perHopRoutingInfoLength)
        ++ frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector
            (swapMid geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength)
            ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
            (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)).2.toArray)) (drawPos nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (D.c.req.fwd.hops.length -
            1 - (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D))) (D.o.2.2, U)).2)) (keysKs geom
            streamS (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)).2.toArray)) (drawPos nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (D.c.req.fwd.hops.length -
            1)
    rw [hAB, hszF, hfp', hsw]
  have hfresh := tailFrontWT_fresh nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D
      (((D.o.1.1.1, (swapMid geom.routingInfoLength (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
      geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).1), D.o.1.2) : RSOR.Randomness nike geom) (swapMid
      geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength) ((geom.nrHops
      - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).2 D.o.2 hon hB1 pkt hpkt hfil
  exact hfresh.trans (tailMidWorld_congr nike cipher macS kdfS streamS geom hvalid hmactag h16 D.c
      (((D.o.1.1.1, (swapMid geom.routingInfoLength (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) ((geom.nrHops - D.c.req.fwd.hops.length) *
      geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) * geom.perHopRoutingInfoLength) (frontMask geom (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysKs geom streamS (hopKeysWith nike kdfS
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysKs geom streamS
      (freshTail nike kdfS (RSOR.clientKey nike geom D.o.2) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D))) (D.o.2.2, U)).1), D.o.1.2) : RSOR.Randomness nike geom) D.o.1 D.o.2 rfl)

/-! ## The two games of a step's last comparison, as draws -/

/-- A draw with the challenger's own draws replaced. -/
def tailFrontSet (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A : (Protocols.RSOR.tailPair
    (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
    cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
    : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw nike cipher macS kdfS
    streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
    hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c))
    ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (o : ((RSOR.Randomness nike
    geom) × (RSOR.Draw nike geom))) : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ
    names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) :=
  ⟨D.k, D.keys, D.c, D.st, D.log, o, D.d⟩

/-- **Drawing the challenger's own draws again.** -/
theorem tailFrontDrawOf_redraw (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) {β : Type} (K : (PropDraw nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) → ProbComp β) :
    ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= K) =ᵈ
        ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= fun D
        => $ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm =>
      K (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm))) := by
  unfold propDrawOf tailFrontDraw tailFrontSet
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  refine EvalDistEq.symm ?_
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun r => OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The mask of the exchange, from a secret for the hops after the relay. -/
noncomputable def tailFrontMask (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (d : (Vector UInt8 nike.privateKeySize)) : ByteArray :=
  frontMask geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray)
    (keysKs geom streamS (freshTail nike kdfS ((nike.decodePrivateKey d).getD default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (D.c.req.fwd.hops.length - 1 - (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D))

/-- The game on the shown layer from a fresh secret after the relay. -/
noncomputable def tailFrontFreshRun (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (km : Vector
    UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) (r : (RSOR.Randomness nike geom))
    (U : (KEMSphinx.Keystream geom)) (d : (Vector UInt8 nike.privateKeySize)) : ProbComp Bool :=
  tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D (tailFrontWT nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D r U (freshTail nike kdfS
      ((nike.decodePrivateKey d).getD default) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)))

set_option maxHeartbeats 8000000 in
/-- **The fresh-secret side on redrawn draws is the game on the exchanged draws.** For fixed
draws of the first phase: the challenger's randomness, a middle draw, a keystream and a fresh
secret, then the game on the world from the fresh secret's tail; against the same without the
secret, then the game on the world of the exchange. -/
theorem tailFrontCore_evalDistEq (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (km : Vector
    UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A)) :
    ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm => $ᵗ
        (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d =>
      (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km (tailFrontSet
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) (tailFrontPostW
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (tailFrontSet nike cipher macS
          kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) U (freshTail nike kdfS
          ((nike.decodePrivateKey d).getD default) (drawHops nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D
          (r, dm))) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D
          (r, dm)))))))
    =ᵈ ($ᵗ (RSOR.Randomness nike geom) >>= fun r => $ᵗ (RSOR.Draw nike geom) >>= fun dm => $ᵗ
        (KEMSphinx.Keystream geom) >>= fun U => (tailFrontRunW nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn ρ km (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag
        h16 dn ρ D (r, dm)) (tailFrontSwapW nike cipher macS kdfS streamS geom hvalid hmactag h16
        dn ρ (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm))
        U))) := by
  by_cases hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c
  · have hG : ∀ (r : (RSOR.Randomness nike geom)) (dm : (RSOR.Draw nike geom)) (U :
      (KEMSphinx.Keystream geom)) (d : (Vector UInt8 nike.privateKeySize)),
        (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km (tailFrontSet
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) (tailFrontPostW
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (tailFrontSet nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) U (freshTail nike kdfS
            ((nike.decodePrivateKey d).getD default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) (tailFrontSet nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ D (r, dm))) (drawPos nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) (tailFrontSet nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ D (r, dm)))))) = tailFrontFreshRun nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ km D r U d := fun r dm U d =>
      congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)
          (ite_pos_inst _ hon)
    have hT : ∀ (r : (RSOR.Randomness nike geom)) (dm : (RSOR.Draw nike geom)) (U :
        (KEMSphinx.Keystream geom)),
        (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km (tailFrontSet
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) (tailFrontSwapW
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (tailFrontSet nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) U)) = tailFrontFreshRun nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D (((r.1.1, (swapMid
            geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength)
            ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            + 1) * geom.perHopRoutingInfoLength) (tailFrontMask nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ D dm.1) (dm.2, U)).1), r.2) : (RSOR.Randomness nike geom))
            (swapMid geom.routingInfoLength (geom.routingInfoLength + geom.perHopRoutingInfoLength)
            ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            + 1) * geom.perHopRoutingInfoLength) (tailFrontMask nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ D dm.1) (dm.2, U)).2 dm.1 := fun r dm U =>
      congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)
          (ite_pos_inst _ hon)
    obtain ⟨-, -, hrouting, -⟩ := id hvalid
    obtain ⟨k, hk, -⟩ := hon.1
    have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
    have hpos1 : D.c.pos.val - 1 = k :=
      (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
    have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
      unfold tailFrontPlace
      rw [ite_pos_inst _ hon, hpos1]
    have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) = k := congrArg Prod.snd hpl
    have hJk1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt (congrArg (· + 1) hJ) hk1
    have hnle : D.c.req.fwd.hops.length ≤ geom.nrHops := D.c.req.fwd.length_le
    have har : ∀ (H n j : ℕ), n ≤ H → j + 1 < n → (H - n) + (j + 1) ≤ H ∧ j + 1 ≤ H := by
      intro H n j h1 h2
      omega
    obtain ⟨ha1, ha4⟩ := har _ _ _ hnle hJk1
    have hab : ((geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) +
        (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) ≤
        geom.routingInfoLength := by
      rw [← Nat.add_mul, hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
      exact Nat.mul_le_mul_right _ ha1
    have hnw : geom.nrHops * geom.perHopRoutingInfoLength ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := by
      rw [hrouting, Nat.mul_comm geom.perHopRoutingInfoLength]
      exact Nat.le_add_right _ _
    have hb : (((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) ≤ (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := (Nat.mul_le_mul_right _ ha4).trans hnw
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun dm =>
      EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun d =>
        Eq.mpr (congrArg (· =ᵈ _) (hG r dm U d)) EvalDistEq.rfl) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r =>
      OracleComp.EvalDistEq.bind_const _ _) ?_
    refine EvalDistEq.trans (evalDistEq_swapFiller nike geom ((geom.nrHops -
        D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength) (((drawPos nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) * geom.perHopRoutingInfoLength) hab
        hb
      (tailFrontMask nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D)
          (tailFrontFreshRun nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)).symm
          ?_
    exact EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun dm =>
      EvalDistEq.bind_right _ fun U =>
        Eq.mpr (congrArg (_ =ᵈ ·) (hT r dm U)) EvalDistEq.rfl
  · have hG : ∀ (r : (RSOR.Randomness nike geom)) (dm : (RSOR.Draw nike geom)) (U :
      (KEMSphinx.Keystream geom)) (d : (Vector UInt8 nike.privateKeySize)), (tailFrontRunW nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km (tailFrontSet nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ D (r, dm)) (tailFrontPostW nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag
      h16 dn ρ D (r, dm)) U (freshTail nike kdfS ((nike.decodePrivateKey d).getD default) (drawHops
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) (tailFrontSet nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ D (r, dm))) (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r,
      dm)))))) = (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
      (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dn D.c r dm)) :=
      fun r dm U d => congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ km D) (ite_neg_inst _ hon)
    have hT : ∀ (r : (RSOR.Randomness nike geom)) (dm : (RSOR.Draw nike geom)) (U :
        (KEMSphinx.Keystream geom)), (tailFrontRunW nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ km (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ D (r, dm)) (tailFrontSwapW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
        (tailFrontSet nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D (r, dm)) U)) =
        (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
        (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 dn D.c r dm)) := fun r
        dm U =>
      congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)
          (ite_neg_inst _ hon)
    refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun dm =>
      EvalDistEq.bind_right _ fun U => ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun d =>
      Eq.mpr (congrArg (· =ᵈ _) ((hG r dm U d).trans (hT r dm U).symm)) EvalDistEq.rfl) ?_
    exact OracleComp.EvalDistEq.bind_const _ _

set_option maxHeartbeats 8000000 in
/-- **The game of the hybrid with the role handled, from a uniform keystream, as draws.** -/
theorem tailFrontIdealDone_evalDistEq (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ (fun r => dn r || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS
        geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))))) =ᵈ (propDrawOf nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= (fun D
        : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A) => $ᵗ (Vector UInt8 32) >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun
        _ => tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
        (tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r ==
        ρ) D.c D.o.1 D.o.2)) := by
  have hL : (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r
      => dn r || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag
      h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS geom
      hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)))))
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km => $ᵗ (Vector
          UInt8 32) >>= fun seed =>
        (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _
            (tailFrontDraw nike geom) A) >>= fun D => $ᵗ (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)) >>= fun u => $ᵗ (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)) >>= fun v =>
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn
            r || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS
            kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))) ((km, seed, D) :
            (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A)) U u v) := by
    unfold PRGScheme.prgIdealExperiment propStreamAdv
    rfl
  rw [hL]
  have hrun : ∀ (U : (KEMSphinx.Keystream geom)) (km seed : (Vector UInt8 32)) (D : (PropDraw nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
      nike geom)) A)) (u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))),
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r
          || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
          ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS kdfS streamS
          geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))) ((km, seed, D) : (PropStrX nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
          (RSOR.Draw nike geom)) A)) U u v = tailFrontRunW nike cipher macS kdfS streamS geom
          hvalid hmactag h16 dn ρ km D (tailHybWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) D.c D.o.1 D.o.2) :=
    fun U km seed D u v =>
      (tailFrontRun_world nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r
          || r == ρ) ((km, seed, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) U u v).trans
        (congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)
          (tailFrontViewS_done nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ ((km,
              seed, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom)
              × (RSOR.Draw nike geom)) A)) U u))
  have h1 : ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km => $ᵗ
      (Vector UInt8 32) >>= fun seed =>
        (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _
            (tailFrontDraw nike geom) A) >>= fun D => $ᵗ (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)) >>= fun u => $ᵗ (Vector UInt8 (geom.payloadTagLength +
            geom.forwardPayloadLength)) >>= fun v =>
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn
            r || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag
            h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS
            kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ))) ((km, seed, D) :
            (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A)) U u v)
      =ᵈ ($ᵗ (KEMSphinx.Keystream geom) >>= fun _ => $ᵗ (Vector UInt8 32) >>= fun km => $ᵗ (Vector
          UInt8 32) >>= fun _ =>
        (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _
            (tailFrontDraw nike geom) A) >>= fun D => tailFrontRunW nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ km D (tailHybWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) D.c D.o.1 D.o.2)) := by
    refine EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
      EvalDistEq.bind_right _ fun seed => EvalDistEq.bind_right _ fun D => ?_
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v =>
      Eq.mpr (congrArg (· =ᵈ _) (hrun U km seed D u v)) EvalDistEq.rfl) ?_
    exact (OracleComp.EvalDistEq.bind_const _ _).trans (OracleComp.EvalDistEq.bind_const _ _)
  refine h1.trans ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
    OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact EvalDistEq.bind_right _ fun D => OracleComp.EvalDistEq.bind_bind_swap _ _ _

set_option maxHeartbeats 8000000 in
/-- **The fresh-start game's side with a fresh secret, on the draws of the hybrid with the role
handled**: the game on the world of the exchange. -/
theorem tailFrontDropTrue_evalDistEq (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
        names A) true =ᵈ (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= (fun D : (PropDraw nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A) => $ᵗ (Vector UInt8 32) >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun
        U => tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
        (tailFrontSwapW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U)) := by
  have hR : dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ names A) true
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km => (propDrawOf
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= fun
          D =>
        $ᵗ (Vector UInt8 32) >>= fun _ => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d =>
            (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
            (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U
            (freshTail nike kdfS ((nike.decodePrivateKey d).getD default) (drawHops nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D))))) := by
    unfold dropGame tailFrontDropAdv
    simp only [bind_assoc, pure_bind, ↓reduceIte]
  rw [hR]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km =>
    EvalDistEq.bind_right _ fun D => OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km =>
    tailFrontDrawOf_redraw nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ names A (fun
        D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ
        (KEMSphinx.Keystream geom) >>= fun U =>
      $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun d => (tailFrontRunW nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ km D (tailFrontPostW nike cipher macS kdfS streamS
          geom hvalid hmactag h16 dn ρ D U (freshTail nike kdfS ((nike.decodePrivateKey d).getD
          default) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)))))) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km => EvalDistEq.bind_right _ fun D =>
    tailFrontCore_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D) ?_
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun km =>
    (tailFrontDrawOf_redraw nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ names A (fun
        D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ
        (KEMSphinx.Keystream geom) >>= fun U =>
      tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D (tailFrontSwapW
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U))).symm) ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

set_option maxHeartbeats 4000000 in
/-- **A step of the hybrid, from a uniform keystream.** The two games played from a uniform
keystream at the relay before the shown layer differ by at most the advantage of
`tailFrontDropAdv` in the game of a fresh start after the relay, and the chance of a draw on
which the forward path's header or the middle world's onion does not build. -/
theorem tailFront_uniform_le (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    |(Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ (fun r => dn r || r == ρ) names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontPlainS nike cipher macS kdfS streamS
        geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)) (tailFrontViewS nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn ρ (fun r => dn r || r == ρ)))))}[b = true]).toReal
        - (Pr{let b ← (PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) A (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
        (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
        (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn))))}[b =
        true]).toReal|
      ≤ dropAdvantage kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ names A)
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom)
            A)}[tailFrontMidBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
            D]).toReal := by
  have eN := (tailFrontIdealDone_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ names A).prEvent_eq (fun b => b = true)
  have eO := (tailFrontIdeal_evalDistEq_drop nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ names A).prEvent_eq (fun b => b = true)
  have eF := (tailFrontDropTrue_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ names A).prEvent_eq (fun b => b = true)
  have hbad := KEMSphinx.abs_prEvent_bind_sub_le_bad (propDrawOf nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A) (fun D : (PropDraw nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ (Vector UInt8 32)
      >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun U => tailFrontRunW nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ km D (tailFrontSwapW nike cipher macS kdfS streamS geom
      hvalid hmactag h16 dn ρ D U)) (fun D : (PropDraw nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ (Vector UInt8 32)
      >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun _ => tailFrontRunW nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ km D (tailHybWorld nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (fun r => dn r || r == ρ) D.c D.o.1 D.o.2))
    (tailFrontMidBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ) (fun D hD =>
      congrArg (fun F : (Vector UInt8 32) → ProbComp Bool => $ᵗ (Vector UInt8 32) >>= F) (funext
          fun km =>
        congrArg (fun G : (KEMSphinx.Keystream geom) → ProbComp Bool => $ᵗ (KEMSphinx.Keystream
            geom) >>= G) (funext fun U =>
          congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D)
              (tailFrontSwapW_mid nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U
              hD))))
  have h2 : |(Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A) >>= (fun D : (PropDraw nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ (Vector UInt8 32)
      >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun U => tailFrontRunW nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ km D (tailFrontSwapW nike cipher macS kdfS streamS geom
      hvalid hmactag h16 dn ρ D U)))}[b = true]).toReal
      - (Pr{let b ← (dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn ρ names A) false)}[b = true]).toReal|
      = dropAdvantage kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ names A) :=
    (congrArg (fun a : ENNReal => |a.toReal
      - (Pr{let b ← (dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn ρ names A) false)}[b = true]).toReal|) eF).symm
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) eN eO) ?_
  refine (abs_sub_le _ (Pr{let b ← ((propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _ (tailFrontDraw nike geom) A) >>= (fun D : (PropDraw nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A) => $ᵗ (Vector UInt8 32)
      >>= fun km => $ᵗ (KEMSphinx.Keystream geom) >>= fun U => tailFrontRunW nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ km D (tailFrontSwapW nike cipher macS kdfS streamS geom
      hvalid hmactag h16 dn ρ D U)))}[b = true]).toReal _).trans ?_
  exact le_of_le_of_eq (add_le_add ((abs_sub_comm _ _).le.trans hbad) h2.le) (add_comm _ _)

/-- **One step of the hybrid.** The advantage in telling the hybrid `dn` from the hybrid with
the role `ρ` handled too is at most, for each of the two: the chance of a bad draw, the key
game advantage, a MAC forgery, a one-query advantage against the payload cipher and the
advantage against the keystream generator; and then the advantage in the game of a fresh
start after the relay and the chance of a draw on which the forward path's header or the
middle world's onion does not build. The two chances of the form `¬ True` are zero. -/
theorem tailFront_step_le (dn : Role → Bool) (ρ : Role) (names : Role → Name)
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
        + (dropAdvantage kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag
            h16 dn ρ names A)
          + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
              (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom)
              A)}[tailFrontMidBad nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
              D]).toReal) :=
  (tailFront_le_stream nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ names A).trans
    (add_le_add le_rfl (tailFront_uniform_le nike cipher macS kdfS streamS geom hvalid hmactag h16
        dn
        ρ names A))

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
