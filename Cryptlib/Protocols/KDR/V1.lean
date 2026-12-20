/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Ratchet
import Cryptlib.Primitives.Hash.HKDF
import Cryptlib.Primitives.Hash.Blake2b
import Cryptlib.Primitives.Cipher.AESGCMSIV

/-! # KDR v1's primitives

`Suite.v1 kem` is KDR over any cryptlib `KEM` with hpqc v1's other primitives, from cryptlib:
HKDF-BLAKE2b-512 (`KDF_INIT`, `KDF_RK`, `KDF_MK`, the hedge), keyed BLAKE2b-256 (`KDF_CK`),
BLAKE2b-256 (chain names), and AES-256-GCM-SIV. Every theorem about a `Suite` applies to it.

The labels and layouts follow `docs/kdr.md` §2 and §5, without header encryption, except in two
places where cryptlib's `KEM` interface differs from hpqc's `kem::Scheme`: cryptlib's KEM has no
name, so `SUITE_ID`'s is a parameter; and it seeds key generation and encapsulation with 32 bytes
each, so the hedge's output is two 32-byte seeds rather than hpqc's `SEED_LEN + 32` bytes. It is not
checked against hpqc's test vectors. -/

namespace Cryptlib.Protocols.KDR

open Cryptlib.Primitives.KEM.KEM (KEM)
open Cryptlib.Primitives.Hash.HKDF (blake2b512_hkdf)
open Cryptlib.Primitives.Hash.Blake2b (hash256 hash256Keyed)
open Cryptlib.Util.Bytes (ofVector toVecN)

namespace V1

abbrev Key := Vector UInt8 32

/-- `lp(x) = u32be(len(x)) || x`. -/
def lp (x : ByteArray) : ByteArray := u32be x.size ++ x

/-- `HKDF(ikm, salt, info, L)` over HMAC-BLAKE2b-512; an empty salt is 64 zero bytes. -/
def hkdf (ikm salt info : ByteArray) (len : Nat) : ByteArray :=
  let salt := if salt.size = 0 then ofVector (Vector.replicate 64 (0 : UInt8)) else salt
  ofVector (blake2b512_hkdf.expand (blake2b512_hkdf.extract salt ikm) info len)

/-- Bytes `lo` to `lo + 32` as a key. -/
def key32 (b : ByteArray) (lo : Nat) : Key := toVecN 32 (b.extract lo (lo + 32))

end V1

open V1

/-- KDR over `kem` with hpqc v1's primitives. `kemName` is the KEM's name in `SUITE_ID`. -/
def Suite.v1 (kem : KEM) (kemName : String) : Suite where
  kem := kem
  aead := Cryptlib.Primitives.Cipher.AESGCMSIV.Scheme
  SharedKey := Key
  RootKey := Key
  ChainKey := Key
  MsgKey := Key
  Rand := Key
  ChainId := Key
  kdfInit sk ad := key32 (hkdf (ofVector sk) ByteArray.empty
    ("hpqc-kdr-v1/init".toUTF8 ++ lp (kemName ++ "/HKDF-BLAKE2b-512/AES-256-GCM-SIV").toUTF8 ++
      ⟨#[0]⟩ ++ lp ad) 96) 0
  kdfRK rk ss :=
    let okm := hkdf (ofVector (kem.encodePlaintext ss)) (ofVector rk) "hpqc-kdr-v1/root".toUTF8 96
    (key32 okm 0, key32 okm 32)
  kdfCK ck := (hash256Keyed (ofVector ck) ⟨#[0x02]⟩, hash256Keyed (ofVector ck) ⟨#[0x01]⟩)
  kdfMK mk :=
    let okm := hkdf (ofVector mk) ByteArray.empty "hpqc-kdr-v1/message".toUTF8 44
    (key32 okm 0, toVecN 12 (okm.extract 32 44))
  hedge r rk :=
    let okm := hkdf (ofVector r) (ofVector rk) "hpqc-kdr-v1/hedge".toUTF8 64
    (key32 okm 0, key32 okm 32)
  hashPk pk := hash256 (ofVector pk)
  bodyAAD ad h := lp ad ++ h

end Cryptlib.Protocols.KDR
