/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Primitives.KEM.KEM
import Cryptlib.Primitives.Cipher.AEAD
import Cryptlib.Util.Bytes

/-! # The KEM double ratchet (KDR v1)

hpqc's `protocols::kdr` (`docs/kdr.md`): the Signal double ratchet with each Diffie-Hellman step
replaced by a KEM encapsulation. Every header carries the sender's current public key and the
ciphertext of its last ratchet step; a receiver that sees a new public key decapsulates, mixes the
secret into the root key, and at once encapsulates to that key to start its own sending chain.

This file is the protocol, operation for operation as in hpqc's `Ratchet`:
`initInitiator`, `initResponder`, `encrypt` and `decrypt`, with `decrypt`'s three paths (a stored
skipped key, the current receiving chain, a KEM ratchet step) and the `max_skip` limit.

Not modelled: header encryption, persistence, the `max_skipped_total` and `max_skipped_age`
evictions, `u32` counter exhaustion, and the wire parser (headers are structured values; their
encoding is only used as associated data).

The primitives are a `Suite`: a cryptlib `KEM` and `AEAD`, and the KDFs with typed keys. A key
pair is an `OwnKey`, which carries the KEM's proof that its private key opens encapsulations to
its public key, so every key pair a ratchet holds comes with that proof. -/

namespace Cryptlib.Protocols.KDR

open Cryptlib.Primitives.KEM.KEM (KEM KEMError)
open Cryptlib.Primitives.Cipher.AEAD (AEAD)
open Cryptlib.Util.Bytes (ofVector)

/-- A KEM key pair whose private key opens every encapsulation to its public key that was drawn
from a `Reliable` state. -/
structure OwnKey (K : KEM) where
  pk : K.PublicKey
  sk : K.PrivateKey
  valid : Cryptlib.Primitives.KEM.KEM.KeyPair K pk sk

/-- KDR's primitives. hpqc v1 instantiates the KDFs with HKDF-BLAKE2b-512 (`kdfInit`, `kdfRK`,
`kdfMK`, `hedge`) and keyed BLAKE2b-256 (`kdfCK`), `hashPk` with BLAKE2b-256, and the AEAD with
AES-256-GCM-SIV. -/
structure Suite where
  kem : KEM
  aead : AEAD
  /-- The handshake's shared secret `SK`. -/
  SharedKey : Type
  RootKey : Type
  ChainKey : Type
  MsgKey : Type
  /-- The randomness `RATCHET_KEYS` draws. -/
  Rand : Type
  /-- The name of a receiving chain. -/
  ChainId : Type
  [chainIdEq : DecidableEq ChainId]
  [chainKeyI : Inhabited ChainKey]
  /-- `KDF_INIT(SK, AD)`'s root key `RK0`. -/
  kdfInit : SharedKey → ByteArray → RootKey
  /-- `KDF_RK(rk, ss)`: the next root key and a chain key. -/
  kdfRK : RootKey → kem.Plaintext → RootKey × ChainKey
  /-- `KDF_CK(ck)`: the next chain key and a message key. -/
  kdfCK : ChainKey → ChainKey × MsgKey
  /-- `KDF_MK(mk)`: the AEAD key and nonce. -/
  kdfMK : MsgKey → aead.Key × Vector UInt8 aead.nonceSize
  /-- `RATCHET_KEYS`'s hedge `HKDF(r, rk, "hpqc-kdr-v1/hedge")`, split into the key-generation
  seed and the encapsulation seed. -/
  hedge : Rand → RootKey → Vector UInt8 32 × Vector UInt8 32
  /-- `H(pk)`, the name of the receiving chain of a public key. -/
  hashPk : Vector UInt8 kem.publicKeySize → ChainId
  /-- A body's associated data `lp(AD) || header` from the session's `AD` and the header bytes. -/
  bodyAAD : ByteArray → ByteArray → ByteArray

attribute [instance] Suite.chainIdEq Suite.chainKeyI

variable {S : Suite}

/-- The receiving chain of a public key. -/
def Suite.chainId (S : Suite) (pk : S.kem.PublicKey) : S.ChainId :=
  S.hashPk (S.kem.encodePublicKey pk)

/-! ## Messages -/

/-- `0x01 || u32be(pn) || u32be(n) || pk || ct`, as a structured value. -/
structure Header (S : Suite) where
  pn : Nat
  n : Nat
  pk : S.kem.PublicKey
  ct : S.kem.Ciphertext

/-- Big-endian `u32`, truncating. -/
def u32be (x : Nat) : ByteArray :=
  ⟨#[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]⟩

/-- The header as sent. -/
def Header.encode (h : Header S) : ByteArray :=
  ⟨#[0x01]⟩ ++ u32be h.pn ++ u32be h.n ++ ofVector (S.kem.encodePublicKey h.pk) ++
    ofVector (S.kem.encodeCiphertext h.ct)

structure Message (S : Suite) where
  header : Header S
  body : ByteArray

/-- Seal a body with `KDF_MK(mk)` under `lp(AD) || header`. -/
def sealBody (ad : ByteArray) (mk : S.MsgKey) (h : Header S) (pt : ByteArray) : ByteArray :=
  S.aead.encrypt (S.kdfMK mk).1 (S.kdfMK mk).2 (S.bodyAAD ad h.encode) pt

/-- Open a body sealed by `sealBody`. -/
def openBody (ad : ByteArray) (mk : S.MsgKey) (h : Header S) (body : ByteArray) :
    Option ByteArray :=
  S.aead.decrypt (S.kdfMK mk).1 (S.kdfMK mk).2 (S.bodyAAD ad h.encode) body

theorem openBody_sealBody (ad : ByteArray) (mk : S.MsgKey) (h : Header S) (pt : ByteArray) :
    openBody ad mk h (sealBody ad mk h pt) = some pt :=
  S.aead.decrypt_encrypt _ _ _ _

/-! ## Symmetric chains -/

/-- The chain key `n` steps along the chain that starts at `ck`. -/
def chainAt (S : Suite) (ck : S.ChainKey) : Nat → S.ChainKey
  | 0 => ck
  | n + 1 => (S.kdfCK (chainAt S ck n)).1

/-- The key of message `n` of the chain that starts at `ck`. -/
def msgKeyAt (S : Suite) (ck : S.ChainKey) (n : Nat) : S.MsgKey :=
  (S.kdfCK (chainAt S ck n)).2

/-- A receiving chain: its current chain key and its name. -/
structure Receiving (S : Suite) where
  ck : S.ChainKey
  id : S.ChainId

/-- The key of a skipped message that has not arrived yet. -/
structure Skipped (S : Suite) where
  id : S.ChainId
  n : Nat
  key : S.MsgKey

/-- The keys of `count` messages of chain `id` from position `nr`, and the chain key after them. -/
def chainKeys (id : S.ChainId) : S.ChainKey → Nat → Nat → S.ChainKey × List (Skipped S)
  | ck, _, 0 => (ck, [])
  | ck, nr, c + 1 =>
    let ks := chainKeys id (S.kdfCK ck).1 (nr + 1) c
    (ks.1, ⟨id, nr, (S.kdfCK ck).2⟩ :: ks.2)

/-- Removes the first stored key of message `n` of chain `id`, returning its message key. -/
def takeSkipped (id : S.ChainId) (n : Nat) : List (Skipped S) → Option (S.MsgKey × List (Skipped S))
  | [] => none
  | k :: ks =>
    if k.id = id ∧ k.n = n then some (k.key, ks)
    else (takeSkipped id n ks).map fun p => (p.1, k :: p.2)

/-! ## State and errors -/

inductive Error where
  | notReady
  | tooManySkipped
  | duplicateMessage
  | decryptionFailed
  | kem (e : KEMError)

/-- One side of a session. `send` is the sending chain key and the ciphertext every header of the
chain repeats. -/
structure Ratchet (S : Suite) where
  maxSkip : Nat
  ad : ByteArray
  rk : S.RootKey
  self : OwnKey S.kem
  peer : Option S.kem.PublicKey
  send : Option (S.ChainKey × S.kem.Ciphertext)
  recv : Option (Receiving S)
  ns : Nat
  nr : Nat
  pn : Nat
  skipped : List (Skipped S)

/-- `skip(upto)`: fails beyond `max_skip`; otherwise, if there is a receiving chain, the keys of
messages `nr` up to `upto`, the chain advanced past them, and the new position. -/
def skip (maxSkip : Nat) (recv : Option (Receiving S)) (nr upto : Nat) :
    Except Error (Option (Receiving S) × Nat × List (Skipped S)) :=
  if nr + maxSkip < upto then .error .tooManySkipped
  else match recv with
    | none => .ok (none, nr, [])
    | some ch =>
      let ks := chainKeys ch.id ch.ck nr (upto - nr)
      .ok (some ⟨ks.1, ch.id⟩, max nr upto, ks.2)

/-- `K.Decaps`. Decapsulation draws no randomness; the state is the KEM's interface's. -/
def decapsulate (sk : S.kem.PrivateKey) (ct : S.kem.Ciphertext) : Except Error S.kem.Plaintext :=
  match S.kem.decap sk ct (S.kem.stateFromSeed (Vector.replicate 32 0)) with
  | .ok k _ => .ok k
  | .error e _ => .error (.kem e)

/-- `RATCHET_KEYS(rk, pk_peer, r)`: a fresh key pair and an encapsulation to `peer`, both seeded
by the hedge of `r` with `rk`. -/
def ratchetKeys (rk : S.RootKey) (peer : S.kem.PublicKey) (r : S.Rand) :
    Except Error (OwnKey S.kem × S.kem.Ciphertext × S.kem.Plaintext) :=
  match S.kem.generate (S.kem.stateFromSeed (S.hedge r rk).1) with
  | .error e _ => .error (.kem e)
  | .ok ⟨pk, sk, h⟩ _ =>
    match S.kem.encap peer (S.kem.stateFromSeed (S.hedge r rk).2) with
    | .error e _ => .error (.kem e)
    | .ok (ct, ss) _ => .ok (⟨pk, sk, h⟩, ct, ss)

/-! ## Operations -/

/-- `init_initiator(SK, AD, pk_B0, r)`. -/
def initInitiator (maxSkip : Nat) (sk : S.SharedKey) (ad : ByteArray) (peer : S.kem.PublicKey)
    (r : S.Rand) : Except Error (Ratchet S) :=
  let rk₀ := S.kdfInit sk ad
  match ratchetKeys rk₀ peer r with
  | .error e => .error e
  | .ok (own, ct, ss) =>
    .ok { maxSkip, ad, rk := (S.kdfRK rk₀ ss).1, self := own, peer := some peer,
          send := some ((S.kdfRK rk₀ ss).2, ct), recv := none, ns := 0, nr := 0, pn := 0,
          skipped := [] }

/-- `init_responder(SK, AD, sk_B0)`. It cannot send until it has received. -/
def initResponder (maxSkip : Nat) (sk : S.SharedKey) (ad : ByteArray) (own : OwnKey S.kem) :
    Ratchet S :=
  { maxSkip, ad, rk := S.kdfInit sk ad, self := own, peer := none, send := none, recv := none,
    ns := 0, nr := 0, pn := 0, skipped := [] }

/-- `encrypt`: the next key of the sending chain. -/
def encrypt (st : Ratchet S) (pt : ByteArray) : Except Error (Message S × Ratchet S) :=
  match st.send with
  | none => .error .notReady
  | some (ck, ct) =>
    let h : Header S := ⟨st.pn, st.ns, st.self.pk, ct⟩
    .ok (⟨h, sealBody st.ad (S.kdfCK ck).2 h pt⟩,
      { st with send := some ((S.kdfCK ck).1, ct), ns := st.ns + 1 })

/-- Whether a header names the current peer key (compared as bytes, as hpqc does). -/
def Ratchet.isPeer (st : Ratchet S) (pk : S.kem.PublicKey) : Bool :=
  decide (st.peer.map S.kem.encodePublicKey = some (S.kem.encodePublicKey pk))

/-- `decrypt`: (1) a stored skipped key; (2) the current receiving chain; (3) a KEM ratchet step,
which decapsulates, starts the new receiving chain, and after the body has opened encapsulates to
the new peer key to start the next sending chain. On any error the state is unchanged. `r` is the
randomness path (3) draws. -/
def decrypt (st : Ratchet S) (m : Message S) (r : S.Rand) : Except Error (ByteArray × Ratchet S) :=
  let h := m.header
  match takeSkipped (S.chainId h.pk) h.n st.skipped with
  | some (mk, rest) =>
    match openBody st.ad mk h m.body with
    | some pt => .ok (pt, { st with skipped := rest })
    | none => .error .decryptionFailed
  | none =>
    if st.isPeer h.pk then
      if h.n < st.nr then .error .duplicateMessage else
      match skip st.maxSkip st.recv st.nr h.n with
      | .error e => .error e
      | .ok (none, _, _) => .error .decryptionFailed
      | .ok (some ch, nr, old) =>
        match openBody st.ad (S.kdfCK ch.ck).2 h m.body with
        | none => .error .decryptionFailed
        | some pt =>
          .ok (pt, { st with skipped := st.skipped ++ old,
                             recv := some ⟨(S.kdfCK ch.ck).1, ch.id⟩, nr := nr + 1 })
    else
      match skip st.maxSkip st.recv st.nr h.pn with
      | .error e => .error e
      | .ok (_, _, old) =>
      match decapsulate st.self.sk h.ct with
      | .error e => .error e
      | .ok ss =>
      let rk := (S.kdfRK st.rk ss).1
      match skip st.maxSkip (some ⟨(S.kdfRK st.rk ss).2, S.chainId h.pk⟩) 0 h.n with
      | .error e => .error e
      | .ok (none, _, _) => .error .decryptionFailed
      | .ok (some ch, nr, new) =>
        match openBody st.ad (S.kdfCK ch.ck).2 h m.body with
        | none => .error .decryptionFailed
        | some pt =>
        match ratchetKeys rk h.pk r with
        | .error e => .error e
        | .ok (own, ct, ss') =>
          .ok (pt, { st with
            rk := (S.kdfRK rk ss').1, self := own, peer := some h.pk,
            send := some ((S.kdfRK rk ss').2, ct), recv := some ⟨(S.kdfCK ch.ck).1, ch.id⟩,
            ns := 0, nr := nr + 1, pn := st.ns, skipped := st.skipped ++ old ++ new })

/-- The root key and peer key that `decrypt` hands to `RATCHET_KEYS`, when the message starts a new
peer chain. -/
def turnInput (st : Ratchet S) (m : Message S) : Option (S.RootKey × S.kem.PublicKey) :=
  match takeSkipped (S.chainId m.header.pk) m.header.n st.skipped with
  | some _ => none
  | none =>
    if st.isPeer m.header.pk then none else
    match decapsulate st.self.sk m.header.ct with
    | .ok ss => some ((S.kdfRK st.rk ss).1, m.header.pk)
    | .error _ => none

/-! ## Chain lemmas -/

@[simp] theorem chainAt_zero (ck : S.ChainKey) : chainAt S ck 0 = ck := rfl

theorem chainAt_succ (ck : S.ChainKey) (n : Nat) :
    chainAt S ck (n + 1) = (S.kdfCK (chainAt S ck n)).1 := rfl

/-- Skipping from position `nr` of a chain stores exactly the keys of messages `nr` to
`nr + c - 1`. -/
theorem chainKeys_chainAt (id : S.ChainId) (ck : S.ChainKey) (c : Nat) :
    ∀ nr, chainKeys id (chainAt S ck nr) nr c =
      (chainAt S ck (nr + c), (List.range' nr c).map fun j => ⟨id, j, msgKeyAt S ck j⟩) := by
  induction c with
  | zero => intro nr; rfl
  | succ c ih =>
    intro nr
    simp only [chainKeys, ← chainAt_succ, ih (nr + 1), List.range'_succ, List.map_cons,
      msgKeyAt, Nat.add_right_comm nr 1 c, Nat.add_assoc]

/-- What `takeSkipped` returns is a stored key of that message, and the rest of the store. -/
theorem takeSkipped_some {id : S.ChainId} {n : Nat} :
    ∀ {l : List (Skipped S)} {mk rest}, takeSkipped id n l = some (mk, rest) →
      ∃ k ∈ l, k.id = id ∧ k.n = n ∧ k.key = mk ∧ (∀ x ∈ rest, x ∈ l) ∧
        ∀ x ∈ l, (x.id = id ∧ x.n = n) ∨ x ∈ rest
  | [], _, _, h => by simp [takeSkipped] at h
  | k :: ks, mk, rest, h => by
    unfold takeSkipped at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨k, List.mem_cons_self, hk.1, hk.2, rfl, fun x hx => List.mem_cons_of_mem _ hx, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl hk
      · exact Or.inr hx
    · rename_i hk
      cases hks : takeSkipped id n ks with
      | none => simp [hks] at h
      | some p =>
        simp only [hks, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨k', hk', h1, h2, h3, h4, h5⟩ := takeSkipped_some hks
        refine ⟨k', List.mem_cons_of_mem _ hk', h1, h2, h3, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h4 x hx)
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inr List.mem_cons_self
          · rcases h5 x hx with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_of_mem _ h)

/-- `takeSkipped` finds nothing only when no key of that message is stored. -/
theorem takeSkipped_none {id : S.ChainId} {n : Nat} :
    ∀ {l : List (Skipped S)}, takeSkipped id n l = none → ∀ k ∈ l, ¬ (k.id = id ∧ k.n = n)
  | [], _, k, hk => by simp at hk
  | k :: ks, h, x, hx => by
    unfold takeSkipped at h
    split at h
    · simp at h
    · rename_i hk
      cases hks : takeSkipped id n ks with
      | none =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hk
        · exact takeSkipped_none hks x hx
      | some p => simp [hks] at h

end Cryptlib.Protocols.KDR
