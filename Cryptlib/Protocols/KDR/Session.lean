/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Ratchet

/-! # KDR sessions

A `Session` is the key schedule two honest parties share: the epochs so far, each made by one
KEM ratchet step, and how many messages each epoch's chain has sent. It is ghost state, used to
state what the two `Ratchet`s hold.

The latest step is a `Step` to the key pair of the epoch before it. A `Step` can only be built
with the proof that the receiver's private key opens its encapsulation, and an `OwnKey` carries
the proof that its private key opens encapsulations to its public key; so a session cannot be
written down unless the receiver of its latest step can follow it. When a step is taken
(`stepOf`), the new step's proof is the receiver's `OwnKey` proof applied to the encapsulation,
and the receiver's decapsulation is the step's proof (`decapsulate_latest`): the two parties'
agreement on each KEM secret, and so on each root and chain key, comes from composing these
types, with no argument about the KEM beyond them. What remains for correctness is the
bookkeeping of receiving positions and stored skipped keys, an invariant (`Session.Inv`).

Epoch `e`'s sender is the initiator when `e` is odd. Epoch 0 is the responder's handshake key
pair and `RK0`. With `L` epochs after it, the party that made epoch `L` holds `stateOf L` and the
other holds `stateOf (L - 1)`; each differs from the schedule only in its receiving position and
its stored skipped keys. -/

namespace Cryptlib.Protocols.KDR

variable {S : Suite}

/-- Epoch `e` of a session: the key pair its sender generated, the root key after it, its chain
key, and the ciphertext its headers carry. Epoch 0's chain key and ciphertext are never used. -/
structure Epoch (S : Suite) where
  own : OwnKey S.kem
  rk : S.RootKey
  ck : S.ChainKey
  ct : S.kem.Ciphertext

/-- A KEM ratchet step to the key pair `to`: the sender's new key pair, and an encapsulation that
`to` opens. -/
structure Step (S : Suite) (to : OwnKey S.kem) where
  own : OwnKey S.kem
  ct : S.kem.Ciphertext
  ss : S.kem.Plaintext
  opens : Cryptlib.Primitives.KEM.KEM.IsEncapsulation S.kem to.sk ct ss

/-- A session's shared key schedule. `older`, `cur` and the epoch `step` makes are epochs
`0 … L`. `label i` is the epoch and position of the `i`th message sent. -/
structure Session (S : Suite) where
  ad : ByteArray
  older : List (Epoch S)
  cur : Epoch S
  step : Step S cur.own
  sent : Nat → Nat
  label : Nat → Nat × Nat

namespace Session

variable (G : Session S)

/-- The number of the latest epoch. -/
def L : Nat := G.older.length + 1

/-- The latest epoch, which `step` made: its root and chain keys are `KDF_RK` of the previous
root key and the step's secret. -/
def latest : Epoch S :=
  ⟨G.step.own, (S.kdfRK G.cur.rk G.step.ss).1, (S.kdfRK G.cur.rk G.step.ss).2, G.step.ct⟩

def epochs : List (Epoch S) := G.older ++ [G.cur, G.latest]

/-- Epoch `e`, for `e ≤ L`. -/
def ep (e : Nat) : Epoch S := G.epochs[e]?.getD G.cur

/-- The public key of epoch `e`. -/
def pk (e : Nat) : S.kem.PublicKey := (G.ep e).own.pk

/-- The key of message `n` of epoch `e`. -/
def msgKey (e n : Nat) : S.MsgKey := msgKeyAt S (G.ep e).ck n

/-- Message `n` of epoch `e` as a stored skipped key. -/
def key (e n : Nat) : Skipped S := ⟨S.chainId (G.pk e), n, G.msgKey e n⟩

/-- The header of message `n` of epoch `e`. Its `pn` is the length of the sender's previous chain,
epoch `e - 2`. -/
def header (e n : Nat) : Header S := ⟨G.sent (e - 2), n, G.pk e, (G.ep e).ct⟩

/-- Message `n` of epoch `e` with plaintext `pt`. -/
def msg (e n : Nat) (pt : ByteArray) : Message S :=
  ⟨G.header e n, sealBody G.ad (G.msgKey e n) (G.header e n) pt⟩

/-- The state of the party that made epoch `e`, at receiving position `nr` and with stored keys
`store`. Its receiving chain is epoch `e - 1`. -/
def stateOf (e maxSkip nr : Nat) (store : List (Skipped S)) : Ratchet S where
  maxSkip := maxSkip
  ad := G.ad
  rk := (G.ep e).rk
  self := (G.ep e).own
  peer := if e = 0 then none else some (G.pk (e - 1))
  send := if e = 0 then none else some (chainAt S (G.ep e).ck (G.sent e), (G.ep e).ct)
  recv := if e ≤ 1 then none else
    some ⟨chainAt S (G.ep (e - 1)).ck nr, S.chainId (G.pk (e - 1))⟩
  ns := G.sent e
  nr := nr
  pn := G.sent (e - 2)
  skipped := store

/-- The session after the step `st` from the latest epoch. -/
def turn (st : Step S G.latest.own) : Session S where
  ad := G.ad
  older := G.older ++ [G.cur]
  cur := G.latest
  step := st
  sent := G.sent
  label := G.label

/-- The session after a message of epoch `e` is sent as the `i`th message. -/
def sendIn (e i : Nat) : Session S :=
  { G with sent := fun j => if j = e then G.sent e + 1 else G.sent j,
           label := fun j => if j = i then (e, G.sent e) else G.label j }

/-! ## Epoch lookups -/

theorem L_pos : 1 ≤ G.L := Nat.le_add_left 1 _

theorem ep_L : G.ep G.L = G.latest := by
  simp [ep, epochs, L]

theorem ep_L_sub_one : G.ep (G.L - 1) = G.cur := by
  simp [ep, epochs, L]

theorem turn_L (st : Step S G.latest.own) : (G.turn st).L = G.L + 1 := by
  simp [turn, L]

theorem turn_epochs (st : Step S G.latest.own) :
    (G.turn st).epochs = G.epochs ++ [(G.turn st).latest] := by
  simp [turn, epochs]

theorem turn_ep (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) :
    (G.turn st).ep e = G.ep e := by
  have hlen : e < G.epochs.length := by simp [epochs, L] at he ⊢; omega
  simp only [ep, turn_epochs, List.getElem?_append_left hlen, List.getElem?_eq_getElem hlen,
    Option.getD_some]

theorem turn_ep_L (st : Step S G.latest.own) :
    (G.turn st).ep (G.L + 1) = (G.turn st).latest := by
  rw [← turn_L, ep_L]

theorem turn_pk (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) :
    (G.turn st).pk e = G.pk e := by
  simp only [pk, turn_ep G st he]

theorem turn_msgKey (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) (n : Nat) :
    (G.turn st).msgKey e n = G.msgKey e n := by
  simp only [msgKey, turn_ep G st he]

theorem turn_key (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) (n : Nat) :
    (G.turn st).key e n = G.key e n := by
  simp only [key, turn_pk G st he, turn_msgKey G st he]

theorem turn_msg (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) (n : Nat)
    (pt : ByteArray) : (G.turn st).msg e n pt = G.msg e n pt := by
  simp only [msg, header, turn_msgKey G st he, turn_pk G st he, turn_ep G st he]
  rfl

theorem turn_stateOf (st : Step S G.latest.own) {e : Nat} (he : e ≤ G.L) (ms nr : Nat)
    (store : List (Skipped S)) : (G.turn st).stateOf e ms nr store = G.stateOf e ms nr store := by
  simp only [stateOf, pk, turn_ep G st he, turn_ep G st (Nat.le_trans (Nat.sub_le e 1) he)]
  rfl

/-- The step's secret comes from the KEM: the latest epoch's ciphertext opens to it. -/
theorem decapsulate_latest :
    decapsulate (S := S) G.cur.own.sk G.latest.ct = .ok G.step.ss := by
  obtain ⟨t, ht⟩ := G.step.opens (S.kem.stateFromSeed (Vector.replicate 32 0))
  simp only [decapsulate, latest]
  exact (by rw [show S.kem.decap G.cur.own.sk G.step.ct _ = _ from ht])

@[simp] theorem sendIn_ep (c i e : Nat) : (G.sendIn c i).ep e = G.ep e := rfl
@[simp] theorem sendIn_pk (c i e : Nat) : (G.sendIn c i).pk e = G.pk e := rfl
@[simp] theorem sendIn_msgKey (c i e n : Nat) : (G.sendIn c i).msgKey e n = G.msgKey e n := rfl
@[simp] theorem sendIn_key (c i e n : Nat) : (G.sendIn c i).key e n = G.key e n := rfl
@[simp] theorem sendIn_L (c i : Nat) : (G.sendIn c i).L = G.L := rfl
@[simp] theorem sendIn_ad (c i : Nat) : (G.sendIn c i).ad = G.ad := rfl
theorem sendIn_sent (c i e : Nat) :
    (G.sendIn c i).sent e = if e = c then G.sent c + 1 else G.sent e := rfl
theorem sendIn_label (c i j : Nat) :
    (G.sendIn c i).label j = if j = i then (c, G.sent c) else G.label j := rfl

end Session

/-! ## The receiving side -/

/-- Message `n` of epoch `e` is behind position `nr` of receiving chain `r`. -/
def Below (r nr e n : Nat) : Prop := e < r ∨ (e = r ∧ n < nr)

/-- One message of the network: its sender (`true` for the initiator), the message, its plaintext,
and whether it has been delivered. -/
structure Packet (S : Suite) where
  src : Bool
  msg : Message S
  pt : ByteArray
  delivered : Bool

/-- The receiving side of the party that made epoch `c`, at position `nr` of its receiving chain
(epoch `c - 1`), with stored keys `store`. The peer's epochs are those of the other parity.
`store` holds only keys of the peer's messages behind the position, and holds every one of them
not yet delivered; every delivered message of the peer is behind the position. -/
structure Session.RecvOK (G : Session S) (net : List (Packet S)) (c nr : Nat)
    (store : List (Skipped S)) : Prop where
  sound : ∀ k ∈ store, ∃ e n, 1 ≤ e ∧ e % 2 ≠ c % 2 ∧ Below (c - 1) nr e n ∧ k = G.key e n
  complete : ∀ i p e n, net[i]? = some p → G.label i = (e, n) → p.delivered = false →
    e % 2 ≠ c % 2 → Below (c - 1) nr e n → G.key e n ∈ store
  frontier : ∀ i p e n, net[i]? = some p → G.label i = (e, n) → p.delivered = true →
    e % 2 ≠ c % 2 → Below (c - 1) nr e n
  pos : nr ≤ G.sent (c - 1)

/-- The world of two honest parties: the initiator, the responder, every message sent so far, and
the chain names of every key pair generated so far. -/
structure World (S : Suite) where
  ini : Ratchet S
  res : Ratchet S
  net : List (Packet S)
  ids : List S.ChainId

namespace World

/-- The initiator for `true`, the responder for `false`. -/
def party (w : World S) : Bool → Ratchet S
  | true => w.ini
  | false => w.res

def setParty (w : World S) : Bool → Ratchet S → World S
  | true, st => { w with ini := st }
  | false, st => { w with res := st }

@[simp] theorem setParty_party (w : World S) (b : Bool) (st : Ratchet S) :
    (w.setParty b st).party b = st := by cases b <;> rfl

@[simp] theorem setParty_party_not (w : World S) (b : Bool) (st : Ratchet S) :
    (w.setParty b st).party (!b) = w.party (!b) := by cases b <;> rfl

@[simp] theorem setParty_net (w : World S) (b : Bool) (st : Ratchet S) :
    (w.setParty b st).net = w.net := by cases b <;> rfl

@[simp] theorem setParty_ids (w : World S) (b : Bool) (st : Ratchet S) :
    (w.setParty b st).ids = w.ids := by cases b <;> rfl

/-- Replacing the network and the log leaves the parties. -/
@[simp] theorem party_mk (w : World S) (net : List (Packet S)) (ids : List S.ChainId) (b : Bool) :
    World.party ⟨w.ini, w.res, net, ids⟩ b = w.party b := by cases b <;> rfl

end World

/-- What the two parties hold, against the session `G`: the party that made the latest epoch is
at `stateOf L`, the other at `stateOf (L - 1)`, each with a consistent receiving side (the party
that made epoch `c` is the initiator when `c` is odd); every message sent is a message of the
session, labelled once; and the chain names of the session's key pairs are distinct and logged. -/
structure Session.Inv (G : Session S) (w : World S) : Prop where
  party : ∀ c, (c = G.L ∨ c = G.L - 1) → ∃ ms nr store,
    w.party (c % 2 == 1) = G.stateOf c ms nr store ∧ G.RecvOK w.net c nr store
  pkt : ∀ i p, w.net[i]? = some p → ∃ e n, G.label i = (e, n) ∧ 1 ≤ e ∧ e ≤ G.L ∧
    n < G.sent e ∧ p.src = (e % 2 == 1) ∧ p.msg = G.msg e n p.pt
  inj : ∀ i j p q, w.net[i]? = some p → w.net[j]? = some q → G.label i = G.label j → i = j
  sent0 : G.sent 0 = 0
  sentHi : ∀ e, G.L < e → G.sent e = 0
  nodup : ∀ e e', e ≤ G.L → e' ≤ G.L → S.chainId (G.pk e) = S.chainId (G.pk e') → e = e'
  ids : ∀ e ≤ G.L, S.chainId (G.pk e) ∈ w.ids

end Cryptlib.Protocols.KDR
