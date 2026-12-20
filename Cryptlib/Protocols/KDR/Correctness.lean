/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Session

/-! # KDR functional correctness

Two honest parties start a session (`World.init`) and then, in any order, send messages
(`World.send`) and deliver any sent, undelivered message to its receiver (`World.deliver`).
`Reachable.decrypt_ok`: every such delivery decrypts to the plaintext that was sent, provided the
message is within the receiver's `max_skip` window (`SkipOK`), and, when it starts a KEM ratchet
step, the randomness the receiver draws is good (`GoodKeys`: `RATCHET_KEYS` succeeds, from a
`Reliable` encapsulation state, with a key pair whose chain name is new). Messages may be
delivered in any order or never; each is delivered at most once (replays are not modelled).

The proof is one invariant, `Session.Inv`, that each operation preserves; any schedule of
operations then preserves it by induction. The step lemmas use the KEM's correctness only through
the proofs that `OwnKey` and `Step` carry, and the AEAD's only through `decrypt_encrypt`. -/

namespace Cryptlib.Protocols.KDR

variable {S : Suite}

/-! ## Hypotheses on a run -/

/-- `decrypt` stays within `max_skip`: the message's key is stored; or it is on the current
receiving chain at most `max_skip` past the receiver's position; or it starts a ratchet step whose
previous chain ended at most `max_skip` past that position and which is itself at most `max_skip`
along its new chain. -/
def SkipOK (st : Ratchet S) (h : Header S) : Prop :=
  (takeSkipped (S.chainId h.pk) h.n st.skipped).isSome ∨
    (st.isPeer h.pk = true ∧ h.n ≤ st.nr + st.maxSkip) ∨
    (st.isPeer h.pk = false ∧ h.pn ≤ st.nr + st.maxSkip ∧ h.n ≤ st.maxSkip)

/-- Good randomness `r` for a ratchet step from root key `rk` to `peer`: the encapsulation seed is
`Reliable` (always so for a perfectly correct KEM), `RATCHET_KEYS` succeeds, and the new key pair's
chain name is none of `ids`. -/
def GoodKeys (ids : List S.ChainId) (rk : S.RootKey) (peer : S.kem.PublicKey) (r : S.Rand) :
    Prop :=
  S.kem.Reliable (S.kem.stateFromSeed (S.hedge r rk).2) ∧
    ∃ own ct ss, ratchetKeys rk peer r = .ok (own, ct, ss) ∧ S.chainId own.pk ∉ ids

/-! ## Runs -/

namespace World

/-- Both parties' initial states, from the handshake's shared secret and associated data and the
responder's first key pair. `none` if the initiator's `RATCHET_KEYS` fails. -/
def init (msI msR : Nat) (sk : S.SharedKey) (ad : ByteArray) (key₀ : OwnKey S.kem) (r : S.Rand) :
    Option (World S) :=
  match initInitiator msI sk ad key₀.pk r with
  | .ok a => some { ini := a, res := initResponder msR sk ad key₀, net := [],
                    ids := [S.chainId key₀.pk, S.chainId a.self.pk] }
  | .error _ => none

/-- Party `src` encrypts `pt`; on success the message joins the network. -/
def send (w : World S) (src : Bool) (pt : ByteArray) : World S :=
  match encrypt (w.party src) pt with
  | .ok (m, st) => { w.setParty src st with net := w.net ++ [⟨src, m, pt, false⟩] }
  | .error _ => w

/-- The `i`th message is handed to its receiver, which decrypts it with randomness `r`; on success
the receiver's state is updated and the message is marked delivered. -/
def deliver (w : World S) (i : Nat) (r : S.Rand) : World S :=
  match w.net[i]? with
  | none => w
  | some p =>
    match decrypt (w.party (!p.src)) p.msg r with
    | .ok (_, st) => { w.setParty (!p.src) st with
        net := w.net.set i { p with delivered := true }, ids := w.ids ++ [S.chainId st.self.pk] }
    | .error _ => w

end World

/-- The worlds a run can reach: an initialization with good randomness, then any sends, and any
deliveries of undelivered messages whose ratchet steps, if any, draw good randomness. A delivery
outside the receiver's `max_skip` window fails and changes nothing (`deliver_of_not_skipOK`). -/
inductive Reachable : World S → Prop
  | init {msI msR : Nat} {sk : S.SharedKey} {ad : ByteArray} {key₀ : OwnKey S.kem} {r : S.Rand}
      {w : World S} :
      World.init msI msR sk ad key₀ r = some w →
      GoodKeys [S.chainId key₀.pk] (S.kdfInit sk ad) key₀.pk r → Reachable w
  | send {w : World S} (src : Bool) (pt : ByteArray) : Reachable w → Reachable (w.send src pt)
  | deliver {w : World S} {i : Nat} {p : Packet S} (r : S.Rand) : Reachable w →
      w.net[i]? = some p → p.delivered = false →
      (∀ rk pk, turnInput (w.party (!p.src)) p.msg = some (rk, pk) → GoodKeys w.ids rk pk r) →
      Reachable (w.deliver i r)

/-! ## Lemmas on the operations -/

/-- Outside the `max_skip` window, `decrypt` fails. -/
theorem decrypt_error_of_not_skipOK {st : Ratchet S} {m : Message S} {r : S.Rand}
    (h : ¬ SkipOK st m.header) : ∃ e, decrypt st m r = .error e := by
  simp only [SkipOK, not_or, not_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  have htake : takeSkipped (S.chainId m.header.pk) m.header.n st.skipped = none := by
    cases hh : takeSkipped (S.chainId m.header.pk) m.header.n st.skipped with
    | none => rfl
    | some _ => simp [hh] at h1
  cases hp : st.isPeer m.header.pk
  · by_cases hpn : m.header.pn ≤ st.nr + st.maxSkip
    · have hn : st.maxSkip < m.header.n := by have := h3 hp hpn; omega
      have hsk2 : ∀ rc, skip (S := S) st.maxSkip rc 0 m.header.n = .error .tooManySkipped := by
        intro rc; simp only [skip, show 0 + st.maxSkip < m.header.n by omega, ↓reduceIte]
      simp only [decrypt, htake, hp, Bool.false_eq_true, ↓reduceIte, hsk2]
      split <;> try exact ⟨_, rfl⟩
      split <;> exact ⟨_, rfl⟩
    · have hsk1 : skip (S := S) st.maxSkip st.recv st.nr m.header.pn = .error .tooManySkipped := by
        simp only [skip, show st.nr + st.maxSkip < m.header.pn by omega, ↓reduceIte]
      simp only [decrypt, htake, hp, Bool.false_eq_true, ↓reduceIte, hsk1]
      exact ⟨_, rfl⟩
  · have hsk : skip (S := S) st.maxSkip st.recv st.nr m.header.n = .error .tooManySkipped := by
      have := h2 hp
      simp only [skip, show st.nr + st.maxSkip < m.header.n by omega, ↓reduceIte]
    simp only [decrypt, htake, hp, ↓reduceIte, hsk]
    split <;> exact ⟨_, rfl⟩

/-- A delivery outside the receiver's `max_skip` window leaves the world unchanged. -/
theorem deliver_of_not_skipOK {w : World S} {i : Nat} {p : Packet S} (hp : w.net[i]? = some p)
    (h : ¬ SkipOK (w.party (!p.src)) p.msg.header) (r : S.Rand) : w.deliver i r = w := by
  obtain ⟨e, he⟩ := decrypt_error_of_not_skipOK (r := r) h
  simp only [World.deliver, hp, he]

theorem skip_chain (ms nr upto : Nat) (hle : upto ≤ nr + ms) (ck : S.ChainKey) (id : S.ChainId) :
    skip ms (some ⟨chainAt S ck nr, id⟩) nr upto =
      .ok (some ⟨chainAt S ck (max nr upto), id⟩, max nr upto,
        (List.range' nr (upto - nr)).map fun j => ⟨id, j, msgKeyAt S ck j⟩) := by
  have h : ¬ nr + ms < upto := by omega
  have h' : nr + (upto - nr) = max nr upto := by omega
  simp only [skip, h, ↓reduceIte, chainKeys_chainAt, h']

theorem skip_none (ms nr upto : Nat) (hle : upto ≤ nr + ms) :
    skip (S := S) ms none nr upto = .ok (none, nr, []) := by
  have h : ¬ nr + ms < upto := by omega
  simp only [skip, h, ↓reduceIte]

theorem ratchetKeys_encap {rk : S.RootKey} {peer : S.kem.PublicKey} {r : S.Rand}
    {own : OwnKey S.kem} {ct : S.kem.Ciphertext} {ss : S.kem.Plaintext}
    (h : ratchetKeys rk peer r = .ok (own, ct, ss)) :
    ∃ s', S.kem.encap peer (S.kem.stateFromSeed (S.hedge r rk).2) = .ok (ct, ss) s' := by
  unfold ratchetKeys at h
  revert h
  cases S.kem.generate (S.kem.stateFromSeed (S.hedge r rk).1) with
  | error e s => intro h; cases h
  | ok v s =>
    obtain ⟨pk, sk, hv⟩ := v
    cases he : S.kem.encap peer (S.kem.stateFromSeed (S.hedge r rk).2) with
    | error e s' => intro h; cases h
    | ok v' s' =>
      obtain ⟨ct', ss'⟩ := v'
      intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨s', rfl⟩

/-- A good ratchet step is a `Step` to the peer key pair it encapsulated to. -/
def stepOf {to : OwnKey S.kem} {rk : S.RootKey} {r : S.Rand} {own : OwnKey S.kem}
    {ct : S.kem.Ciphertext} {ss : S.kem.Plaintext}
    (hrel : S.kem.Reliable (S.kem.stateFromSeed (S.hedge r rk).2))
    (h : ratchetKeys rk to.pk r = .ok (own, ct, ss)) : Step S to :=
  ⟨own, ct, ss, by
    obtain ⟨s', hs⟩ := ratchetKeys_encap h
    exact to.valid _ hrel ct ss s' hs⟩

theorem isPeer_true {st : Ratchet S} {pk pk' : S.kem.PublicKey} (h : st.peer = some pk) :
    st.isPeer pk' = decide (S.kem.encodePublicKey pk = S.kem.encodePublicKey pk') := by
  simp [Ratchet.isPeer, h]

theorem isPeer_none {st : Ratchet S} {pk' : S.kem.PublicKey} (h : st.peer = none) :
    st.isPeer pk' = false := by
  simp [Ratchet.isPeer, h]

/-! ## The receiving side -/

namespace Session

variable (G : Session S)

section Fields
variable (e ms nr : Nat) (store : List (Skipped S))
@[simp] theorem stateOf_skipped : (G.stateOf e ms nr store).skipped = store := rfl
@[simp] theorem stateOf_nr : (G.stateOf e ms nr store).nr = nr := rfl
@[simp] theorem stateOf_maxSkip : (G.stateOf e ms nr store).maxSkip = ms := rfl
@[simp] theorem stateOf_ad : (G.stateOf e ms nr store).ad = G.ad := rfl
@[simp] theorem stateOf_ns : (G.stateOf e ms nr store).ns = G.sent e := rfl
@[simp] theorem stateOf_rk : (G.stateOf e ms nr store).rk = (G.ep e).rk := rfl
@[simp] theorem stateOf_self : (G.stateOf e ms nr store).self = (G.ep e).own := rfl
end Fields

theorem getElem?_set_of {net : List (Packet S)} {i j : Nat} {p q : Packet S}
    (hp : net[i]? = some p) : (net.set i q)[j]? = if j = i then some q else net[j]? := by
  have hi : i < net.length := (List.getElem?_eq_some_iff.1 hp).1
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hj, List.getElem?_set_ne (Ne.symm hj)]

/-- The receiving side carries over to a session and network that agree with the old ones on
the keys behind the position and on the peer's messages, except for new messages that are not
behind it. -/
theorem RecvOK.transport {G G' : Session S} {net net' : List (Packet S)} {c nr : Nat}
    {store : List (Skipped S)} (h : G.RecvOK net c nr store)
    (hkey : ∀ e n, e ≤ c - 1 → G'.key e n = G.key e n)
    (hsent : G.sent (c - 1) ≤ G'.sent (c - 1))
    (hnet : ∀ i q e n, net'[i]? = some q → G'.label i = (e, n) → e % 2 ≠ c % 2 →
      (∃ p, net[i]? = some p ∧ G.label i = (e, n) ∧ p.delivered = q.delivered) ∨
      (q.delivered = false ∧ ¬ Below (c - 1) nr e n)) :
    G'.RecvOK net' c nr store where
  sound k hk := by
    obtain ⟨e, n, h1, h2, h3, rfl⟩ := h.sound k hk
    refine ⟨e, n, h1, h2, h3, (hkey e n ?_).symm⟩
    unfold Below at h3; omega
  complete i q e n hq hl hd hpar hb := by
    rcases hnet i q e n hq hl hpar with ⟨p, hp, hl', hd'⟩ | ⟨-, hnb⟩
    · rw [hkey e n (by unfold Below at hb; omega)]
      exact h.complete i p e n hp hl' (hd' ▸ hd) hpar hb
    · exact absurd hb hnb
  frontier i q e n hq hl hd hpar := by
    rcases hnet i q e n hq hl hpar with ⟨p, hp, hl', hd'⟩ | ⟨hd', -⟩
    · exact h.frontier i p e n hp hl' (hd' ▸ hd) hpar
    · rw [hd] at hd'; cases hd'
  pos := Nat.le_trans h.pos hsent

/-- A message whose epoch is behind the receiving chain or on it: it opens with a stored key
(path 1) or with the current receiving chain (path 2), and the receiving side stays consistent. -/
theorem recv_old {net : List (Packet S)} {c ms nr : Nat} {store : List (Skipped S)}
    (hR : G.RecvOK net c nr store) (hcL : c ≤ G.L)
    (hnodup : ∀ e e', e ≤ G.L → e' ≤ G.L → S.chainId (G.pk e) = S.chainId (G.pk e') → e = e')
    (hinj : ∀ i j p q, net[i]? = some p → net[j]? = some q → G.label i = G.label j → i = j)
    {i : Nat} {p : Packet S} {e n : Nat} (hp : net[i]? = some p) (hl : G.label i = (e, n))
    (hd : p.delivered = false) (he1 : 1 ≤ e) (hec : e ≤ c - 1) (hpar : e % 2 ≠ c % 2)
    (hn : n < G.sent e) (hskip : SkipOK (G.stateOf c ms nr store) (G.header e n))
    (r : S.Rand) :
    ∃ nr' store', decrypt (G.stateOf c ms nr store) (G.msg e n p.pt) r =
        .ok (p.pt, G.stateOf c ms nr' store') ∧
      G.RecvOK (net.set i { p with delivered := true }) c nr' store' := by
  have hset := fun j => getElem?_set_of (q := { p with delivered := true }) (j := j) hp
  cases htake : takeSkipped (S.chainId (G.pk e)) n store with
  | some res =>
    -- Path 1: the stored key is message `n` of epoch `e`.
    obtain ⟨mk, rest⟩ := res
    obtain ⟨k, hk, hkid, hkn, hkmk, hrest, hcover⟩ := takeSkipped_some htake
    obtain ⟨e', n', -, -, hb', rfl⟩ := hR.sound k hk
    simp only [key] at hkid hkn hkmk
    subst hkn
    have he' : e' = e := hnodup e' e (by unfold Below at hb'; omega) (by omega) hkid
    subst he'
    refine ⟨nr, rest, ?_, ?_⟩
    · simp only [decrypt, msg, header, stateOf_skipped, stateOf_ad, pk] at htake ⊢
      simp only [htake, ← hkmk, openBody_sealBody]
      rfl
    · refine ⟨fun x hx => hR.sound x (hrest x hx), ?_, ?_, hR.pos⟩
      · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂ hb₂
        rw [hset j] at hq
        split at hq
        · simp only [Option.some.injEq] at hq; subst hq; cases hd₂
        · rename_i hji
          rcases hcover _ (hR.complete j q e₂ n₂ hq hl₂ hd₂ hpar₂ hb₂) with ⟨hid, hn₂⟩ | hmem
          · simp only [key] at hid hn₂
            have := hnodup e₂ e' (by unfold Below at hb₂; omega) (by unfold Below at hb'; omega) hid
            subst this; subst hn₂
            exact absurd (hinj j i q p hq hp (hl₂.trans hl.symm)) hji
          · exact hmem
      · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂
        rw [hset j] at hq
        split at hq
        · rename_i hji; subst hji
          rw [hl] at hl₂
          simp only [Prod.mk.injEq] at hl₂
          obtain ⟨rfl, rfl⟩ := hl₂
          exact hb'
        · exact hR.frontier j q e₂ n₂ hq hl₂ hd₂ hpar₂
  | none =>
    -- Path 2: not stored, so on the current chain at or past the position.
    have hnb : ¬ Below (c - 1) nr e n := fun hb =>
      takeSkipped_none htake _ (hR.complete i p e n hp hl hd hpar hb) ⟨rfl, rfl⟩
    have hec' : e = c - 1 := by unfold Below at hnb; omega
    have hnr : nr ≤ n := by unfold Below at hnb; omega
    have hc2 : 2 ≤ c := by omega
    subst hec'
    have hpeer : (G.stateOf c ms nr store).isPeer (G.pk (c - 1)) = true := by
      rw [isPeer_true (pk := G.pk (c - 1)) (by simp [stateOf]; omega)]
      simp
    have hle : n ≤ nr + ms := by
      rcases hskip with h | ⟨-, h⟩ | ⟨h, -⟩
      · simp [header, stateOf, htake] at h
      · simpa [stateOf, header] using h
      · simp [header, hpeer] at h
    have hrecv : (G.stateOf c ms nr store).recv =
        some ⟨chainAt S (G.ep (c - 1)).ck nr, S.chainId (G.pk (c - 1))⟩ := by
      simp [stateOf]; omega
    have hmax : max nr n = n := by omega
    refine ⟨n + 1, store ++ (List.range' nr (n - nr)).map
      (fun j => ⟨S.chainId (G.pk (c - 1)), j, msgKeyAt S (G.ep (c - 1)).ck j⟩), ?_, ?_⟩
    · have hsk := skip_chain (S := S) ms nr n hle (G.ep (c - 1)).ck (S.chainId (G.pk (c - 1)))
      rw [hmax] at hsk
      have hnlt : ¬ n < nr := by omega
      simp only [decrypt, msg, header, stateOf_skipped, stateOf_nr, stateOf_maxSkip, stateOf_ad,
        htake, hpeer, ↓reduceIte, hnlt, hrecv, hsk, msgKey, msgKeyAt, openBody_sealBody]
      simp only [stateOf, Nat.not_le.2 (show 1 < c by omega), ↓reduceIte, chainAt_succ]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨e₂, n₂, h1, h2, h3, rfl⟩ := hR.sound k hk
          exact ⟨e₂, n₂, h1, h2, by unfold Below at h3 ⊢; omega, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
          rw [List.mem_range'_1] at hj
          exact ⟨c - 1, j, he1, hpar, by unfold Below; omega, rfl⟩
      · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂ hb₂
        rw [hset j] at hq
        split at hq
        · simp only [Option.some.injEq] at hq; subst hq; cases hd₂
        · rename_i hji
          by_cases hold : Below (c - 1) nr e₂ n₂
          · exact List.mem_append_left _ (hR.complete j q e₂ n₂ hq hl₂ hd₂ hpar₂ hold)
          · have h1 : e₂ = c - 1 := by unfold Below at hb₂ hold; omega
            have h2 : nr ≤ n₂ := by unfold Below at hb₂ hold; omega
            have h3 : n₂ ≠ n := fun h => hji (hinj j i q p hq hp (by rw [hl₂, hl, h1, h]))
            subst h1
            refine List.mem_append_right _ (List.mem_map.2 ⟨n₂, ?_, rfl⟩)
            rw [List.mem_range'_1]
            unfold Below at hb₂; omega
      · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂
        rw [hset j] at hq
        split at hq
        · rename_i hji; subst hji
          rw [hl] at hl₂
          simp only [Prod.mk.injEq] at hl₂
          obtain ⟨rfl, rfl⟩ := hl₂
          unfold Below; omega
        · have := hR.frontier j q e₂ n₂ hq hl₂ hd₂ hpar₂
          unfold Below at this ⊢; omega
      · show n + 1 ≤ G.sent (c - 1); omega

/-- `decrypt`'s path (3), the KEM ratchet step, once each of its steps is known. -/
theorem decrypt_turn_eq {st : Ratchet S} {m : Message S} {r : S.Rand}
    {x : Option (Receiving S)} {y nr' : Nat} {old new : List (Skipped S)} {ss ss' : S.kem.Plaintext}
    {ch : Receiving S} {pt : ByteArray} {own : OwnKey S.kem} {ct : S.kem.Ciphertext}
    (htake : takeSkipped (S.chainId m.header.pk) m.header.n st.skipped = none)
    (hpeer : st.isPeer m.header.pk = false)
    (hsk1 : skip st.maxSkip st.recv st.nr m.header.pn = .ok (x, y, old))
    (hdec : decapsulate st.self.sk m.header.ct = .ok ss)
    (hsk2 : skip st.maxSkip (some ⟨(S.kdfRK st.rk ss).2, S.chainId m.header.pk⟩) 0 m.header.n =
      .ok (some ch, nr', new))
    (hopen : openBody st.ad (S.kdfCK ch.ck).2 m.header m.body = some pt)
    (hrk : ratchetKeys (S.kdfRK st.rk ss).1 m.header.pk r = .ok (own, ct, ss')) :
    decrypt st m r = .ok (pt, { st with
      rk := (S.kdfRK (S.kdfRK st.rk ss).1 ss').1, self := own, peer := some m.header.pk,
      send := some ((S.kdfRK (S.kdfRK st.rk ss).1 ss').2, ct),
      recv := some ⟨(S.kdfCK ch.ck).1, ch.id⟩, ns := 0, nr := nr' + 1, pn := st.ns,
      skipped := st.skipped ++ old ++ new }) := by
  simp only [decrypt, htake, hpeer, Bool.false_eq_true, ↓reduceIte, hsk1, hdec, hsk2, hopen, hrk]

/-- `turnInput` of path (3) is the root key after the receiving half and the new peer key. -/
theorem turnInput_turn_eq {st : Ratchet S} {m : Message S} {ss : S.kem.Plaintext}
    (htake : takeSkipped (S.chainId m.header.pk) m.header.n st.skipped = none)
    (hpeer : st.isPeer m.header.pk = false)
    (hdec : decapsulate st.self.sk m.header.ct = .ok ss) :
    turnInput st m = some ((S.kdfRK st.rk ss).1, m.header.pk) := by
  simp only [turnInput, htake, hpeer, Bool.false_eq_true, ↓reduceIte, hdec]

/-- The facts path (3) needs about the responder-side state `stateOf (L - 1)` and a message of
the latest epoch. -/
theorem turn_facts {net : List (Packet S)} {ms nr : Nat} {store : List (Skipped S)}
    (hR : G.RecvOK net (G.L - 1) nr store)
    (hnodup : ∀ e e', e ≤ G.L → e' ≤ G.L → S.chainId (G.pk e) = S.chainId (G.pk e') → e = e')
    (n : Nat) :
    takeSkipped (S.chainId (G.pk G.L)) n store = none ∧
      (G.stateOf (G.L - 1) ms nr store).isPeer (G.pk G.L) = false ∧
      decapsulate (G.stateOf (G.L - 1) ms nr store).self.sk (G.header G.L n).ct =
        .ok G.step.ss := by
  refine ⟨?_, ?_, ?_⟩
  · cases htake : takeSkipped (S.chainId (G.pk G.L)) n store with
    | none => rfl
    | some res =>
      obtain ⟨k, hk, hkid, -⟩ := takeSkipped_some htake
      obtain ⟨e', n', -, -, hb', rfl⟩ := hR.sound k hk
      have hL := G.L_pos
      unfold Below at hb'
      have := hnodup e' G.L (by omega) (Nat.le_refl _) hkid
      omega
  · by_cases hL : G.L - 1 = 0
    · exact isPeer_none (by simp [stateOf, hL])
    · rw [isPeer_true (pk := G.pk (G.L - 1 - 1)) (by simp [stateOf, hL])]
      simp only [decide_eq_false_iff_not]
      intro h
      have := hnodup _ _ (by omega) (Nat.le_refl _) (congrArg S.hashPk h)
      omega
  · simp only [stateOf_self, header, ep_L_sub_one, ep_L]
    exact G.decapsulate_latest

theorem parity_succ (L : Nat) : ((L + 1) % 2 == 1) = !(L % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one L with h | h <;> simp [Nat.add_mod, h]

/-- A message of the latest epoch, at the party that has not yet seen that epoch: path (3), the
KEM ratchet step. It opens; the receiver becomes the party that made the next epoch, whose step
is a `Step` to the latest epoch's key pair; and its receiving side is consistent. -/
theorem recv_turn {net : List (Packet S)} {ms nr : Nat} {store : List (Skipped S)}
    (hR : G.RecvOK net (G.L - 1) nr store)
    (hnodup : ∀ e e', e ≤ G.L → e' ≤ G.L → S.chainId (G.pk e) = S.chainId (G.pk e') → e = e')
    (hinj : ∀ i j p q, net[i]? = some p → net[j]? = some q → G.label i = G.label j → i = j)
    (hlab : ∀ i p e n, net[i]? = some p → G.label i = (e, n) → 1 ≤ e ∧ e ≤ G.L ∧ n < G.sent e)
    (hsentHi : G.sent (G.L + 1) = 0)
    {i : Nat} {p : Packet S} {n : Nat} (hp : net[i]? = some p) (hl : G.label i = (G.L, n))
    (hskip : SkipOK (G.stateOf (G.L - 1) ms nr store) (G.header G.L n))
    {r : S.Rand} {ids : List S.ChainId} (hgood : GoodKeys ids G.latest.rk G.latest.own.pk r) :
    ∃ (st : Step S G.latest.own) (nr' : Nat) (store' : List (Skipped S)),
      decrypt (G.stateOf (G.L - 1) ms nr store) (G.msg G.L n p.pt) r =
        .ok (p.pt, (G.turn st).stateOf (G.L + 1) ms nr' store') ∧
      (G.turn st).RecvOK (net.set i { p with delivered := true }) (G.L + 1) nr' store' ∧
      S.chainId st.own.pk ∉ ids := by
  have hset := fun j => getElem?_set_of (q := { p with delivered := true }) (j := j) hp
  obtain ⟨htake, hpeer, hdec⟩ := G.turn_facts (ms := ms) hR hnodup n
  obtain ⟨hrel, own, ct, ss', hrk, hfresh⟩ := hgood
  have hpkL : G.pk G.L = G.latest.own.pk := by simp [pk, ep_L]
  have hnL : n < G.sent G.L := (hlab i p G.L n hp hl).2.2
  -- The receiver's position on its old chain, epoch `L - 2`, and the keys skipped there.
  have hpn : G.sent (G.L - 2) ≤ nr + ms ∧ n ≤ ms := by
    rcases hskip with h | ⟨h, -⟩ | ⟨-, h⟩
    · simp [header, htake] at h
    · simp [header, hpeer] at h
    · simpa [header] using h
  let old : List (Skipped S) := if G.L - 1 ≤ 1 then [] else
    (List.range' nr (G.sent (G.L - 2) - nr)).map
      fun j => ⟨S.chainId (G.pk (G.L - 2)), j, msgKeyAt S (G.ep (G.L - 2)).ck j⟩
  have hsk1 : ∃ x y, skip ms (G.stateOf (G.L - 1) ms nr store).recv nr (G.sent (G.L - 2)) =
      .ok (x, y, old) := by
    by_cases h1 : G.L - 1 ≤ 1
    · simp only [stateOf, h1, ↓reduceIte, old]
      exact ⟨_, _, skip_none ms nr _ hpn.1⟩
    · simp only [stateOf, h1, ↓reduceIte, old, show G.L - 1 - 1 = G.L - 2 by omega]
      exact ⟨_, _, skip_chain ms nr _ hpn.1 _ _⟩
  obtain ⟨x, y, hsk1⟩ := hsk1
  -- The new receiving chain, epoch `L`.
  have hckL : (S.kdfRK (G.ep (G.L - 1)).rk G.step.ss).2 = chainAt S (G.ep G.L).ck 0 := by
    simp [ep_L, ep_L_sub_one, latest]
  have hrkL : (S.kdfRK (G.ep (G.L - 1)).rk G.step.ss).1 = G.latest.rk := by
    simp [ep_L_sub_one, latest]
  have hsk2 := skip_chain (S := S) ms 0 n (by omega) (G.ep G.L).ck (S.chainId (G.pk G.L))
  simp only [Nat.zero_max, Nat.sub_zero] at hsk2
  let st : Step S G.latest.own := stepOf (to := G.latest.own) hrel hrk
  have hdecr := decrypt_turn_eq (st := G.stateOf (G.L - 1) ms nr store) (m := G.msg G.L n p.pt)
    (r := r) (ss' := ss') (pt := p.pt) (own := own) (ct := ct) htake hpeer hsk1 hdec
    (by simpa only [stateOf_rk, stateOf_maxSkip, hckL, msg, header] using hsk2)
    (by simp only [msg, stateOf_ad, msgKey, msgKeyAt]
        exact openBody_sealBody _ _ _ _)
    (by simpa only [stateOf_rk, hrkL, msg, header, hpkL] using hrk)
  refine ⟨st, n + 1, store ++ old ++ (List.range' 0 n).map
    (fun j => ⟨S.chainId (G.pk G.L), j, msgKeyAt S (G.ep G.L).ck j⟩), ?_, ?_, hfresh⟩
  · rw [hdecr]
    have hT1 : (G.turn st).ep (G.L + 1) = (G.turn st).latest := G.turn_ep_L st
    have hTL : (G.turn st).ep G.L = G.ep G.L := G.turn_ep st (Nat.le_refl _)
    have hTs : (G.turn st).sent = G.sent := rfl
    have hTa : (G.turn st).ad = G.ad := rfl
    have hTc : (G.turn st).cur = G.latest := rfl
    have hTst : (G.turn st).step = st := rfl
    have hso : st.own = own := rfl
    have hsc : st.ct = ct := rfl
    have hss : st.ss = ss' := rfl
    simp only [stateOf, hT1, hTL, hTs, hTa, Nat.add_sub_cancel,
      show G.L + 1 - 2 = G.L - 1 by omega, Nat.add_one_ne_zero, ↓reduceIte,
      show ¬ G.L + 1 ≤ 1 by have := G.L_pos; omega, hsentHi, chainAt_zero, latest, hTc, hTst,
      hso, hsc, hss, msg, header, pk, hrkL, ep_L, chainAt_succ]
  · have hL1 := G.L_pos
    have hkeyT : ∀ e n, e ≤ G.L → (G.turn st).key e n = G.key e n := fun e n he =>
      G.turn_key st he n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · obtain ⟨e', n', h1, h2, h3, rfl⟩ := hR.sound k hk
          unfold Below at h3
          exact ⟨e', n', h1, by omega, by unfold Below; omega, (hkeyT e' n' (by omega)).symm⟩
        · have h1 : ¬ G.L - 1 ≤ 1 := by
            intro h1; simp only [old, h1, ↓reduceIte] at hk; cases hk
          simp only [old, h1, ↓reduceIte] at hk
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
          rw [List.mem_range'_1] at hj
          exact ⟨G.L - 2, j, by omega, by omega, by unfold Below; omega,
            (hkeyT _ _ (by omega)).symm⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        rw [List.mem_range'_1] at hj
        exact ⟨G.L, j, hL1, by omega, by unfold Below; omega, (hkeyT _ _ (Nat.le_refl _)).symm⟩
    · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂ hb₂
      have hl₂' : G.label j = (e₂, n₂) := hl₂
      rw [hset j] at hq
      split at hq
      · simp only [Option.some.injEq] at hq; subst hq; cases hd₂
      · rename_i hji
        obtain ⟨h1, h2, h3⟩ := hlab j q e₂ n₂ hq hl₂'
        rw [hkeyT e₂ n₂ h2]
        by_cases hold : Below (G.L - 1 - 1) nr e₂ n₂
        · exact List.mem_append_left _ (List.mem_append_left _
            (hR.complete j q e₂ n₂ hq hl₂' hd₂ (by omega) hold))
        · unfold Below at hb₂ hold
          by_cases heL : e₂ = G.L
          · subst heL
            have hnn : n₂ ≠ n := fun h => hji (hinj j i q p hq hp (by rw [hl₂', hl, h]))
            refine List.mem_append_right _ (List.mem_map.2 ⟨n₂, ?_, rfl⟩)
            rw [List.mem_range'_1]; omega
          · have he2 : e₂ = G.L - 2 := by omega
            have hnot : ¬ G.L - 1 ≤ 1 := by omega
            subst he2
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            simp only [old, hnot, ↓reduceIte]
            refine List.mem_map.2 ⟨n₂, ?_, rfl⟩
            rw [List.mem_range'_1]; omega
    · intro j q e₂ n₂ hq hl₂ hd₂ hpar₂
      have hl₂' : G.label j = (e₂, n₂) := hl₂
      rw [hset j] at hq
      split at hq
      · rename_i hji; subst hji
        rw [hl] at hl₂'
        simp only [Prod.mk.injEq] at hl₂'
        obtain ⟨rfl, rfl⟩ := hl₂'
        unfold Below; omega
      · have := hR.frontier j q e₂ n₂ hq hl₂' hd₂ (by omega)
        unfold Below at this ⊢; omega
    · show n + 1 ≤ G.sent (G.L + 1 - 1)
      simp only [Nat.add_sub_cancel]; omega

/-! ## Sending -/

/-- The party that made epoch `c ≥ 1` sends message `sent c` of epoch `c`. -/
theorem encrypt_stateOf {c ms nr : Nat} {store : List (Skipped S)} (hc : 1 ≤ c) (i : Nat)
    (pt : ByteArray) :
    encrypt (G.stateOf c ms nr store) pt =
      .ok (G.msg c (G.sent c) pt, (G.sendIn c i).stateOf c ms nr store) := by
  have hc0 : c ≠ 0 := by omega
  have hc2 : c - 2 ≠ c := by omega
  simp only [encrypt, stateOf, hc0, ↓reduceIte, msg, header, msgKey, msgKeyAt, sendIn_ep,
    sendIn_sent, sendIn_ad, pk, hc2, chainAt_succ]

/-- Sending in epoch `c` leaves the state of the party that made epoch `e` unchanged, when neither
its sending chain nor its previous chain is epoch `c`. -/
theorem sendIn_stateOf {c e : Nat} (i : Nat) (h1 : e ≠ c) (h2 : e - 2 ≠ c) (ms nr : Nat)
    (store : List (Skipped S)) : (G.sendIn c i).stateOf e ms nr store = G.stateOf e ms nr store := by
  simp only [stateOf, sendIn_ep, sendIn_sent, sendIn_ad, h1, h2, ↓reduceIte, pk]

end Session

/-! ## The invariant along a run -/

theorem side_ne {c c' : Nat} (h : c % 2 ≠ c' % 2) : (c % 2 == 1) ≠ (c' % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c' with h2 | h2 <;> simp_all

theorem side_not {e c : Nat} (h : e % 2 ≠ c % 2) : (!(e % 2 == 1)) = (c % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one e with h2 | h2 <;> simp_all

theorem World.party_setParty_ne (w : World S) {b b' : Bool} (h : b' ≠ b) (st : Ratchet S) :
    (w.setParty b st).party b' = w.party b' := by
  cases b <;> cases b' <;> simp_all [World.setParty, World.party]

namespace Session

variable {G : Session S} {w : World S}

/-- Sending preserves the invariant. -/
theorem Inv.send (hI : G.Inv w) (src : Bool) (pt : ByteArray) :
    ∃ G' : Session S, G'.Inv (w.send src pt) := by
  have hL1 := G.L_pos
  -- The sender made epoch `c`, one of the latest two.
  obtain ⟨c, hcL, hsrc⟩ : ∃ c, (c = G.L ∨ c = G.L - 1) ∧ src = (c % 2 == 1) := by
    by_cases h : src = (G.L % 2 == 1)
    · exact ⟨G.L, Or.inl rfl, h⟩
    · refine ⟨G.L - 1, Or.inr rfl, ?_⟩
      have := side_ne (c := G.L) (c' := G.L - 1) (by omega)
      cases src <;> cases hb : (G.L % 2 == 1) <;> cases hb' : ((G.L - 1) % 2 == 1) <;> simp_all
  obtain ⟨ms, nr, store, hst, hR⟩ := hI.party c hcL
  by_cases hc0 : c = 0
  · -- The responder before its first message cannot send.
    refine ⟨G, ?_⟩
    have : encrypt (w.party src) pt = .error .notReady := by
      rw [hsrc, hst]; simp [encrypt, stateOf, hc0]
    simp only [World.send, this]
    exact hI
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
  have henc := G.encrypt_stateOf (ms := ms) (nr := nr) (store := store) hc1 w.net.length pt
  let new : Packet S := ⟨src, G.msg c (G.sent c) pt, pt, false⟩
  have hw : w.send src pt = { w.setParty src ((G.sendIn c w.net.length).stateOf c ms nr store) with
      net := w.net ++ [new] } := by
    simp only [World.send, hsrc, hst, henc, new]
  refine ⟨G.sendIn c w.net.length, ?_⟩
  rw [hw]
  -- The new network: the old messages, then the new one, labelled `(c, sent c)`.
  have hnet : ∀ j q, (w.net ++ [new])[j]? = some q →
      (w.net[j]? = some q ∧ (G.sendIn c w.net.length).label j = G.label j) ∨
      (j = w.net.length ∧ q = new ∧ (G.sendIn c w.net.length).label j = (c, G.sent c)) := by
    intro j q hq
    by_cases hj : j < w.net.length
    · rw [List.getElem?_append_left hj] at hq
      exact Or.inl ⟨hq, by simp [sendIn_label, Nat.ne_of_lt hj]⟩
    · rw [List.getElem?_append_right (by omega)] at hq
      have : j - w.net.length = 0 := by
        cases hk : j - w.net.length with
        | zero => rfl
        | succ k => rw [hk] at hq; simp at hq
      rw [this] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      have hj' : j = w.net.length := by omega
      exact Or.inr ⟨hj', hq.symm, by simp [sendIn_label, hj']⟩
  have hsent : ∀ e, G.sent e ≤ (G.sendIn c w.net.length).sent e := by
    intro e; rw [sendIn_sent]
    by_cases h : e = c
    · subst h; simp
    · simp [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The two parties.
    intro c' hc'
    rw [sendIn_L] at hc'
    by_cases hcc : c' = c
    · subst hcc
      refine ⟨ms, nr, store, by rw [← hsrc]; simp, ?_⟩
      refine hR.transport (fun _ _ _ => rfl) (hsent _) ?_
      intro j q e n hq hl hpar
      rcases hnet j q hq with ⟨hq, hl'⟩ | ⟨-, -, hl'⟩
      · exact Or.inl ⟨q, hq, hl' ▸ hl, rfl⟩
      · rw [hl'] at hl; simp only [Prod.mk.injEq] at hl; omega
    · obtain ⟨ms', nr', store', hst', hR'⟩ := hI.party c' hc'
      have hne : (c' % 2 == 1) ≠ src := by
        rw [hsrc]; exact side_ne (by omega)
      refine ⟨ms', nr', store', ?_, ?_⟩
      · simp only [World.party_mk, World.party_setParty_ne _ hne, hst']
        exact (G.sendIn_stateOf _ hcc (by omega) _ _ _).symm
      · refine hR'.transport (fun _ _ _ => rfl) (hsent _) ?_
        intro j q e n hq hl hpar
        rcases hnet j q hq with ⟨hq, hl'⟩ | ⟨-, rfl, hl'⟩
        · exact Or.inl ⟨q, hq, hl' ▸ hl, rfl⟩
        · rw [hl'] at hl; simp only [Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
          refine Or.inr ⟨rfl, ?_⟩
          have hpos := hR'.pos
          unfold Below
          rcases hcL with h | h <;> rcases hc' with h' | h' <;> subst h <;> subst h'
          all_goals (try simp only [Nat.add_sub_cancel] at hpos); omega
  · -- Every message is a message of the session.
    intro j q hq
    rcases hnet j q hq with ⟨hq, hl'⟩ | ⟨-, rfl, hl'⟩
    · obtain ⟨e, n, hl, h1, h2, h3, h4, h5⟩ := hI.pkt j q hq
      refine ⟨e, n, hl' ▸ hl, h1, by rw [sendIn_L]; exact h2,
        Nat.lt_of_lt_of_le h3 (hsent e), h4, ?_⟩
      rw [h5]
      simp only [msg, header, sendIn_sent, sendIn_msgKey, sendIn_pk, sendIn_ep, sendIn_ad,
        show e - 2 ≠ c by omega, ↓reduceIte]
    · refine ⟨c, G.sent c, hl', hc1, by rw [sendIn_L]; omega, by simp [sendIn_sent], hsrc, ?_⟩
      simp only [new, msg, header, sendIn_sent, sendIn_msgKey, sendIn_pk, sendIn_ep, sendIn_ad,
        show c - 2 ≠ c by omega, ↓reduceIte]
  · intro j k q q' hq hq' hlab
    rcases hnet j q hq with ⟨hq, hl⟩ | ⟨hj, -, hl⟩ <;>
      rcases hnet k q' hq' with ⟨hq', hl'⟩ | ⟨hk, -, hl'⟩
    · exact hI.inj j k q q' hq hq' (hl ▸ hl' ▸ hlab)
    · obtain ⟨e, n, he, -, -, hn, -⟩ := hI.pkt j q hq
      rw [hl, hl', he] at hlab; simp only [Prod.mk.injEq] at hlab
      obtain ⟨h1, h2⟩ := hlab; rw [h1] at hn; omega
    · obtain ⟨e, n, he, -, -, hn, -⟩ := hI.pkt k q' hq'
      rw [hl, hl', he] at hlab; simp only [Prod.mk.injEq] at hlab
      obtain ⟨h1, h2⟩ := hlab; rw [← h1] at hn; omega
    · omega
  · simp only [sendIn_sent, show (0 : Nat) ≠ c by omega, ↓reduceIte]; exact hI.sent0
  · intro e he
    rw [sendIn_L] at he
    simp only [sendIn_sent, show e ≠ c by omega, ↓reduceIte]; exact hI.sentHi e he
  · intro e e' he he' h
    exact hI.nodup e e' he he' h
  · intro e he
    rw [sendIn_L] at he
    simpa using hI.ids e he

/-- After a successful delivery, the world is the receiver's new state and the message marked. -/
theorem _root_.Cryptlib.Protocols.KDR.World.deliver_eq {w : World S} {i : Nat} {p : Packet S}
    {r : S.Rand} {pt : ByteArray} {st : Ratchet S} (hp : w.net[i]? = some p)
    (hdec : decrypt (w.party (!p.src)) p.msg r = .ok (pt, st)) :
    w.deliver i r = { w.setParty (!p.src) st with
      net := w.net.set i { p with delivered := true }, ids := w.ids ++ [S.chainId st.self.pk] } := by
  simp only [World.deliver, hp, hdec]

/-- The network after a delivery, against the old one. -/
theorem net_set_cases {net : List (Packet S)} {i : Nat} {p : Packet S} (hp : net[i]? = some p)
    {j : Nat} {q : Packet S} (hq : (net.set i { p with delivered := true })[j]? = some q) :
    (j = i ∧ q = { p with delivered := true }) ∨ (j ≠ i ∧ net[j]? = some q) := by
  rw [getElem?_set_of hp] at hq
  split at hq
  · exact Or.inl ⟨by assumption, (Option.some.inj hq).symm⟩
  · exact Or.inr ⟨by assumption, hq⟩

/-- A delivery that opens with a stored key or the current receiving chain (no ratchet step)
preserves the invariant, with the same session. -/
theorem Inv.deliver_old (hI : G.Inv w) {i : Nat} {p : Packet S} (hp : w.net[i]? = some p)
    {e n : Nat} (hl : G.label i = (e, n)) {c : Nat} (hc : c = G.L ∨ c = G.L - 1)
    (hpar : e % 2 ≠ c % 2) (hrecv : (!p.src) = (c % 2 == 1)) {ms nr' : Nat}
    {store' : List (Skipped S)} (hR' : G.RecvOK (w.net.set i { p with delivered := true }) c nr'
      store') {st : Ratchet S} (hst : st = G.stateOf c ms nr' store') {r : S.Rand}
    (hdec : decrypt (w.party (!p.src)) p.msg r = .ok (p.pt, st)) :
    G.Inv (w.deliver i r) := by
  have hL1 := G.L_pos
  rw [World.deliver_eq hp hdec]
  obtain ⟨e', n', hl', -, -, -, hsrc, -⟩ := hI.pkt i p hp
  rw [hl] at hl'; simp only [Prod.mk.injEq] at hl'; obtain ⟨rfl, rfl⟩ := hl'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    by_cases hcc : c' = c
    · subst hcc
      exact ⟨ms, nr', store', by rw [← hrecv]; simp [hst], by simpa using hR'⟩
    · obtain ⟨ms₀, nr₀, store₀, hst₀, hR₀⟩ := hI.party c' hc'
      have hne : (c' % 2 == 1) ≠ (!p.src) := by rw [hrecv]; exact side_ne (by omega)
      refine ⟨ms₀, nr₀, store₀, by simp only [World.party_mk, World.party_setParty_ne _ hne, hst₀], ?_⟩
      refine hR₀.transport (fun _ _ _ => rfl) (Nat.le_refl _) ?_
      intro j q e₂ n₂ hq hl₂ hpar₂
      simp only at hq
      rcases net_set_cases hp hq with ⟨rfl, -⟩ | ⟨-, hq⟩
      · rw [hl] at hl₂; simp only [Prod.mk.injEq] at hl₂; omega
      · exact Or.inl ⟨q, hq, hl₂, rfl⟩
  · intro j q hq
    simp only at hq
    rcases net_set_cases hp hq with ⟨rfl, rfl⟩ | ⟨-, hq⟩
    · exact hI.pkt _ p hp
    · exact hI.pkt j q hq
  · intro j k q q' hq hq' hlab
    simp only at hq hq'
    have h1 : ∃ q₀, w.net[j]? = some q₀ := by
      rcases net_set_cases hp hq with ⟨rfl, -⟩ | ⟨-, hq⟩ <;> exact ⟨_, by assumption⟩
    have h2 : ∃ q₀, w.net[k]? = some q₀ := by
      rcases net_set_cases hp hq' with ⟨rfl, -⟩ | ⟨-, hq'⟩ <;> exact ⟨_, by assumption⟩
    obtain ⟨q₁, hq₁⟩ := h1
    obtain ⟨q₂, hq₂⟩ := h2
    exact hI.inj j k q₁ q₂ hq₁ hq₂ hlab
  · exact hI.sent0
  · exact hI.sentHi
  · exact hI.nodup
  · intro e he; exact List.mem_append_left _ (hI.ids e he)

/-- A delivery that starts a KEM ratchet step preserves the invariant, with the session turned
by the receiver's new step. -/
theorem Inv.deliver_turn (hI : G.Inv w) {i : Nat} {p : Packet S} (hp : w.net[i]? = some p)
    {n : Nat} (hl : G.label i = (G.L, n))
    (hrecv : (!p.src) = ((G.L - 1) % 2 == 1)) {ms nr : Nat} {store : List (Skipped S)}
    (hst : w.party (!p.src) = G.stateOf (G.L - 1) ms nr store)
    (hR : G.RecvOK w.net (G.L - 1) nr store) (hmsg : p.msg = G.msg G.L n p.pt)
    (hskip : SkipOK (w.party (!p.src)) p.msg.header) {r : S.Rand}
    (hturn : ∀ rk pk, turnInput (w.party (!p.src)) p.msg = some (rk, pk) →
      GoodKeys w.ids rk pk r) :
    ∃ st, decrypt (w.party (!p.src)) p.msg r = .ok (p.pt, st) ∧
      ∃ G' : Session S, G'.Inv (w.deliver i r) := by
  have hL1 := G.L_pos
  rw [hst, hmsg] at hskip hturn
  obtain ⟨htake, hpeer, hdec⟩ := G.turn_facts (ms := ms) hR hI.nodup n
  have hti : turnInput (G.stateOf (G.L - 1) ms nr store) (G.msg G.L n p.pt) =
      some (G.latest.rk, G.latest.own.pk) := by
    rw [turnInput_turn_eq (st := G.stateOf (G.L - 1) ms nr store) (m := G.msg G.L n p.pt) htake
      hpeer hdec]
    simp [ep_L_sub_one, latest, msg, header, pk, ep_L]
  have hgood := hturn _ _ hti
  have hlab : ∀ j q e m, w.net[j]? = some q → G.label j = (e, m) → 1 ≤ e ∧ e ≤ G.L ∧ m < G.sent e :=
    fun j q e m hq hl' => by
      obtain ⟨e', m', hl'', h1, h2, h3, -⟩ := hI.pkt j q hq
      rw [hl'] at hl''; simp only [Prod.mk.injEq] at hl''; obtain ⟨rfl, rfl⟩ := hl''
      exact ⟨h1, h2, h3⟩
  obtain ⟨st, nr', store', hdecr, hR', hfresh⟩ := G.recv_turn hR hI.nodup hI.inj hlab
    (hI.sentHi _ (by omega)) hp hl hskip hgood
  have hdec' : decrypt (w.party (!p.src)) p.msg r =
      .ok (p.pt, (G.turn st).stateOf (G.L + 1) ms nr' store') := by rw [hst, hmsg]; exact hdecr
  refine ⟨_, hdec', G.turn st, ?_⟩
  rw [World.deliver_eq hp hdec']
  have hside : ((G.L + 1) % 2 == 1) = (!p.src) := by
    rw [hrecv, show (G.L + 1) % 2 = (G.L - 1) % 2 by omega]
  have hTL : (G.turn st).L = G.L + 1 := G.turn_L st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    rw [hTL, Nat.add_sub_cancel] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨ms, nr', store', by rw [hside]; simp, by simpa using hR'⟩
    · obtain ⟨ms₀, nr₀, store₀, hst₀, hR₀⟩ := hI.party G.L (Or.inl rfl)
      have hne : (G.L % 2 == 1) ≠ (!p.src) := by
        rw [← hside]; exact side_ne (by omega)
      refine ⟨ms₀, nr₀, store₀, ?_, ?_⟩
      · simp only [World.party_mk, World.party_setParty_ne _ hne, hst₀]
        exact (G.turn_stateOf st (Nat.le_refl _) _ _ _).symm
      · refine hR₀.transport (fun e m he => G.turn_key st (by omega) m) (Nat.le_refl _) ?_
        intro j q e₂ n₂ hq hl₂ hpar₂
        rcases net_set_cases hp hq with ⟨hji, -⟩ | ⟨-, hq⟩
        · rw [hji] at hl₂
          have : G.label i = (e₂, n₂) := hl₂
          rw [hl] at this; simp only [Prod.mk.injEq] at this; omega
        · exact Or.inl ⟨q, hq, hl₂, rfl⟩
  · intro j q hq
    have hq₀ : ∃ q₀, w.net[j]? = some q₀ ∧ q.src = q₀.src ∧ q.msg = q₀.msg ∧ q.pt = q₀.pt := by
      rcases net_set_cases hp hq with ⟨rfl, rfl⟩ | ⟨-, hq⟩
      · exact ⟨p, hp, rfl, rfl, rfl⟩
      · exact ⟨q, hq, rfl, rfl, rfl⟩
    obtain ⟨q₀, hq₀, hs, hm, hpt⟩ := hq₀
    obtain ⟨e, m, hl', h1, h2, h3, h4, h5⟩ := hI.pkt j q₀ hq₀
    refine ⟨e, m, hl', h1, by rw [hTL]; omega, h3, hs ▸ h4, ?_⟩
    rw [hm, h5, hpt, G.turn_msg st h2]
  · intro j k q q' hq hq' hlab'
    have h1 : ∃ q₀, w.net[j]? = some q₀ := by
      rcases net_set_cases hp hq with ⟨rfl, -⟩ | ⟨-, hq⟩ <;> exact ⟨_, by assumption⟩
    have h2 : ∃ q₀, w.net[k]? = some q₀ := by
      rcases net_set_cases hp hq' with ⟨rfl, -⟩ | ⟨-, hq'⟩ <;> exact ⟨_, by assumption⟩
    obtain ⟨q₁, hq₁⟩ := h1
    obtain ⟨q₂, hq₂⟩ := h2
    exact hI.inj j k q₁ q₂ hq₁ hq₂ hlab'
  · exact hI.sent0
  · intro e he; rw [hTL] at he; exact hI.sentHi e (by omega)
  · intro e e' he he' h
    rw [hTL] at he he'
    have hpk : ∀ x, x ≤ G.L + 1 → x ≠ G.L + 1 → (G.turn st).pk x = G.pk x := fun x hx hx' =>
      G.turn_pk st (by omega)
    have hnew : (G.turn st).pk (G.L + 1) = st.own.pk := by
      rw [Session.pk, G.turn_ep_L st]; rfl
    by_cases hx : e = G.L + 1 <;> by_cases hy : e' = G.L + 1
    · omega
    · subst hx
      rw [hnew, hpk e' he' hy] at h
      exact absurd (h ▸ hI.ids e' (by omega)) hfresh
    · subst hy
      rw [hnew, hpk e he hx] at h
      exact absurd (h ▸ hI.ids e (by omega)) hfresh
    · rw [hpk e he hx, hpk e' he' hy] at h
      exact hI.nodup e e' (by omega) (by omega) h
  · intro e he
    rw [hTL] at he
    simp only
    by_cases hx : e = G.L + 1
    · subst hx
      refine List.mem_append_right _ (List.mem_singleton.2 ?_)
      simp [pk, stateOf, G.turn_ep_L st]
    · rw [G.turn_pk st (by omega)]
      exact List.mem_append_left _ (hI.ids e (by omega))

/-- Delivering any undelivered message within the window, with good randomness for its ratchet
step if it starts one, opens it and preserves the invariant. -/
theorem Inv.deliver (hI : G.Inv w) {i : Nat} {p : Packet S} (hp : w.net[i]? = some p)
    (hd : p.delivered = false) {r : S.Rand}
    (hskip : SkipOK (w.party (!p.src)) p.msg.header)
    (hturn : ∀ rk pk, turnInput (w.party (!p.src)) p.msg = some (rk, pk) →
      GoodKeys w.ids rk pk r) :
    ∃ st, decrypt (w.party (!p.src)) p.msg r = .ok (p.pt, st) ∧
      ∃ G' : Session S, G'.Inv (w.deliver i r) := by
  obtain ⟨e, n, hl, he1, heL, hn, hsrc, hmsg⟩ := hI.pkt i p hp
  have hL1 := G.L_pos
  by_cases hpar : e % 2 = G.L % 2
  · -- From the party that made the latest epoch, to the other.
    have hpar2 : e % 2 ≠ (G.L - 1) % 2 := by omega
    have hrecv : (!p.src) = ((G.L - 1) % 2 == 1) := by rw [hsrc]; exact side_not hpar2
    obtain ⟨ms, nr, store, hst, hR⟩ := hI.party (G.L - 1) (Or.inr rfl)
    rw [← hrecv] at hst
    by_cases heL' : e = G.L
    · subst heL'
      exact hI.deliver_turn hp hl hrecv hst hR hmsg hskip hturn
    · rw [hst, hmsg] at hskip
      obtain ⟨nr', store', hdec, hR'⟩ := G.recv_old hR (by omega) hI.nodup hI.inj hp hl hd he1
        (by omega) hpar2 hn hskip r
      have hdec' : decrypt (w.party (!p.src)) p.msg r =
          .ok (p.pt, G.stateOf (G.L - 1) ms nr' store') := by rw [hst, hmsg]; exact hdec
      exact ⟨_, hdec', G, hI.deliver_old hp hl (Or.inr rfl) hpar2 hrecv hR' rfl hdec'⟩
  · -- From the other party, to the party that made the latest epoch.
    have hrecv : (!p.src) = (G.L % 2 == 1) := by rw [hsrc]; exact side_not hpar
    obtain ⟨ms, nr, store, hst, hR⟩ := hI.party G.L (Or.inl rfl)
    rw [← hrecv] at hst
    rw [hst, hmsg] at hskip
    obtain ⟨nr', store', hdec, hR'⟩ := G.recv_old hR (Nat.le_refl _) hI.nodup hI.inj hp hl hd he1
      (by omega) hpar hn hskip r
    have hdec' : decrypt (w.party (!p.src)) p.msg r =
        .ok (p.pt, G.stateOf G.L ms nr' store') := by rw [hst, hmsg]; exact hdec
    exact ⟨_, hdec', G, hI.deliver_old hp hl (Or.inl rfl) hpar hrecv hR' rfl hdec'⟩

theorem RecvOK.empty (c : Nat) : G.RecvOK [] c 0 [] where
  sound k hk := by cases hk
  complete i p e n hp := by simp at hp
  frontier i p e n hp := by simp at hp
  pos := Nat.zero_le _

/-- The initial world meets the invariant: one epoch, the initiator's first step to the
responder's handshake key pair. -/
theorem Inv.init {msI msR : Nat} {sk : S.SharedKey} {ad : ByteArray} {key₀ : OwnKey S.kem}
    {r : S.Rand} {w : World S} (h : World.init msI msR sk ad key₀ r = some w)
    (hg : GoodKeys [S.chainId key₀.pk] (S.kdfInit sk ad) key₀.pk r) :
    ∃ G : Session S, G.Inv w := by
  obtain ⟨hrel, own, ct, ss, hrk, hfresh⟩ := hg
  simp only [World.init, initInitiator, hrk, Option.some.injEq] at h
  subst h
  let G : Session S :=
    { ad := ad, older := [], cur := ⟨key₀, S.kdfInit sk ad, default, S.kem.ctI.default⟩,
      step := stepOf (to := key₀) hrel hrk, sent := fun _ => 0, label := fun _ => (0, 0) }
  have hL : G.L = 1 := rfl
  have hep0 : G.ep 0 = G.cur := rfl
  have hep1 : G.ep 1 = G.latest := rfl
  refine ⟨G, ?_, ?_, ?_, rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    rw [hL] at hc
    rcases hc with rfl | rfl
    · refine ⟨msI, 0, [], ?_, RecvOK.empty 1⟩
      simp only [stateOf, G, stepOf, pk, World.party]
      rfl
    · refine ⟨msR, 0, [], ?_, RecvOK.empty 0⟩
      simp only [stateOf, hep0, G, World.party, initResponder]
      rfl
  · intro i p hp; simp at hp
  · intro i j p q hp; simp at hp
  · intro e e' he he' hee'
    rw [hL] at he he'
    have hpk0 : G.pk 0 = key₀.pk := rfl
    have hpk1 : G.pk 1 = own.pk := rfl
    have hne : S.chainId own.pk ≠ S.chainId key₀.pk := fun h => hfresh (by simp [h])
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he' with rfl | rfl
    · rfl
    · rw [hpk0, hpk1] at hee'; exact absurd hee'.symm hne
    · rw [hpk0, hpk1] at hee'; exact absurd hee' hne
    · rfl
  · intro e he
    rw [hL] at he
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
    · show S.chainId key₀.pk ∈ _; simp
    · show S.chainId own.pk ∈ _; simp

end Session

open Session in
/-- Every reachable world meets the invariant against some session. -/
theorem Reachable.inv {w : World S} (h : Reachable w) : ∃ G : Session S, G.Inv w := by
  induction h with
  | init hw hg => exact Inv.init hw hg
  | send src pt _ ih =>
    obtain ⟨G, hG⟩ := ih
    exact hG.send src pt
  | @deliver w i p r _ hp hd hturn ih =>
    obtain ⟨G, hG⟩ := ih
    by_cases hskip : SkipOK (w.party (!p.src)) p.msg.header
    · obtain ⟨-, -, G', hG'⟩ := hG.deliver hp hd hskip hturn
      exact ⟨G', hG'⟩
    · rw [deliver_of_not_skipOK hp hskip r]
      exact ⟨G, hG⟩

/-- **Functional correctness of KDR.** In any world reachable by honest parties, a sent message that
has not been delivered decrypts, at its receiver, to the plaintext it was sent with: on the
current receiving chain, from a stored skipped key, or across a KEM ratchet step; provided the
delivery is within the receiver's `max_skip` window and a ratchet step it starts draws good
randomness. -/
theorem Reachable.decrypt_ok {w : World S} (hw : Reachable w) {i : Nat} {p : Packet S}
    (hp : w.net[i]? = some p) (hd : p.delivered = false) {r : S.Rand}
    (hskip : SkipOK (w.party (!p.src)) p.msg.header)
    (hturn : ∀ rk pk, turnInput (w.party (!p.src)) p.msg = some (rk, pk) →
      GoodKeys w.ids rk pk r) :
    ∃ st, decrypt (w.party (!p.src)) p.msg r = .ok (p.pt, st) := by
  obtain ⟨G, hG⟩ := hw.inv
  obtain ⟨st, hst, -⟩ := hG.deliver hp hd hskip hturn
  exact ⟨st, hst⟩

end Cryptlib.Protocols.KDR
