/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.KDR.Games

/-! # Forward secrecy

A message key stays secret after a later compromise of the whole state. A KEM ratchet step mixes
a secret `ss` into a root key the adversary does not know; the adversary may know, or choose, `ss`
itself. Later it compromises the state: it learns the root key after the step, every key of
the step's chain before message `n`, and the chain key after message `n`.
`fs_advantage_le` bounds its advantage in telling message `n`'s key from uniform by, in each of
the two worlds, one advantage against `KDF_RK` as a PRF keyed by the root key and `n + 1`
advantages against `KDF_CK` as a PRG, each of an explicit reduction.

The chain hybrid is generic (`chain_hybrid_le`): from a uniform chain key, the keys of the first
`n` messages and the chain key after them are indistinguishable from uniform, with one PRG hop
per message. `chainView_eq` ties the chain to the protocol's `chainAt` and `msgKeyAt`. -/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Cryptlib.Protocols.KDR

variable {S : Suite}

/-- The keys of the first `n` messages of the chain that starts at `ck`, and the chain key after
them. -/
def chainView (S : Suite) : S.ChainKey → Nat → List S.MsgKey × S.ChainKey
  | ck, 0 => ([], ck)
  | ck, n + 1 =>
    let v := chainView S (S.kdfCK ck).1 n
    ((S.kdfCK ck).2 :: v.1, v.2)

/-- `chainView` is the protocol's chain: message keys `msgKeyAt`, chain key `chainAt`. -/
theorem chainView_eq (ck : S.ChainKey) (n : Nat) :
    chainView S ck n = ((List.range n).map (msgKeyAt S ck), chainAt S ck n) := by
  induction n generalizing ck with
  | zero => rfl
  | succ n ih =>
    have hm : ∀ j, msgKeyAt S (S.kdfCK ck).1 j = msgKeyAt S ck (j + 1) := by
      intro j
      simp only [msgKeyAt]
      congr 2
      induction j with
      | zero => rfl
      | succ j ihj => simp only [chainAt_succ, ihj]
    have hc : ∀ j, chainAt S (S.kdfCK ck).1 j = chainAt S ck (j + 1) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj => simp only [chainAt_succ, ihj]
    simp only [chainView, ih, List.range_succ_eq_map, List.map_cons, List.map_map, hc]
    refine Prod.ext ?_ rfl
    simp only [msgKeyAt, chainAt_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ => ?_
    simpa [msgKeyAt] using hm j

theorem ed_trans {α : Type} {x y z : ProbComp α} (h₁ : x =ᵈ y) (h₂ : y =ᵈ z) : x =ᵈ z :=
  h₁.trans h₂

theorem ed_bind_right {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a, f a =ᵈ g a) : (mx >>= f) =ᵈ (mx >>= g) :=
  EvalDistEq.bind_right mx h

variable [SampleableType S.ChainKey] [SampleableType S.MsgKey]

/-- `i` uniform message keys. -/
def idealKeys (S : Suite) [SampleableType S.MsgKey] : Nat → ProbComp (List S.MsgKey)
  | 0 => pure []
  | i + 1 => do
    let ks ← idealKeys S i
    let mk ← $ᵗ S.MsgKey
    return ks ++ [mk]

section Hybrid

variable {π : Type} (P : ProbComp π) (Dist : π → List S.MsgKey → S.ChainKey → ProbComp Bool)
  (n : Nat)

/-- Hybrid `i`: the first `i` message keys uniform, the rest of the chain from a uniform chain
key. -/
def chainHyb (i : Nat) : ProbComp Bool := do
  let p ← P
  let ks ← idealKeys S i
  let c ← $ᵗ S.ChainKey
  let v := chainView S c (n - i)
  Dist p (ks ++ v.1) v.2

/-- The PRG distinguisher between hybrids `i` and `i + 1`. -/
def chainAdv (i : Nat) : PRGScheme.PRGAdversary (S.ChainKey × S.MsgKey) := fun y => do
  let p ← P
  let ks ← idealKeys S i
  let v := chainView S y.1 (n - i - 1)
  Dist p (ks ++ y.2 :: v.1) v.2

theorem chainHyb_step (i : Nat) (hi : i < n) :
    𝒟[chainHyb P Dist n i].boolDist 𝒟[chainHyb P Dist n (i + 1)] =
      (chainPRG S).prgAdvantage (chainAdv P Dist n i) := by
  obtain ⟨m, hm⟩ : ∃ m, n - i = m + 1 := ⟨n - i - 1, by omega⟩
  have hm' : n - (i + 1) = m := by omega
  have hm'' : n - i - 1 = m := by omega
  rw [PRGScheme.prgAdvantage]
  refine boolDist_eq_of_evalDistEq ?_ ?_
  · -- Hybrid `i` is the real experiment.
    have : chainHyb P Dist n i = (do
        let q ← (do let p ← P; let ks ← idealKeys S i; return (p, ks))
        let c ← $ᵗ S.ChainKey
        let v := chainView S (S.kdfCK c).1 m
        Dist q.1 (q.2 ++ (S.kdfCK c).2 :: v.1) v.2) := by
      simp only [chainHyb, hm, chainView, bind_assoc, pure_bind]
    rw [this]
    refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
    simp only [PRGScheme.prgRealExperiment, chainPRG, chainAdv, hm'', bind_assoc, pure_bind]
    exact .rfl
  · -- Hybrid `i + 1` is the ideal experiment.
    have : chainHyb P Dist n (i + 1) = (do
        let q ← (do let p ← P; let ks ← idealKeys S i; return (p, ks))
        let mk ← $ᵗ S.MsgKey
        let c ← $ᵗ S.ChainKey
        let v := chainView S c m
        Dist q.1 (q.2 ++ mk :: v.1) v.2) := by
      simp only [chainHyb, idealKeys, hm', bind_assoc, pure_bind, List.append_assoc,
        List.singleton_append]
    have hI : PRGScheme.prgIdealExperiment (chainAdv P Dist n i) = (do
        let c ← $ᵗ S.ChainKey
        let mk ← $ᵗ S.MsgKey
        let q ← (do let p ← P; let ks ← idealKeys S i; return (p, ks))
        let v := chainView S c m
        Dist q.1 (q.2 ++ mk :: v.1) v.2) := by
      simp only [PRGScheme.prgIdealExperiment, chainAdv, hm'',
        SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
    rw [this, hI]
    -- Draw the prefix first, then the message key, then the chain key.
    refine ed_trans (ed_bind_right _ fun q => OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    refine ed_trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
    exact ed_bind_right _ fun c => OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- **The chain hybrid.** From a uniform chain key, the keys of the first `n` messages and the
chain key after them are indistinguishable from `n` uniform message keys and a uniform chain key,
with one `KDF_CK` PRG hop per message. -/
theorem chain_hybrid_le :
    𝒟[do let p ← P; let c ← $ᵗ S.ChainKey; let v := chainView S c n; Dist p v.1 v.2].boolDist
      𝒟[do let p ← P; let ks ← idealKeys S n; let c ← $ᵗ S.ChainKey; Dist p ks c] ≤
      ∑ i ∈ Finset.range n, (chainPRG S).prgAdvantage (chainAdv P Dist n i) := by
  have h0 : (do let p ← P; let c ← $ᵗ S.ChainKey; let v := chainView S c n; Dist p v.1 v.2) =
      chainHyb P Dist n 0 := by
    simp [chainHyb, idealKeys]
  have hn : (do let p ← P; let ks ← idealKeys S n; let c ← $ᵗ S.ChainKey; Dist p ks c) =
      chainHyb P Dist n n := by
    simp [chainHyb, chainView]
  rw [h0, hn]
  refine (Measure.boolDist_le_sum_range (fun i => 𝒟[chainHyb P Dist n i]) n).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [chainHyb_step P Dist n i (Finset.mem_range.1 hi)]

end Hybrid

/-! ## The game -/

/-- An adversary against forward secrecy. -/
structure FSAdversary (S : Suite) where
  State : Type
  /-- The ratchet step's secret, which the adversary may know or choose. -/
  choose : ProbComp (S.kem.Plaintext × State)
  /-- Given, from a later compromise, the root key after the step, the keys of the step's chain
  before message `n` and the chain key after message `n`, and a challenge, guess whether the
  challenge is message `n`'s key. -/
  guess : State → S.RootKey → List S.MsgKey → S.ChainKey → S.MsgKey → ProbComp Bool

namespace FSAdversary

variable [SampleableType S.RootKey] (A : FSAdversary S) (n : Nat)

/-- The rest of the game from the step's root and chain key. -/
def finish (real : Bool) (st : A.State) (rk : S.RootKey) (ck : S.ChainKey) : ProbComp Bool := do
  let v := chainView S ck n
  let k ← if real then pure (S.kdfCK v.2).2 else $ᵗ S.MsgKey
  A.guess st rk v.1 (S.kdfCK v.2).1 k

/-- **The forward secrecy game** for message `n`: the step's root key before it is uniform and
unknown; the challenge is message `n`'s key (`real`) or a uniform key. -/
def exp (real : Bool) : ProbComp Bool := do
  let rk₀ ← $ᵗ S.RootKey
  let x ← A.choose
  A.finish n real x.2 (S.kdfRK rk₀ x.1).1 (S.kdfRK rk₀ x.1).2

noncomputable def advantage : ℝ≥0∞ := 𝒟[A.exp n true].boolDist 𝒟[A.exp n false]

/-- The `KDF_RK` PRF distinguisher. -/
def rootAdv (real : Bool) :
    OracleComp (PRFScheme.PRFOracleSpec S.kem.Plaintext (S.RootKey × S.ChainKey)) Bool :=
  oneQuery A.choose (fun x => x.1) (fun x o => A.finish n real x.2 o.1 o.2)

/-- After the root hop: the step's root and chain key are uniform. -/
def game₁ (real : Bool) : ProbComp Bool := do
  let x ← A.choose
  let rk ← $ᵗ S.RootKey
  let c ← $ᵗ S.ChainKey
  A.finish n real x.2 rk c

/-- The chain hybrid's distinguisher: the challenge from the chain key after the first `n`
messages. -/
def dist (real : Bool) : (S.kem.Plaintext × A.State) × S.RootKey → List S.MsgKey → S.ChainKey →
    ProbComp Bool := fun p ks c => do
  let k ← if real then pure (S.kdfCK c).2 else $ᵗ S.MsgKey
  A.guess p.1.2 p.2 ks (S.kdfCK c).1 k

/-- The prefix the chain hybrid runs first. -/
def pre : ProbComp ((S.kem.Plaintext × A.State) × S.RootKey) := do
  let x ← A.choose
  let rk ← $ᵗ S.RootKey
  return (x, rk)

/-- After the chain hybrid: the first `n` message keys and the chain key after them uniform. -/
def game₂ (real : Bool) : ProbComp Bool := do
  let p ← A.pre
  let ks ← idealKeys S n
  let c ← $ᵗ S.ChainKey
  A.dist real p ks c

/-- The PRG distinguisher for the last chain step, from the chain key after message `n - 1` to
message `n`'s key and the chain key after it. -/
def lastAdv (real : Bool) : PRGScheme.PRGAdversary (S.ChainKey × S.MsgKey) := fun y => do
  let p ← A.pre
  let ks ← idealKeys S n
  let k ← if real then pure y.2 else $ᵗ S.MsgKey
  A.guess p.1.2 p.2 ks y.1 k

/-- The last game, the same in both worlds. -/
def game₃ : ProbComp Bool := do
  let p ← A.pre
  let ks ← idealKeys S n
  let c ← $ᵗ S.ChainKey
  let k ← $ᵗ S.MsgKey
  A.guess p.1.2 p.2 ks c k

omit [SampleableType S.ChainKey] in
theorem root_real (real : Bool) : (rootPRF' S).prfRealExperiment (A.rootAdv n real) = A.exp n real := by
  rw [rootAdv, prfReal_oneQuery]
  rfl

theorem root_ideal (real : Bool) :
    PRFScheme.prfIdealExperiment (A.rootAdv n real) =ᵈ A.game₁ n real := by
  rw [rootAdv, prfIdeal_oneQuery]
  simp only [game₁, SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  exact .rfl

theorem game₁_eq (real : Bool) :
    A.game₁ n real = (do
      let p ← A.pre
      let c ← $ᵗ S.ChainKey
      let v := chainView S c n
      A.dist real p v.1 v.2) := by
  simp only [game₁, pre, dist, finish, bind_assoc, pure_bind]

theorem last_real (real : Bool) : A.game₂ n real =ᵈ (chainPRG S).prgRealExperiment (A.lastAdv n real) := by
  simp only [game₂, dist, PRGScheme.prgRealExperiment, chainPRG, lastAdv]
  refine (EvalDistEq.bind_right _ fun p => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

theorem last_ideal (real : Bool) : (PRGScheme.prgIdealExperiment (A.lastAdv n real)) =ᵈ A.game₃ n := by
  simp only [PRGScheme.prgIdealExperiment, lastAdv, game₃, SampleableType.uniformSample_prod_eq_bind,
    bind_assoc, pure_bind]
  -- Draw the prefix and the keys first.
  refine (EvalDistEq.bind_right _ fun c => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun p => ?_
  refine (EvalDistEq.bind_right _ fun c => OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun ks => EvalDistEq.bind_right _ fun c => ?_
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.EvalDistEq.bind_const _ _
  · simp only [↓reduceIte]
    exact .rfl

/-- **Forward secrecy.** After a later compromise that reveals the root key after a ratchet step,
the keys of the step's chain before message `n` and the chain key after message `n`, message
`n`'s key is indistinguishable from uniform, except with the advantages of explicit reductions to
`KDF_RK` as a PRF keyed by the root key and `KDF_CK` as a PRG (one hop per message up to `n`), in
each of the two worlds. -/
theorem fs_advantage_le :
    A.advantage n ≤
      ((rootPRF' S).prfAdvantage (A.rootAdv n true) +
        ∑ i ∈ Finset.range n, (chainPRG S).prgAdvantage (chainAdv A.pre (A.dist true) n i) +
        (chainPRG S).prgAdvantage (A.lastAdv n true)) +
      ((rootPRF' S).prfAdvantage (A.rootAdv n false) +
        ∑ i ∈ Finset.range n, (chainPRG S).prgAdvantage (chainAdv A.pre (A.dist false) n i) +
        (chainPRG S).prgAdvantage (A.lastAdv n false)) := by
  -- Each world is within its three terms of the common last game.
  have side : ∀ real, 𝒟[A.exp n real].boolDist 𝒟[A.game₃ n] ≤
      (rootPRF' S).prfAdvantage (A.rootAdv n real) +
        ∑ i ∈ Finset.range n, (chainPRG S).prgAdvantage (chainAdv A.pre (A.dist real) n i) +
        (chainPRG S).prgAdvantage (A.lastAdv n real) := by
    intro real
    have e1 : 𝒟[A.exp n real].boolDist 𝒟[A.game₁ n real] =
        (rootPRF' S).prfAdvantage (A.rootAdv n real) := by
      rw [PRFScheme.prfAdvantage, root_real, (A.root_ideal n real).evalDist_eq]
    have e2 : 𝒟[A.game₁ n real].boolDist 𝒟[A.game₂ n real] ≤
        ∑ i ∈ Finset.range n, (chainPRG S).prgAdvantage (chainAdv A.pre (A.dist real) n i) := by
      rw [game₁_eq]
      exact chain_hybrid_le A.pre (A.dist real) n
    have e3 : 𝒟[A.game₂ n real].boolDist 𝒟[A.game₃ n] =
        (chainPRG S).prgAdvantage (A.lastAdv n real) := by
      rw [PRGScheme.prgAdvantage, (A.last_real n real).evalDist_eq,
        (A.last_ideal n real).evalDist_eq]
    calc 𝒟[A.exp n real].boolDist 𝒟[A.game₃ n]
        ≤ 𝒟[A.exp n real].boolDist 𝒟[A.game₁ n real] +
            (𝒟[A.game₁ n real].boolDist 𝒟[A.game₂ n real] +
              𝒟[A.game₂ n real].boolDist 𝒟[A.game₃ n]) :=
          (Measure.boolDist_triangle _ _ _).trans (by gcongr; exact Measure.boolDist_triangle _ _ _)
      _ ≤ _ := by rw [e1, e3, ← add_assoc]; gcongr
  unfold advantage
  calc 𝒟[A.exp n true].boolDist 𝒟[A.exp n false]
      ≤ 𝒟[A.exp n true].boolDist 𝒟[A.game₃ n] + 𝒟[A.game₃ n].boolDist 𝒟[A.exp n false] :=
        Measure.boolDist_triangle _ _ _
    _ ≤ _ := by
        rw [Measure.boolDist_comm 𝒟[A.game₃ n]]
        exact add_le_add (side true) (side false)

end FSAdversary

end Cryptlib.Protocols.KDR
