# Cryptlib

*A cryptographic library for Lean.*

This library has not been audited by any third party.


## abstract

This library is an experiment in using dependent types for representing cryptographic primitives.
Instead of writing some cryptographic code in lean and then writing some theorems and proofs about it later,
we take a different approach; instead we write a dependently typed struture in lean, that represents that
data and the operations of the primitive with one or more proposition fields whose hypothesis is the same
as what we would want to prove about the cryptographic primitive. As an example take a look at our NIKE definition.
It's got a struct field called "commutes" we says that the group operation is commutative, g^x^y = g^y^x.
This is a proof burden to anyone writing an instance of the NIKE type, say for X25519, you need to prove
the "commutes" hypothesis for your specific type instance.


## cryptographic primitives

| NIKE: Non-Interactive Key Exchange |
|:---:|

Classical NIKEs, two independent implementations of the same exchange:
* X25519 — constant-time Montgomery ladder (RFC 7748)
* X25519 — group formulation over Mathlib's Weierstrass-curve API (commutativity is
  `Nat.mul_comm`, not an axiom, unlike the ladder's)

| KEM: Key Encapsulation Method |
|:---:|

* X25519, adapted to KEM via hashed ElGamal (NIKE-to-KEM adapter) — both `blake2b-xof`, hpqc's
  deployed PRF, and `sha256-v1`, a portable stand-in for implementations without BLAKE2b
* ML-KEM-768 (FIPS 203), built from [VCVio](https://github.com/dtumad/VCV-io)'s pure-Lean
  primitives (NTT, CBD, encoding) with our own `keygen`/`encaps`/`decaps` composition — checked
  against the official NIST ACVP known-answer vectors (keygen, encapsulation, decapsulation
  including implicit rejection, and both key-validity checks)
* Hedged ML-KEM-768 (`MLKEM768Hedged`): hashes the encapsulation message `m` before use,
  restoring a randomness-hedging step NIST dropped when standardizing ML-KEM from Kyber. Not
  FIPS 203, so there are no standard vectors for it
* A security-preserving KEM combiner (Giacon–Heuer–Poettering split-PRF, real BLAKE2b-256 keyed),
  generic over any number of ingredient KEMs — instantiated as an X25519 + ML-KEM-768 hybrid,
  cross-checked byte-for-byte against [hpqc](https://github.com/katzenpost/hpqc)'s own combiner
  (`MLKEM768X25519`), and the same combiner over hedged ML-KEM-768
  (`MLKEM768HedgedX25519`)

| SIGN: Cryptographic Signature Scheme |
|:---:|
* Ed25519 (RFC 8032), plain and blinded variants
* ML-DSA-65 (FIPS 204), built from [VCVio](https://github.com/dtumad/VCV-io)'s pure-Lean ML-DSA
  specification, concrete rounding, NTT and encodings, with its samplers over pure-Lean SHAKE.
  Correctness (`FIPS204.correct`: what the signer returns verifies) is proved from those
  components' laws, without VCVio's random-oracle assumption; checked against the official NIST
  ACVP known-answer vectors (key generation, deterministic and hedged signing, verification)

| AEAD: Authenticated Encryption with Associated Data |
|:---:|
* AES-256-GCM-SIV (RFC 8452), the misuse-resistant mode BACAP encrypts pigeonhole boxes with,
  built on AES-256 and POLYVAL (RFC 8452 §3)
* AES-128-GCM and AES-256-GCM (NIST SP 800-38D), one construction over an expanded key schedule
  so its laws are proved once for both; checked against Wycheproof

| HASH: Cryptographic Hash Function |
|:---:|
* SHA-512, and its truncated SHA-512/256 variant
* SHA-256
* BLAKE2b, parameterized over digest length and an optional key (RFC 7693's keyed mode) — used at
  512 bits unkeyed (BACAP, HKDF) and at 256 bits both unkeyed and keyed (the KEM combiner's PRF)
* BLAKE2b's XOF, BLAKE2Xb (blake2x.pdf) — the deployed NIKE-to-KEM adapter PRF

| MAC: Message Authentication Code |
|:---:|
* HMAC-SHA256 (RFC 2104), Sphinx's header MAC

| Stream ciphers |
|:---:|
* AES-256-CTR, Sphinx's header/routing-info stream cipher
* ChaCha20 (original/Bernstein construction, 64-bit nonce), Sphinx's deterministic RNG

| SPRP: wide-block cipher |
|:---:|
* AEZ v5, restricted to Sphinx's exact usage (τ=0, pure-SPRP mode) — encrypts Sphinx's payload

| KDF: Key Derivation Function |
|:---:|
* HKDF-BLAKE2b-512 (RFC 5869 with BLAKE2b-512 as the hash)
* HKDF-SHA256 (RFC 5869, Expand-only), Sphinx's `PacketKeys` derivation
* Argon2d, Argon2i and Argon2id (RFC 9106), the memory-hard password hash; Argon2id is the one to use

| PRF: Pseuodo Random Function |
|:---:|
* BLAKE2b XOF (`blake2b-xof`)
* SHA256 (`sha256-v1`)

| DATAstructures |
|:---:|
* Binary Merkle Hash Tree polymorphic over the hash function


## cryptographic protocol components

* The Sphinx cryptographic packet format: KEM Sphinx and NIKE Sphinx, configurable to any number of hops, any KEM or NIKE, any payload size. Binary compatible with the Katzenpost mixnet's golang Sphinx implementation — including with a post-quantum/classical hybrid KEM (X25519 + ML-KEM-768) as the per-hop KEM.

* BACAP: Blinded Cryptographic Capability. It's like having a private distributed hash table. Useful for building messaging systems.

* KDR: the KEM double ratchet (hpqc's `protocols::kdr`), the Signal double ratchet with each Diffie-Hellman step replaced by a KEM encapsulation. Functional correctness, and healing, forward secrecy and authentication as game-based reductions over VCVio. See below.


## the KEM double ratchet (KDR)

`Cryptlib/Protocols/KDR/` models hpqc's KDR v1 (`docs/kdr.md`) over a `Suite`: any cryptlib
`KEM` and `AEAD`, and the KDFs with typed keys. `Suite.v1` instantiates it with cryptlib's
HKDF-BLAKE2b-512, keyed BLAKE2b-256 and AES-256-GCM-SIV. Not modelled: header encryption,
persistence, the `max_skipped_total` and `max_skipped_age` evictions, `u32` counter exhaustion,
and the wire parser. Nothing here is checked against hpqc's test vectors.

**Functional correctness** (`Reachable.decrypt_ok`). Two honest parties send and deliver messages
in any interleaving and order; every undelivered message decrypts to its plaintext, provided it is
within the receiver's `max_skip` window (`SkipOK`) and any KEM ratchet step it starts draws good
randomness (`GoodKeys`: `RATCHET_KEYS` succeeds, its encapsulation state is `Reliable`, which is
always so for a perfectly correct KEM, and the new key's chain name is new). Dependent types carry
the KEM part: a key pair is an `OwnKey`, carrying the KEM's proof that its private key opens
encapsulations to its public key, and a session's latest ratchet step is a `Step` that can only be
built with the proof that the receiver opens it. Both parties' agreement on every KEM secret, and
so on every root and chain key, is composed from those proofs. The out-of-order bookkeeping is not
free: it is an invariant (`Session.Inv`) proved for each operation and extended to every run by
induction.

**Security.** These do not follow from the types. Each is an explicit game-based reduction, with
VCVio's games and advantages, to the assumptions in `Games.lean`: the KEM's IND-CPA security, the
`RATCHET_KEYS` hedge as a PRF keyed by its randomness, `KDF_RK` as a dual PRF, `KDF_CK` as a PRG,
and the AEAD's one-time ciphertext integrity. Each bound is a sum of the advantages of named
reductions.

| theorem | statement | bound |
|---|---|---|
| `PCSAdversary.pcs_advantage_le` | healing: a passive adversary that compromised (or chose) both parties' state cannot tell the root and chain keys of the second ratchet step after the compromise from uniform | 4 hedge-PRF + KEM IND-CPA + `KDF_RK`-PRF (keyed by the KEM secret) |
| `FSAdversary.fs_advantage_le` | forward secrecy: message `n`'s key, against a later compromise that reveals the root key after its step, the chain's earlier message keys and the chain key after `n` | 2 `KDF_RK`-PRF (keyed by the root key) + 2(`n` + 1) `KDF_CK`-PRG |
| `AuthAdversary.auth_le'` | authentication after healing: forging a message that opens under the healed chain's first message key | the healing bound + 1 `KDF_CK`-PRG + AEAD integrity |

Not covered: an adversary active while the session heals (which would need the KEM's IND-CCA
security), several sessions, and the KEM's decryption failures (`Reliable`).


## building this software

```bash
lake build
```

## testing: how to run the unit tests

Some tests load known-answer test vectors from `Cryptlib/testdata/`, vendored from
[hpqc](https://github.com/katzenpost/hpqc) and [katzenpost](https://github.com/katzenpost/katzenpost)
to ensure binary compatibility.

```bash
make test   # build everything and run every suite, reporting all failures
make help   # list every make target, including one per suite
```

Or run any suite directly:

```bash
lake exe Cryptlib.Data.test
lake exe Cryptlib.Primitives.NIKE.test
lake exe Cryptlib.Primitives.KEM.test
lake exe Cryptlib.Primitives.KEM.vectors        # NIKE-to-KEM adapter vectors from hpqc
lake exe Cryptlib.Primitives.Hash.test          # SHA-512 vectors from hpqc
lake exe Cryptlib.Primitives.Hash.hkdf_test     # HKDF-BLAKE2b raw function vectors
lake exe Cryptlib.Primitives.Hash.hkdf_structured_test  # HKDF structured instance vectors
lake exe Cryptlib.Primitives.KDF.argon2_test    # Argon2 vectors from RFC 9106 and x/crypto/argon2
lake exe Cryptlib.Primitives.Cipher.test        # AES-128/256 FIPS-197 blocks, AES-256-GCM-SIV vectors from hpqc
lake exe Cryptlib.Primitives.Cipher.aead_vectors_test  # Wycheproof ChaCha20-Poly1305, AES-128-GCM, AES-256-GCM
lake exe Cryptlib.Primitives.Sign.test
lake exe Cryptlib.Primitives.Sign.blinded_test  # blinded Ed25519 vectors from hpqc
lake exe Cryptlib.Protocols.BACAP.test         # BACAP vectors from hpqc
lake exe Cryptlib.Protocols.Sphinx.crypto_test      # Sphinx Hash/MAC/Stream/KDF/ChaCha20 vectors from katzenpost
lake exe Cryptlib.Primitives.WideBlockCipher.test    # AEZ v5 (Sphinx's SPRP) vectors from katzenpost
lake exe Cryptlib.Protocols.Sphinx.commands_test    # Sphinx routing-command wire-format vectors from katzenpost
lake exe Cryptlib.Protocols.Sphinx.nike_selftest    # NIKE-Sphinx round-trip self-tests
lake exe Cryptlib.Protocols.Sphinx.kem_selftest     # KEM-Sphinx round-trip self-tests
lake exe Cryptlib.Protocols.Sphinx.nike_vectors_test  # NIKE-Sphinx full-packet vectors from katzenpost
lake exe Cryptlib.Protocols.Sphinx.kem_vectors_test   # KEM-Sphinx full-packet vectors from katzenpost
lake exe Cryptlib.Primitives.KEM.MLKEM.mlkem_test      # ML-KEM-768 NIST ACVP known-answer vectors
lake exe Cryptlib.Primitives.Sign.MLDSA.mldsa_test     # ML-DSA-65 NIST ACVP known-answer vectors
lake exe Cryptlib.Primitives.Hash.blake2b_256_test     # BLAKE2b-256 (unkeyed and keyed) vectors from hpqc
lake exe Cryptlib.Primitives.KEM.mlkem768_x25519_combiner_test  # X25519+ML-KEM-768 hybrid vectors from hpqc
lake exe Cryptlib.Protocols.Sphinx.kem_hybrid_vectors_test     # KEM-Sphinx hybrid full-packet vectors from katzenpost
```

A few suites also have their own dedicated `make` target, for running just that piece:

```bash
make test-mlkem-kat      # just the ML-KEM-768 NIST ACVP known-answer vectors
make test-mldsa          # just the ML-DSA-65 NIST ACVP known-answer vectors
make test-hybrid-sphinx  # just the KEM-Sphinx round-trip self-test for the hybrid KEM
make test-mlkem          # both of the above, together
```

### test vector files

These JSON files in `Cryptlib/testdata/` are vendored from hpqc's or katzenpost's own
`testvectors/cmd/generate` tools, and are binary-compatible with the corresponding upstream test
vectors — the `Source` column below is each file's canonical path in its own repo (what
`scripts/verify-vectors.sh` actually compares against, not a symlink or a consuming test file):

| File | Primitive | Source |
|------|-----------|--------|
| `sha512.json` | SHA-512 | `hpqc/testvectors/primitives/sha512.json` |
| `hkdf_blake2b.json` | HKDF-BLAKE2b-512 (RFC 5869) | `hpqc/testvectors/primitives/hkdf_blake2b.json` |
| `aes_gcm_siv.json` | AES-256-GCM-SIV (RFC 8452) | `hpqc/testvectors/primitives/aes_gcm_siv.json` |
| `blinded_ed25519.json` | Blinded Ed25519 signatures | `hpqc/testvectors/primitives/blinded_ed25519.json` |
| `blake2b_256.json` | BLAKE2b-256, unkeyed and keyed (RFC 7693) | `hpqc/testvectors/primitives/blake2b_256.json` |
| `adapter_test_vectors.json` | NIKE-to-KEM adapter | `hpqc/testvectors/kem/adapter_test_vectors.json` |
| `mlkem768_x25519_combiner.json` | X25519+ML-KEM-768 hybrid combiner (both components' raw inputs and every intermediate/combined output) | `hpqc/testvectors/kem/mlkem768_x25519_combiner.json` |
| `sphinx_hash_sha512_256.json` | SHA-512/256 (Sphinx's replay-tag hash) | `katzenpost/core/sphinx/testvectors/primitives/hash_sha512_256.json` |
| `sphinx_mac_hmac_sha256.json` | HMAC-SHA256 (Sphinx's header MAC) | `katzenpost/core/sphinx/testvectors/primitives/mac_hmac_sha256.json` |
| `sphinx_stream_aes256ctr.json` | AES-256-CTR (Sphinx's header stream cipher) | `katzenpost/core/sphinx/testvectors/primitives/stream_aes256ctr.json` |
| `sphinx_kdf.json` | HKDF-SHA256 (Sphinx's `PacketKeys` derivation) | `katzenpost/core/sphinx/testvectors/primitives/kdf_sphinx.json` |
| `sphinx_chacha20_deterministic_rand.json` | ChaCha20 deterministic RNG | `katzenpost/core/sphinx/testvectors/primitives/chacha20_deterministic_rand.json` |
| `sphinx_sprp_aez.json` | AEZ v5 (Sphinx's SPRP) | `katzenpost/core/sphinx/testvectors/primitives/sprp_aez.json` |
| `sphinx_commands_vectors.json` | Sphinx routing-command wire format | `katzenpost/core/sphinx/commands/testdata/sphinx_commands_vectors.json` |
| `sphinx_nike_vectors.json` | NIKE-Sphinx full packets (10: every hop count × `withSURB`) | `katzenpost/core/sphinx/testdata/sphinx_vectors.json` |
| `sphinx_kem_vectors.json` | KEM-Sphinx full packets (10: every hop count × `withSURB`) | `katzenpost/core/sphinx/testdata/kemsphinx_vectors.json` |

`argon2.json` has no upstream file to compare against. It holds the three RFC 9106 §5 vectors
(Argon2d, Argon2i and Argon2id with a secret and associated data), and Argon2i and Argon2id tags
from Go's `golang.org/x/crypto/argon2` v0.58.0 across memory sizes, lane counts and tag lengths.
| `sphinx_kem_hybrid_vectors.json` | KEM-Sphinx full packets, X25519+ML-KEM-768 hybrid (10: every hop count × `withSURB`) | `katzenpost/core/sphinx/testdata/kemsphinx_mlkem768x25519_vectors.json` |
| `mlkem768_keygen.json`, `mlkem768_encapdecap.json`, `mlkem768_keycheck.json` | ML-KEM-768 (FIPS 203) — NIST's own official ACVP known-answer vectors, not from hpqc or katzenpost | [NIST's `usnistgov/ACVP-Server`](https://github.com/usnistgov/ACVP-Server) |
| `mldsa65_keygen.json`, `mldsa65_siggen.json`, `mldsa65_sigver.json` | ML-DSA-65 (FIPS 204) — NIST's official ACVP known-answer vectors, extracted by `scripts/extract_acvp_mldsa.py` | [NIST's `usnistgov/ACVP-Server`](https://github.com/usnistgov/ACVP-Server) |

A few more files in that directory aren't vendored input — they're output, written by this
repo's own `gen_nike_vectors`/`gen_kem_vectors`/`gen_mlkem768_x25519_combiner_vectors` (Lean-built
packets and combiner vectors, for hpqc's and katzenpost's own test suites to check against):
`lean_nike_vectors.json`, `lean_kem_vectors.json`, `lean_kem_hybrid_vectors.json`,
`lean_mlkem768_x25519_combiner_vectors.json`.

### proving the vendored vectors actually match upstream

`scripts/verify-vectors.sh` (or `make verify-vectors`) `sha256sum`-compares every vendored file
above against its source copy in a sibling `hpqc`/`katzenpost` checkout, printing both hashes side
by side:

```bash
make verify-vectors                                          # expects ../hpqc, ../katzenpost
make verify-vectors HPQC_DIR=~/hpqc KATZENPOST_DIR=~/katzenpost
```

This is nothing Cryptlib-specific — it is the same check anyone can run by hand with two
`sha256sum` invocations per file; the script just automates going through the whole list and
reports a clean pass/fail.

## benchmarks: how to run the benchmark tests

One [LeanBench](https://github.com/alok/LeanBench) executable benchmarks every registered NIKE,
every KEM (generate/encap/decap), and Sphinx packet creation/unwrap for every scheme:

```bash
make bench                                                  # everything
make bench-nike                                             # one suite: bench-nike, bench-kem, bench-sphinx
make bench BENCH_ARGS=--list                                # every bench's name
make bench BENCH_ARGS='--match "kem MLKEM768 decap"'    # one specific bench
```

Any LeanBench flag works in `BENCH_ARGS`: e.g. `--samples 5`, `--tags unwrap`, or
`--save baseline.json` then `--compare baseline.json`. To call Lake directly, use
`cd bench && lake -q --log-level=error exe cryptlib-bench ...`; without those flags Lake replays
build warnings from our dependencies first. No numbers here — they depend entirely on the machine.

## licensing

AGPLv3
