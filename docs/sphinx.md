# Notes on the Sphinx formalization

Things about `Cryptlib/Protocols/Sphinx` that are easy to miss when reading the code.

## What is assumed

`make axioms` (`lake lint`, the program `Cryptlib/check_axioms.lean`) fails if a theorem rests
on anything but Lean's three axioms and the two we declare on purpose: that the field prime of
Curve25519 is prime (`X25519.p_prime`) and that the order of its prime subgroup is prime
(`Ed25519Blinded.ell_prime`).

There is a third axiom in the library, `aez_roundTrip`: AEZ decryption inverts AEZ encryption.
We wrote AEZ in Lean and check it against test vectors, but we have not proved its round trip,
so we assume it. It is used in one place, to make AEZ a `WideBlockCipher`. No theorem rests on
it, because the Sphinx theorems are stated for any `WideBlockCipher`. It only matters when you
pick AEZ as the cipher.

## Two payload ciphers

`WideBlockCipher` is the type of a payload cipher. Its fields include the laws: encryption and
decryption keep the length, and decryption inverts encryption on blocks of at least 16 bytes.
A value of the type carries proofs of them.

- `AEZ.aez` is the cipher Katzenpost uses. Its round trip is the axiom above.
- `Lioness.lioness s h` is Lioness over any stream cipher `s` and keyed hash `h`. Its round trip
  is proved (`Lioness.decrypt_encrypt`), with no axiom. `Lioness.chacha20Blake2b` is the
  instance the Rust crate `rust-lioness` uses.
- `Lioness.sphinx` is Lioness sized for Sphinx. Sphinx gives the cipher a 48-byte key and a
  16-byte IV; Lioness wants 128 and 48. We stretch them with HKDF-SHA256-Expand. That step is
  our choice and is not part of any deployed format.

The self-test builds, routes and answers packets with both ciphers.

## Exact laws and computational security

A law that holds for every input is a field of a type. Security that holds only against
bounded adversaries is a game and a theorem about it, never a field.

`Protocols.RSOR.Scheme` is repliable onion routing after Scherer, Weis and Strufe (PoPETs
2024). Its fields include the correctness laws, so a scheme is correct by construction.
`KEMSphinx.RSOR.scheme` and the NIKE Sphinx scheme in `NIKESphinxRSOR.lean` are values of it.

A relay's key in the KEM scheme is a public key that has a private key
(`KEMSphinx.RSOR.Key`). Without that the correctness laws are false for junk keys.

The laws hold for the draws that are `reliable`: the KEM round trips and the packet can be
built. The bounds pay for the other draws as an explicit probability.

## The games differ from the paper in one place

The three properties are `forwardUnlinkable` (TLU→), `backwardUnlinkable` (SLU←) and
`tailIndistinguishable` (STI↔) in `Protocols/RSOR.lean`.

In TLU→ the second world shows a replacement onion that ends at the honest relay. Read
literally, the paper's Definition 2 lets the adversary win at once: the relay would reject a
changed payload where the original passes it on, and would fail to reply as the exit. The
paper's proof has the relay answer the replacement as it would the original. Our game says
that: a `Patch` overrides the relay's own answer. We found this by playing honest runs of both
worlds in the self-test before proving anything.

## The relay keeps answering the challenge ciphertext

The relay remembers whole headers, not KEM ciphertexts. A packet with the challenge ciphertext
and a different header is processed again. So the KEM game we reduce to has a decapsulation
oracle that refuses the challenge ciphertext (`kemExpK`), and the relay goes on answering such
packets with the game's keys (`keyedChain_le`).

## What is proved

- RSOR-Correctness, for KEM Sphinx and NIKE Sphinx.
- For KEM Sphinx and TLU→: `forwardUnlinkable_le_keyedIdeal`. The advantage is at most the
  chance of a bad draw in either world, the KEM and KDF advantages of named adversaries, and
  the distance between the two worlds once the honest relay's keys are uniform.

- The MAC step, for any keyed game (`keyedIdeal_sub_tagged_le`). If the view uses the honest
  relay's MAC key for one tag, the relay may answer the challenge ciphertext under the challenge
  header only, at the cost of a forgery against the MAC (`MAC.forgeExp`) and the bad draws.
- For KEM Sphinx and TLU→ with that step applied to both worlds:
  `forwardUnlinkable_le_tagged`. The advantage is at most the bad draws, the KEM and KDF
  advantages, a MAC forgery in either world, and the distance between the two worlds once the
  relay's keys are uniform and it answers the challenge ciphertext under the challenge header
  only.

- The payload cipher step, for each world of TLU→ (`forward_payload_le`, `short_payload_le`).
  Once the relay answers one header only, it decrypts one block per header: its log admits a
  header once (`viaDec_decOnce`). So the world is the game for a payload key used for one block
  (`WideBlockCipher.oneQueryExp`, through `PayloadGame.exp_eq`), and the cipher can be replaced
  by the ideal one at the cost of that game's advantage and the bad draws. In the ideal world
  the encrypted block is uniform, and the relay decrypts it to the sender's block and any other
  block to one uniform block.
- All of the above in one statement: `forwardUnlinkable_le_uniform`. The TLU→ advantage against
  KEM Sphinx is at most the bad draws, the KEM and KDF advantages, a MAC forgery, the one-block
  cipher advantage and the keystream generator's advantage, each in either world, and the
  distance between the two worlds played from a uniform keystream.
- The same again for the layer the adversary's original onion has at the honest relay, in
  world 1 (`short_next_le`). There the relay answers the replacement with the original's next
  layer, which depends on the keys of the original's own layer at the relay through one
  keystream (`next_setSeed`). Those keys are replaced as the first were: world 1 is a keyed game
  around that layer's ciphertext (`shortIdeal_sub_nextReal_le`), no tag under its MAC key is
  shown so the relay may reject the ciphertext (`nextIdeal_sub_reject_le`), and the keystream
  becomes uniform (`nextReject_eq_prg`).
- All of that in one statement: `forwardUnlinkable_le_next`. What is left is the distance between
  world 0 from a uniform keystream and world 1 with both keystreams uniform.

The cipher game gives the adversary a decryption oracle that answers for one block, the first
it is asked about. The relay asks it twice about the same block when it replies to an onion it
has processed, which is why the oracle remembers its block instead of answering once.

- The stream cipher step, for each world (`forward_stream_le`, `short_stream_le`). After the
  payload step the relay uses its header encryption key and IV for one keystream only, so the
  world is the real experiment of the keystream generator `keystreamPRG`
  (`forwardPayload_exp_false_eq_prg`), and the keystream can be replaced by uniform bytes at
  the cost of that generator's advantage. Each world is then a game played from a uniform
  keystream, a uniform encrypted block and the relay's MAC key.

For this step a draw is good only if the sender's block at the relay has a payload's length.
That it always has, when the onion can be built, is not proved yet.

The last comparison is in progress (`KEMSphinxTLUFinal.lean`, `KEMSphinxPad.lean`). Proved so
far:

- Rejecting the original's ciphertext, which the adversary is never shown, costs the chance
  that it sends that ciphertext (`next_hidden_le`). That chance is left as a probability
  (`nextHidden`): the KEM type has no statement yet that a ciphertext is hard to guess.
- World 1 after its draws is a relay that answers one header (`nextOwn_run`), as world 0 is.
- The payload the challenger draws when it answers a changed onion may be drawn before the game,
  because a relay processes a header once (`oracle_draw`, `patchWith_draw`).
- What the relay does with its own header for any keystream: before the end of the path it
  forwards the next layer's header with the payload it is given (`stepOf_relayFront`), at the
  end it delivers when the payload begins with the zero tag (`stepOf_relayFrontLast`).
- The relay's header on a path that goes on is its header on a path that ends at it, once the
  head of its keystream is shifted (`relayFront_eq_last`). The next layer built with other hops
  in front is the same layer once the tail of the keystream is shifted (`layerPast_shift`).
  The layers in front read only the hops in front (`wrapUp_congr`).

- After their draws the two worlds are the same game, in both positions of the relay
  (`nextDrawn_eq_forward`, `nextDrawn_eq_last`). World 0 is played with the original's
  randomness except for the seeds of the hops in front, which are the replacement's
  (`mixSeeds`), and with the relay's keystream shifted (`shiftStream`, `lastShift`). The
  conditions are that the next layer builds, the original's request is reliable at the exit,
  and the ideal cipher's second block does not begin with the zero tag. A sender's payload has
  one length whatever the request (`body_size`), so its length is not a condition.

- The relabelled draws are uniform (`evalDistEq_mixSeeds`, `evalDistEq_headTail`,
  `evalDistEq_shiftStream`, `evalDistEq_lastShift`), so the two games differ by at most the
  chance of a draw of world 1 that is not good (`final_fixed_le`, `next_final_le`).

**The TLU→ bound** is `forwardUnlinkable_le` in `KEMSphinxTLUFinal.lean`. The advantage is at
most the sum of:

- the chance of a draw on which a layer does not build or a KEM round trip fails, for each
  world and each replacement of keys;
- the cost of replacing the relay's keys, for each world and for the original's hidden layer
  (`keyedCost`: KEM and KDF);
- a forgery against the MAC, for each of the three;
- the one-block advantage against the payload cipher, for each world;
- the keystream generator's advantage, for each of the three keystreams;
- the chance that the adversary sends the hidden ciphertext (`nextHidden`);
- the chance of a draw of world 1 that is not good for the last comparison (`finalGood`): the
  original's next layer does not build, the original's request is not reliable at the exit, or
  the ideal cipher's second block begins with the zero tag.

No term is a distance between two games. The last two groups and the first are probabilities
of events on draws, not yet bounded by numbers:

- that a KEM ciphertext is hard to guess is not a law of the KEM type yet, so `nextHidden`
  has no bound;
- the chance that a layer does not build is not reduced to the KEM here yet; a first layer
  always builds (`layer_zero_builds`), so this is about seeds that are not reliable.

The zero-tag event is bounded: a draw of world 1 is not good with at most the chance that a
layer cannot be built, plus one in the number of payload tags (`prEvent_not_finalGood_le`,
from `prEvent_zeroPrefix`).

Not proved yet: those two. For NIKE Sphinx, TLU→ is proved down to its terms
(`NIKESphinx.forwardUnlinkable_le`, see the NIKE Sphinx section), SLU← is proved down to its
terms (`NIKESphinx.backwardUnlinkable_le`), and STI↔ is split through its middle world
(`NIKESphinx.tailIndistinguishable_le_mid`) with its second half bounded
(`NIKESphinx.tailSecond_le`). SLU← and STI↔ for KEM
Sphinx are below, each with its own explicit events.

### SLU← (in progress)

The self-test found the game distinguishable as first stated. In world 0 the adversary could
ask the honest sender to reply to the reply's last layer. The scheme's reply rule read any
decrypted payload whose first byte is 1 as carrying a SURB, on a reply packet too, where the
payload is not checked. The sender answered in 9 of 3000 runs, about 1 in 256, and never in
world 1. The rule now replies only to a packet the relay delivers (`RSOR.delivers`,
`RSOR.replyOf`): one that names a recipient and carries no reply block. The self-test asks the
sender in both worlds (`runBackwardSenderReply`); neither answers. NIKE Sphinx has the same
rule; with the old one its sender answered 10 of 3000 runs (`runSenderReply`).

A reply's layers are the layers of a packet over the backward path, with only the payload
swapped for the reply's (`formBack_fst`), and the reply block in the sender's payload is the
header of the first of them (`surb_fst`). So the lemmas about keyed layers proved for TLU→
apply to replies as they stand.

The machinery that puts one honest relay behind an oracle takes the relay's role as a
parameter, and `KEMSphinxProp.lean` writes any property's game as a keyed game for any of the
three roles. SLU← needs it for the sender as well as the relay.

Proved so far, in `KEMSphinxSLU.lean`: both worlds as their draws with the relay's seed drawn
on its own (`backward_play_false_evalDistEq`, `backward_play_true_evalDistEq`); both worlds
around the relay's ciphertext, at the exit and on the backward path (`backView0`,
`backView1`); and the first reduction, `backwardUnlinkable_le_keyedIdeal`: the advantage is at
most the chance of a bad draw in each world, the KEM and KDF terms for each world, and the
distance between the two keyed games with uniform keys at the relay.

World 1 reads the adversary's onion through three things only: its first layer, the header of
the reply's layer at the relay, and the header of its last forward layer (`world1With`,
`world1_eq`, for any scheme).

The MAC step is proved for both worlds (`backward0_keyedIdeal_sub_tagged_le`,
`backward1_keyedIdeal_sub_tagged_le`): the relay may answer its ciphertext under its own header
only, at the cost of a forgery. The bytes its MAC covers are the same in both worlds (`backM0`),
since both show the adversary's own onion. The closed form of a keyed layer that this needs is
stated for any route (`routeK_parts`), so one lemma serves the forward path and the reply.

A header does not use the payload cipher (`pktFn_header`, `layerF_header`). On the backward
path the relay's payload key never encrypts anything the adversary sees: the sender builds the
reply header over a dummy payload and drops that payload. So the keyed view builds the reply
header with the identity in place of the cipher, and does not depend on the relay's payload key
at all.

The payload cipher step is proved for both worlds (`backward0_payload_le`,
`backward1_payload_le`). At the exit the sender's block is the body of the last forward layer,
as in TLU→. On the backward path there is no sender's block; the relay only decrypts.

The machinery that puts a relay behind an oracle, and the payload cipher and keystream steps,
are stated once for any property and any of the three roles (`KEMSphinxProp.lean`,
`propPayloadGame`, `propStreamAdv`). TLU→ uses the same ones.

The keystream step is proved for both worlds (`backward0_stream_le`, `backward1_stream_le`),
and the steps so far are put together in `backwardUnlinkable_le_uniform`: the advantage is at
most the bad draws, the KEM and KDF terms, a MAC forgery, the one-block cipher advantage and
the keystream generator's advantage, each for both worlds, and the distance between the two
worlds played from a uniform keystream at the relay.

All of this is stated for `backwardWith W`: SLU← with any onion `W` sent on by the relay in
world 1 (`BackSwap`, `world1Of`). The relay's keys do not enter that onion, so the steps above
do not look at it. SLU← itself is `backwardWith freshSwap` (`backwardUnlinkable_eq_with`).

The plan for the rest uses a world in between, world 1′: the relay sends on an onion that is
built like a reply layer, a header over the rest of the backward path with a uniform payload.

- Worlds 1 and 1′ differ in the onion sent on only. Its last layer is the sender's, so this is
  the same chain as above around the sender's ciphertext.
- Worlds 0 and 1′, with the relay's keys used up, should be the same game after relabelling
  the relay's keystream, as in the last comparison of TLU→. At the exit this also needs the
  cipher under the reply's payload key.

Proved so far for the first: the triangle inequality through world 1′
(`backwardWith_advantage_le`), and in `KEMSphinxSLUSender.lean` the whole chain around the
sender's ciphertext for both onions (`swapPair_le_uniform`): the advantage in telling them
apart is at most the bad draws, the KEM and KDF terms, a MAC forgery, the one-block cipher
advantage and the keystream generator's advantage, each for both onions, and the distance
between the two games played from a uniform keystream at the sender. World 1′ is `replySwap`.

That last distance is bounded too (`swap_uniform_le`): the two games played from a uniform
keystream at the sender are the same run, draw for draw, off an explicit event
(`swapFinalGood`). The pieces:

- With the head of the sender's keystream shifted, the fresh onion's last header bytes are the
  reply header's (`lastShift_spec_of_size`, `lastLayer_swap`). The two end in different
  commands, a recipient and a reply.
- The layers in front split into a header that reads the header only and a payload under the
  hops' payload keys (`wrapUp_append`, `KEMSphinxWrap.lean`). So the fresh onion's block, under
  the hops in front, is the uniform payload of world 1′ (`evalDistEq_payUp`).
- The sender replies to neither under the header it refuses (`lastLayer_noreply`): a reply
  packet is not read for a SURB, and the fresh onion's block carries none.

The event asks that the hops in front have ciphertexts of a ciphertext's length, that the
fresh onion's payload has a payload's length, and that the block given for a changed payload
does not begin with the zero tag.

Not proved yet: the second point, worlds 0 and 1′; and bounds on the explicit events. What the
second point needs, as far as worked out:

- At the exit the relay answers the SURB in its payload. The reply's header is a fresh reply
  header by renaming the challenger's randomness. Its payload is the answer under the reply's
  payload key, which is uniform and used once: one more cipher step.
- On the backward path the relay sends on the reply's next layer. The relay's header in the
  two worlds agrees after shifting the head of its keystream by the difference of two routing
  informations of a hop in the middle of a path (TLU→ had a hop at the end of one). The next
  layer is a first layer over the rest of the path once the tail of the keystream stands for
  that layer's padding.
- On the backward path in world 0 the relay hands on what the ideal cipher's decryption gives.
  That is a uniform block when the block the cipher would decrypt to is uniform
  (`evalDistEq_ite_fresh`), so world 0 has to draw that block; then `oracle_draw` moves the
  draw to the front.

Proved so far for the second point, on the backward path (`KEMSphinxSLURelay.lean`):

- World 0's randomness is a mix of world 1′'s two draws (`backMix`): the seeds up to the relay
  from the first, the later seeds and the first bytes of the padding from the second
  (`joinDraw`). With the keystream shifted (`backShift`), the relay has the header it has in
  world 1′, and the layers after it are the layers over the rest of the path
  (`backShift_spec`).
- The mix and the shifted keystream are uniform (`evalDistEq_backShift`). The tail of the
  shifted keystream is a region of the second draw's padding, which nothing else reads
  (`evalDistEq_headRegion`).
- A relay processes a header once, so the ideal cipher's one answer under its header is a
  fresh block (`withDec_fresh`).

- World 1′'s patched relay is world 0's relay handing on one fresh block
  (`headerRelays_back_eq`), so at the relabelled draws the two games are the same
  (`backRun_evalDistEq`).
- For fixed keys and challenge the two games differ by at most the chance that the reply's
  next layer or the first layer over the rest of the path cannot be built (`back_fixed_le`,
  `backGoodF`).

At the exit the relay builds the reply from the SURB in its payload: the reply's payload is one
encryption of the adversary's message under the SURB's payload key. The adversary picks that
message during the game, so this step rests on a second cipher assumption, `oneEncExp`: one
encryption asked during the game, under a uniform key and IV, against a uniform block. David
agreed to this assumption on 2026-11-26. The adversary of `oneEncExp` first prepares the game it
will play, without the key, and then asks its one encryption.

Proved for the exit, for fixed keys and challenge:

- A relay that asks an oracle only for its reply under one header asks once (`viaEnc_once`);
  the relays' log holds no onion twice (`propDraw_log_nodup`).
- Under its own header the exit relay delivers the sender's message and replies with one
  encryption (`exitRelay`, `replyOf_body_enc`), so it is a relay asking for one encryption
  (`headerRelays_exit`). Nothing else in world 0's game reads the SURB's payload key
  (`exitRun0_eq`; `world0_patch` for the header the sender refuses).
- World 0 is the encrypt-once game with the cipher, up to the draws that are not good
  (`exit_real_le`, `exit_real_evalDistEq`). Good (`exitGood`): the onion and the reply can be
  built, the sender's payload has a payload's length, and the block for a changed payload has
  no zero tag.
- The world where an onion is sent on is the encrypt-once game with a uniform block, up to the
  draws that are not good or for which the onion sent on cannot be built (`exitRun1_eq`,
  `exit_ideal_le`).

The bound over the whole game (`backUniform_le`): after the first phase the challenge says
whether the relay is the exit or on the backward path. The encrypt-once adversary (`exitAdv`)
plays the exit game through its oracle in the first case and world 0 in the second. A hybrid
that plays the sent-on world at the exit and world 0 elsewhere is compared with world 0 by the
exit bounds and with the sent-on world by `back_fixed_le`. The lemma for a common prefix uses
the prefix's support (`abs_prEvent_bind_sub_le_support`), because the log is well-formed only
for draws the game can make.

The statement for SLU← is `backwardUnlinkable_le`, for `backwardWith freshSwap`, which is
`backwardUnlinkable` (`backwardUnlinkable_eq_with`). Its right side has three groups of terms:

- telling the fresh forward onion from an onion built like a reply layer, at the sender
  (`swapPair_le`);
- replacing the honest relay's keys (`backwardUnlinkable_le_uniform`): bad draws, the cost of
  the keys (KEM and KDF), a MAC forgery, the one-block cipher advantage and the keystream
  generator's advantage, each for both worlds;
- the two worlds from a uniform keystream (`backUniform_le`): the advantage against one
  encryption, and three events of draws that are not good.

Not proved yet: bounds on the explicit events (bad draws, draws that are not good). Each is a
statement about the KEM not failing, a layer being built, or a uniform block having a zero tag.

The events of the SLU← bound are being reduced to the KEM in `KEMSphinxSLUEvents.lean`. So
far: a bad draw of world 0 has a seed that is not reliable (`prEvent_backBad0_le`), and a bad
draw of world 1 has one on the path the honest relay's layer is on (`prEvent_backBad1_le`).
The same for the sender's two keyed games: a bad draw has a seed that is not reliable, the
sender's or one on the rest of the backward path (`prEvent_swapFreshBad_le`,
`prEvent_swapReplyBad_le`).
Their draws that are not good reduce the same way (`prEvent_not_swapFreshGood_le`,
`prEvent_not_swapFreshGoodP_le`, `prEvent_not_swapReplyGood_le`; `swapSeedsGood` names the
seeds that must be reliable).
A draw of the sender's last comparison is not good with the chance of one payload tag
(`prEvent_not_swapFinalGood_le`): a hop of a route has a ciphertext of the right length
whatever its seed (`kemHopCt_route_size`), so only the zero-tag event is left.
The relay's draws that are not good, in both worlds and for the payload step, have a seed
that is not reliable among the relay's and those of the hops in front of it (`relaySeedsGood`,
`backGoodAt_of_reliable`, `prEvent_not_backGood0_le` and the three like it).
The backward-path term of the last comparison is zero: there the draws are always good,
because the two layers they ask for always build (`backGoodF_holds`,
`prEvent_not_backGoodF_eq_zero`).
A forward layer builds when the sender's payload has the forward payload's length; the lemmas
take that as a fact about the geometry (`hsurb`: room for a reply block). The other event terms
of `backwardUnlinkable_le` are not reduced yet.

## STI↔ for KEM Sphinx

World 0 shows the layer of the adversary's onion at forward position `pos`; world 1 shows the
first layer of an onion with the same message over the rest of the forward path and the
backward path up to its honest relay. Two honest relays hide the difference.

- The relay before `pos`. Its layer is not shown, so its ciphertext is hidden, and its keys
  reach the shown layer through the tail of its keystream only. With that keystream uniform
  the shown layer is a first layer over the rest of the path: the same facts as for the
  backward path of SLU← (`layerPast_drop`, `fillerAtF_target`), for the forward path.
- The honest relay on the backward path. The SURB in the payload carries the reply's first
  header, built over the whole backward path in world 0 and over the path cut at the honest
  relay in world 1. The two headers differ in what that relay reads, and it answers nothing to
  the reply's layer in either world. This is the keyed game at that relay, as in TLU→.

In Lean so far (`KEMSphinxSTI.lean`, `KEMSphinxTLUNext.lean`):

- The triangle through a world in the middle (`tailPair_advantage_le`), and that
  world for KEM Sphinx (`tailMid`, `tailMidWorld`): the first layer over the rest of the forward
  path with a forward draw of its own, around the adversary's payload.
- For any keyed game that reads the node's keys through their header keystream only, and never
  shows a tag under its MAC key: the node may reject the challenge ciphertext for a MAC forgery
  (`keyedIdeal_sub_reject_le`), then the keystream step (`keyedReject_eq_prg`), together
  `keyedReal_sub_uniform_le`. The TLU→ lemmas for the original's hidden layer are corollaries.

The first half is `tailFirstHalf_le`: world 0 and the middle world are told apart with at most
`tailHalfCost`. The challenge lets the relay before the shown layer be either honest role
(`.relay` or `.back`), and the keyed game fixes the role before the adversary chooses. So the
step is done once per role, through a hybrid (`tailHyb`) that shows the middle world when that
relay has a role already handled and world 0 otherwise. One step (`tailStep_le`):

- Each hybrid world is the keyed game with the real keys, off the bad draws
  (`tail_sub_keyedReal_le`; the bad draws are `hybBad`: the relay's key pair is not a key pair,
  or the encapsulation to it fails or cannot be undone).
- `keyedReal_sub_uniform_le` takes each side to a uniform keystream.
- From a uniform keystream the hybrid world is the next one (`evalDistEq_tailViewU`), by the
  relabelling of the forward path (`fwdShift_spec`, `evalDistEq_fwdShift`).

`tailStepCost` is one side of a step: the bad draws, the replacement of the relay's keys (KEM
and KDF), a MAC forgery, and the keystream generator's advantage. `tailHalfCost` is four of
them. The chance of a bad draw is `seedFailure`, the chance that a uniform seed is not reliable
for the KEM (`prEvent_hybBad_eq`): a quantity on the KEM alone, zero for a KEM that is perfectly
correct. An encapsulation to a relay's key does not fail (`kemEncap_key`), by the KEM type's law
`encap_derived`, which every KEM here proves without an axiom.

The second half is `tailSecondHalf_le`: the middle world and world 1 are told apart with at most
`tailBackCost`. Both worlds have one shape (`backWorld`): the first layer of a request, with
the honest backward relay answering nothing to the reply's layer at its position. The request
of the middle world has the whole backward path (`midReq`), that of world 1 the path cut at the
relay (`cutReq`). For either request:

- The world is the keyed game at the honest backward relay with the real keys, off the bad
  draws (`back_sub_keyedReal_le`, `backBadK`).
- The keys are replaced by uniform ones (`keyedChain_le`), and the relay answers its ciphertext
  under the reply layer's own header only, for a MAC forgery and the draws that are not good
  (`back_keyedIdeal_sub_tagged_le`, `backGoodK`).
- The payload cipher and keystream steps take the game to a uniform keystream
  (`back_tagged_sub_stream_le`, `backStream_ideal_evalDistEq`, `backUGame`).

From a uniform keystream the two games are the same game (`backUGame_cut`). With the seeds in
front of the relay swapped and the keystream shifted (`shiftStream_path`, as in TLU→), the
world and the relays of the whole path are those of the cut path (`tailBackViewU_shift`,
`tailBack_relays_shift`). The relay's answer under its own header does not matter: the patch
hides what it forwards, and it replies to neither header, one being of a hop in the middle of a
path and the other ending a reply's path. The comparison needs the reply's next layer to be
built, and it always is: a layer past a keyed hop builds for any draw and keystream
(`layerPast_builds`). When the honest relay is the last backward hop the two requests are
the same (`cutReq_eq_midReq`).

`backSideCost` is one side: the bad draws, the replacement of the relay's keys, a MAC forgery,
the one-block advantage against the payload cipher, the keystream generator's advantage, and
the draws that are not good (twice). `tailBackCost` is two sides.

The statement is `tailIndistinguishable_le`: the advantage in STI↔ is at most `tailBackCost`
plus `tailHalfCost`. Its events, as far as they are reduced to the KEM:

- the first half's bad draws are exactly a seed that is not reliable (`seedFailure`,
  `prEvent_hybBad_eq`);
- a draw of the second half that is not good has a seed that is not reliable, the honest
  backward relay's or one of a hop in front of it (`prEvent_not_backGoodK_le`);
- a bad draw of the second half has a seed on the backward path that is not reliable
  (`prEvent_backBadK_le`): with reliable seeds every layer builds (`builds_of_reliable`,
  `Builds.layer`);

The first layer over a route always builds (`layer_zero_builds`, in `KEMSphinxBuilds.lean`): a
packet fails to build on a wrong size, a failed encapsulation, or commands that do not fit a
hop, and a route of the scheme has none of these. So "a layer does not build" is not an event
of its own for a first layer; what is left is seeds that are not reliable.

## NIKE Sphinx: what is proved, and the plan for the RSOR properties

Proved before this work, from the original Sphinx paper (Danezis, Goldberg): correctness of
wrapping and unwrapping (`NIKESphinxTheorems.lean`), integrity (§4.2, `Integrity.lean`),
wrap-resistance (§4.3, `WrapResistance.lean`) and indistinguishability (§4.4,
`Indistinguishability.lean`), each with the limits its file states.

From the RSOR paper (Scherer, Weis, Strufe), RSOR-Correctness is proved: NIKE Sphinx is a value
of `Protocols.RSOR.Scheme` (`NIKESphinxRSOR.scheme`). TLU→ is proved down to its terms
(`forwardUnlinkable_le` in `NIKESphinxTLUFinal.lean`): advantage terms on the primitives and on
two games stated for the NIKE (`keyGame`, `blindGame`), and explicit events on the draws. The
events are not bounded, and neither game is reduced to a standard assumption. SLU← is proved
down to its terms too (`backwardUnlinkable_le` in `NIKESphinxSLUSender.lean`, described at the
end of this section). STI↔ is proved down to its terms as well (`tailIndistinguishable_le` in
`NIKESphinxSTIFinal.lean`), through a middle world: the honest relay on the backward path
(`tailSecond_le`), and the relay before the shown layer, one step of a hybrid for each honest
role (`tailFront_step_le`).

The KEM Sphinx proofs do not carry over. There each hop has its own seed, and a proof replaces
one hop's keys in a game around that hop's ciphertext. NIKE Sphinx has one secret per path,
blinded hop by hop: the group element a relay receives is the sender's element raised to the
blinding factors of the hops in front, and each blinding factor is derived from that hop's
shared secret. So the layers after an honest relay depend on the sender's secret and on the
honest relay's own blinding factor.

The paper proves Sphinx secure in two steps (its §4.3 and §4.4):

1. The "Sphinx RO-KEM" satisfies a game it calls Sphinx-KEM-IND-CCA, under Gap Diffie–Hellman
   with random oracles. In that game the adversary names the other relays' keys and the honest
   relay's position. The challenger, which holds the sender's secret, hands out the first group
   element and every hop's keys and blinding factor. At the honest relay's hop the keys and the
   blinding factor are the real ones or uniform ones, and the later hops are derived from
   whichever was used. The adversary has the honest relay's decapsulation oracle.
2. TLU→, SLU← and STI↔ follow from that game with a MAC, a PRG and a PRP.

We have no random oracles: hop keys come from a KDF. So step 1 cannot be proved here as the
paper proves it. The plan is to state the game of step 1 for our NIKE and KDF and take its
advantage as the term the theorems carry, as KEM Sphinx carries the KEM and KDF terms. Gap
Diffie–Hellman is then the assumption behind that term, by the paper's Theorem 3.

In Lean so far (`NIKESphinxHeaderFn.lean`): a packet as a function of each hop's group element,
header keystream, tagging function and payload encryption (`nikePktFn`, `groupElem`). A packet
`newNIKEPacket` builds is that function's, on the group elements and keys of its blinding chain
(`createHeader_hdrTrace`, `newNIKEPacket_pktFn`); the self-test compares the two on random
inputs (`runPacketFn`).
`hopKeysWith` is the hops' keys with one hop's replaced and the later hops derived from the
replacement; with the hop's own keys it is the sender's keys (`hopKeysWith_hopKey`). The
self-test builds a packet from replaced keys and checks that the relays in front still forward
it and the relay at the replaced hop rejects it (`runReplacedKeys`).

The game is `keyGame` (`NIKESphinxGame.lean`), and `keyAdvantage` is the term the properties
will carry. The adversary, with the honest relay's oracle, chooses a path and the relay's place
on it; the challenger puts the relay's key there, draws the sender's secret, and hands over the
sender's group element and every hop's keys. In one world the keys are the sender's. In the
other the relay's four keys and the seed of its blinding factor are uniform, and the hops after
it are derived from that factor. The relay answers the element that reaches its place with the
keys handed over for it (`procImplK`), where the paper's relay refuses that element; the
adversary holds those keys, so it could answer itself. That the two forms are equivalent is not
proved in Lean, and neither is the paper's Theorem 3 (Gap Diffie-Hellman with random oracles
gives the game): our keys come from a KDF, not a random oracle.

A relay's processing now has a form that takes the hop's keys from a function of the group
element (`unwrapNIKEWith`, `procWith`); the relay is that form on the keys it derives
(`unwrapNIKE_eq_unwrapNIKEWith`, `unwrap_eq_procWith`). The self-test checks that a relay
handed the replaced keys for the arriving element accepts the layer, and does not use them for
another element.

The game's real world is the honest relay: for the element that reaches its place, a relay
derives the keys the sender derived for that place (`groupElem_eq`, `relayKeys_groupElem`), so
handed the sender's keys it answers as it does with its own key (`keysExcept_hopKeys`,
`procImplK_hopKeys`). Every blinding factor decodes, by a law of the NIKE type. An adversary
that names a place off the path loses in both worlds.

A sender's packet is `nikePktFn` on the sender's hop keys and the elements they blind
(`layer_zero_pktFn`), and `nikePktFn` reads what it is given for the path's hops only
(`nikePktFn_congr`). So the onion of the RSOR games is one function of the hop keys, and the
game's two worlds differ in the keys alone. This is not yet used: the reduction of TLU→ to the
game is the next step.

The reduction, for any property and any of the three honest roles (`NIKESphinxProp.lean`): the
relay whose keys the game replaces answers through an oracle (`viaOracle`, `viaOracle_honest`),
and an adversary of the property gives an adversary on the key game (`propAdvOf`), which draws
the other two honest relays' keys and builds the world it shows from the first group element
and the hops' keys. Played by that adversary, the key game's real world is the property's game
against the honest relays on the world built from the sender's own keys
(`keyGame_true_propAdvOf`). What is left for TLU→ is to give the worlds of that game as such
views, and then the steps on the replaced keys: MAC, keystream, payload cipher.

For TLU→ so far (`NIKESphinxTLU.lean`): the first layer of a request's onion as a view of the
forward path's first group element and its hops' keys (`onionOfKeys`), which on the sender's
own keys is the sender's onion when that onion builds (`onionOfKeys_real`). A game of a
property may be played with the honest relay's key pair drawn first (`play_evalDistEq_honAt`).
World 0 of TLU→ is the key game's real world for this view, played by `forwardAdv`, except on
draws for which the adversary's onion cannot be built (`play_false_sub_keyGame_le`, the event
`forwardBad`). The key game's other world is written out as its draws and the adversary's
second phase against a relay that answers the element of its place with the replacement
(`keyGame_false_evalDistEq_gameAll`, `viaOracle_relayImpl`). So world 0 played with the
honest relay's keys replaced differs from world 0 by at most `keyAdvantage` for `forwardAdv`
and the chance of that event. The event is not bounded yet;
whether a NIKE Sphinx packet builds should depend on the path and the geometry alone.

The steps on the replaced keys are stated for a relay whatever its packet format, so that NIKE
Sphinx and KEM Sphinx can share them. The first is the MAC step (`RelayMac.lean`,
`gameAll_sub_gameOnly_le`): a relay that answers challenge packets with keys the game holds may
answer them under the challenge header only, at the cost of a forgery against the MAC. The
format enters through two facts: what the relay accepts verifies, and under the challenge
header it uses the MAC key for that header's tag only. The NIKE relay has both facts
(`procWith_forgery`, `procWith_const` in `NIKESphinxGame.lean`), and the key game's other
world, played by `propAdvOf`, is the step's first game: the relay answers a packet with the
element of its place by the replaced keys and any other with its own key
(`keyGame_false_evalDistEq_gameAll`). Applied to it, the step says: if the world shown uses the
honest relay's MAC key for one tag only, the relay may answer the element of its place under
the challenge header only, at the cost of a forgery against the MAC and the chance of a draw
that is not good (`keyGame_false_sub_gameOnly_le`). A property has to say how its view is built
from the one tag. For that: a header uses a hop's tagging function once, on the bytes `hdrMsg`,
which do not depend on that function (`nikeHdrTrace_tagAt`, `nikePktFn_tagAt`), and two
replacements with the same blinding factor give the same keys off the replaced hop
(`hopKeysWith_congr`). So the onion uses the replaced hop's MAC key for one tag only
(`onionOfKeys_tag`), and the MAC step holds for world 0 of TLU→ (`forward_ideal_sub_only_le`):
with the honest relay's keys replaced, the relay may answer the element of the adversary's
onion under that onion's header only, at the cost of a forgery against the MAC and the chance
that the bytes its tag covers do not have a header's length. That chance is not bounded yet; it
should be zero when the onion builds. KEM Sphinx still has its own copy of the step
(`KEMSphinxKeyedMac`).

The second shared step is the payload cipher's (`Protocols/RSORPayload.lean`, `PayloadGame`,
`PayloadGame.exp_eq`): a game in which an honest relay decrypts under one header only is the
one-query game of the payload cipher, for any scheme of the RSOR games. It rests on
`viaDec_decOnce`, which was already stated for any scheme. Not yet used: world 0 of NIKE
Sphinx after its MAC step has still to be written as such a game, and KEM Sphinx has its own
copy (`KEMSphinxPayload`). For that, the NIKE relay's unwrap takes the payload decryption as a
function (`unwrapNIKEDec`); the form with a cipher is defined from it, so the body exists once.
A packet uses a hop's payload encryption once, on the block the hops after it left
(`encTrace_encAt`, `nikePktFn_encAt`), as it uses the hop's tag once.
A relay decrypts one block, the packet's payload (`unwrapNIKEDec_congr`, `procD_congr`), and a
relay with a cipher is the relay that decrypts by the cipher (`procWith_eq_procD`).
A relay that answers one element under one header only decrypts, under that header, the
onion's payload with its payload key, and under any other refuses the element
(`onlyAnsH_join`, `procWith_join`).
The honest relays' oracle, with one relay answering one header, is the one-decryption oracle of
the payload game (`oracle_onlyAnsH`, for any answer under that header). The onion uses the relay's
payload key for one encryption,
of `onionBlock` (`onionOfTag_enc`), and reads that key nowhere else (`onion_payloadKey`); a
relay handed its payload's decryption does not read it either (`procD_payloadKey`). The second
phase against a relay that answers one header is the second phase against the one-decryption
oracle (`relayImpl_onlyAnsH_run`, `relayImpl_onlyAns_run`), and the hops' keys with and without
the relay's payload key
agree off the relay (`payKeys`). World 0 after its MAC step has a payload game, `forwardPay`,
and draw by draw it is that game with the cipher (`forwardPay_run`), on draws where the bytes
under the relay's tag have a header's length and carry the relay's element, and the block the
relay encrypts has a payload's length (`payGood`). With the draws reordered so the payload key
and IV come first, this gives the payload step for world 0 (`forward_only_sub_ideal_le`): world
0 after its MAC step differs from its payload game with an ideal cipher by the one-query
advantage of `forwardPay`'s adversary against the payload cipher, and the chance of a draw
that is not good. The honest relays' logs after the first phase are well-formed
(`propDraw_log_wf`), which the cipher game needs.

For the keystream step: a relay uses its header key and IV for one keystream, so with that
keystream handed to it the relay does what it does with the stream cipher
(`unwrapNIKEDec_stream`, `constStream`, `procD_stream`), and the onion reads the relay's
header key and IV through its keystream only (`onion_streamKey`). So the payload game of world
0 with the ideal cipher is the real experiment of the keystream generator `keystreamPRG` for
the adversary `forwardStreamAdv`, which plays world 0 from the keystream it is given
(`strRun_eq`, `payExp_false_evalDistEq_prg`).

**World 0 of TLU→ for NIKE Sphinx, so far.** Each line is a proved bound:

- world 0 to the key game's real world: the chance the onion does not build
  (`play_false_sub_keyGame_le`);
- real keys to replaced keys: `keyAdvantage` of `forwardAdv`;
- any header to the challenge header only: a forgery against the MAC, and the chance that the
  tagged bytes do not have a header's length (`forward_ideal_sub_only_le`);
- from there to world 0 played from a uniform header keystream, an ideal payload cipher and one
  header: the cipher's one-query advantage, the keystream generator's advantage, and the chance
  of a draw that is not good (`forward_only_sub_stream_le`).

Added up, this is `forward_world0_le`. The events are not bounded: they should all be zero
when the request's onion builds and its body has a payload's length.

**The steps after the key replacement are stated for any world** (`FwdWorld`: the request
shown, its randomness, the relay's patch and the path whose keys are replaced). World 0 is
`fwd0`, the adversary's own request and no patch. World 1 is `fwd1`: the replacement that ends
at the honest relay, and the relay patched around the replacement's layer there. The chain
above holds for either (`forward_chain_le`), so world 1 has its first chain down to its draws
too (`play_true_evalDistEq`, `play_true_sub_keyGame_le` with the event `shortBad`,
`forward_world1_le`).

**World 1's hidden layer.** In world 1 the relay answers the replacement with what the
original would have produced, so the patch still holds the original's next layer and reply,
built from the original's own keys. The KEM proof calls this the hidden layer. It takes four
steps (`NIKESphinxTLUNext.lean`):

1. World 1 after its first chain is the key game's real world for an adversary on the original
   onion, `nextAdv`, which builds the original's next layer from the keys the game hands it.
   Proved (`prgIdeal_fwd1_sub_keyGame_le`), off the draws where the bytes under the relay's tag
   do not carry the replacement's element or the original onion cannot be built (`nextBad`).
   Its parts: the adversary's second phase on a draw (`nextPost_real`), the patch built from
   the handed keys on the original's own keys (`patchWith_real`), and the two games over the
   same draws (`keyGame_true_nextAdv`, `prgIdeal_fwd1_evalDistEq`).
2. Replace the relay's keys for the original. This costs `keyAdvantage` of `nextAdv`, by
   definition.
3. The relay refuses the original's element, which the adversary is never shown. Proved
   (`keyGame_false_nextAdv_sub_le`): it costs the chance that the adversary sends a packet
   carrying that element. The bound is stated for any relay (`Relay.gameHand_sub_le` in
   `RelayMac.lean`), and the key game's other world for `nextAdv` is such a relay game
   (`keyGame_false_nextAdv`, `nextGame`). The chance is carried, not bounded.
4. Replace the keystream through which the next layer reads the replaced header key and IV.
   Proved (`nextGame_none_evalDistEq_prgReal`): the game after step 3 is the real experiment
   of the keystream generator for an adversary, `nextStreamAdv`, that builds the original's
   next layer from the keystream it is given. No event is carried: a header built from any
   hops' keys has a header's length (`nikeHdrTrace_size`, `keysHdr_size`). Going to uniform
   bytes then costs that generator's advantage, by definition. The next layer still reads the
   replaced MAC key and blinding seed, as two more uniform draws.
   It rests on (`NIKESphinxPeel.lean`): a relay's `peel` on a header and a payload is the
   header from its keystream and blinding factor, and the payload decrypted (`peel_append`,
   `peelHdr`); so a layer of a packet is its header peeled and the block the hops after it
   left, each hop's decryption undoing its encryption (`peels_append`). Hence the layer after
   a hop reads that hop's header key and IV through its keystream only and does not read its
   payload key (`onionOfKeys_succ`, `nextOfStream`, `nextOfStream_congr`).

**The last comparison of the two worlds.** After the steps above, world 0 is played from a
uniform keystream for the relay's hop of the original onion, and world 1 from one for the
replacement and one for the original's next layer. It is proved; its parts, in the order they
were built:

1. A peeled header in closed form, for any keys. Proved (`NIKESphinxPeel.lean`): one peel
   undoes the sender's step for that hop (`peelHdr_step`, from `cascading_xor_step`); the
   padding after a hop is the tail of its keystream with the padding in front folded in
   (`padAt_step`, `padAt_size`); a hop before the last names the next hop and its tag
   (`nikeFragment_parse`). So peeling the header of a layer gives the header of the next
   (`layerHdr`, `peelHdr_layerHdr`, `hdrPeels_layerHdr`), and the original's next layer is the
   header of layer `j + 1` of the header function with the relay's keystream put in, with the
   block the later hops left (`nextOfStream_layerHdr`). Of the hops in front it reads their
   padding only.
2. The relay's answer in world 0 in the same closed form. Proved for it: what a relay
   forwards, explicitly (`procD_forward`, `procD_forward_append`), and so a relay given a
   layer before the last forwards the next layer's header and the payload decrypted
   (`procD_layerHdr`), from the bytes under a layer's tag (`hdrMsg_struct`, `peel_bytes`,
   `peel_cmdBuf`). In the games' form, with the tag and keystream held and the payload's
   decryption handed over: the relay's answer, its step and that it does not reply
   (`procD_join_layerHdr`, `stepOf_layerHdr`, `replyOf_layerHdr`). What a relay does as the
   last hop, for a recipient and no reply block (`procD_last`): it hands over what follows
   the zero tag, when that tag is zero. Not proved: world 0's game written with these.
3. The header of the layer after a hop reads the hops up to it through the padding after
   that hop only. Proved (`layerHdr_congr_tail`, `nikeHdrTrace_congr_tail`,
   `padAt_congr_from`). Still to prove with it:
   the padding of the hops in front is absorbed by the tail of the uniform keystream, and the
   relay's header on a path that goes on becomes its header on a path that ends at it by
   xoring a fixed mask into the keystream's head. Not proved. The byte lemmas for this exist
   in `KEMSphinxPad.lean` and `KEMSphinxTLUFinal.lean` and do not depend on the KEM; they are
   to be shared, not copied.
4. The comparison of the two games, as a chain. Not proved; the order planned:
   - World 0, head of the keystream shifted. The bytes under the relay's tag are the element,
     then the relay's fragment and the next layer's routing information masked by the head
     of the uniform keystream, then the padding in front (`hdrMsg_struct`). Xoring a fixed
     mask into the head turns them into the bytes of the replacement, whose path ends at the
     relay. After this the onion shown does not depend on the hops after the relay.
     Proved (`hdrMsg_shift`, at the level of the header function): what the relay's keystream
     masks is its fragment and the next layer's routing information (`hopContent`,
     `hdrMsg_content`), which read the hops in front through the padding only
     (`hopContent_congr`, `padAt_congr_rest`); shifting the head of the keystream by the
     difference of the two contents gives the replacement's bytes (`xorBytes_shift`, shared
     with the KEM proof). Two packets are then one when the bytes under the relay's tag
     agree and the hops in front are the same (`nikePktFn_shift`: the header's state at the
     relay is read off those bytes, `nikeHdrTrace_at_msg`).
     The two relays are brought to one form, `fwdRelay`: under one header the relay forwards a
     given header with the block it decrypts, and does not reply. World 0's relay, which
     answers that header from its tag and keystream (`hdrRelay`), is that form on the next
     layer's header (`hdrRelay_eq_fwdRelay`). World 1's relay with its patch, the random
     payload drawn first, is that form on the original's next layer
     (`hdrRelay_patchDrawn_eq`), when it would not reply to the replacement. These
     use `split_append` of `KEMSphinxTLUFinal.lean`, which `NIKESphinxTLUFn.lean` imports.
     Applied to world 0: a world after its payload step is a game against `hdrRelay`
     (`strRunP_eq`, `strGuess`), and world 0 on a draw, before the end of the path, is the
     game against `fwdRelay` on the next layer's header of the adversary's onion
     (`hdrRelay_onion`, `strRun_fwd0_eq`), when the header builds up to the relay's layer.
     The end of the path is not treated.
     World 1's last game refuses the original's element at the relay. The relay may answer
     it again (`prgIdeal_nextStreamAdv_sub_le`, from `Relay.gameHand_sub_le`): the game is then
     the replacement's run against the relay patched with the original's next layer
     (`finOwnRun`, by `nextPostN_real`, which is `nextPost_real` for any next layer). The cost
     is the chance that the adversary sends a packet carrying the original's element, and the
     chance of a draw on which the bytes under the relay's tag do not carry the replacement's
     element (`finCar`). Both are carried, not bounded. On a draw, before the end of the
     path, `finOwnRun` is the game that draws the random payload first and plays against
     `fwdRelay` on the header of the original's next layer (`finOwnRun_evalDistEq`, from
     `hdrRelay_patchWith_run` and `layerHdr_succ_size`), when the replacement's layer at the
     relay has the header the relay answers and the relay would not reply to it. Those two
     conditions are not proved yet. So both worlds are games against `fwdRelay` before the end
     of the path; what is left is to compare what the two relays forward (the blinding game
     and the relabelling of the keystreams), and the end of the path.
     For the blinding game, world 0 before the end of the path is written from each hop's
     keystream, tagging function, encryption and element (`fnRun`, `strRun_fwd0_fn`), so that
     the hops after the relay can be given apart from those in front. A path's functions
     spliced with those of its own later hops are the path's (`spliceAt`, `spliceAt_drop`,
     `spliceAt_blindElem`, `blindElem_drop`), and so that game reads the hops after the relay
     through `tailOf` (`fnRun_tailOf`). The one condition left on a draw of world 0 is that
     the path's header builds through the relay's layer (`pathBuilds`), which depends on the
     path alone (`nikeHdrTrace_isSome`); the length of the bytes under the relay's tag follows
     from it (`hdrMsg_size`). The adversary on the blinding game is `blindAdv`: it draws what
     world 0 draws besides the relay's blinding seed, names the sender's secret, the path and
     the relay's place, and plays the game from the hops' functions with those after the relay
     taken from what it is handed (`blindPost`); at the end of the path it plays a game `E`
     left open. Handed the path's own tail it plays world 0's run, on a draw before the end of
     a path whose header builds (`blindPost_real`; the hops in front do not read the relay's
     blinding seed, `hopKeysWith_front`). So the blinding game's side with the sender's own
     secret is world 0 over its draws with `E` at the end of the path (`world0E`), off the
     draws on which the relay is before the end of a path whose header does not build
     (`blindGame_false_sub_le`, the event `fwdBad0`). The side with an independent secret is
     the same game with the hops after the relay from that secret (`world0B`,
     `blindGame_true_evalDistEq`), so the two differ by `blindAdvantage` of `blindAdv` and the
     chance of `fwdBad0` (`world0E_sub_world0B_le`). For `world0B` against world 1, the
     comparison at the level of the hops' functions is proved (`fnRun_eq_short`): the game on
     an onion is the game that shows the first layer of a replacement cut after the relay and
     forwards a given next layer, when the hops in front agree, the bytes under the relay's
     tag agree, and the next layer's functions are the onion's after the relay with the same
     padding. It rests on: two packets are one when the bytes under the relay's tag agree
     (`nikePktFn_shift`, from `nikePktFn_front`), the first layer is the packet
     (`layerFn_zero`), and a layer that builds is its header and block (`layerFn_eq`,
     `split_append_bytes`). For its padding condition: two headers have the same padding
     after a hop when the tail of the one's keystream at that hop is the other's with the two
     paddings in front masked in (`padAt_of_tails`, `padAt_of_tail`, `xorBytes_pad`,
     `padFront_size`). The relay's keystream in world 0 that matches world 1 is `combStream`:
     its tail is the tail of world 1's keystream for the original's next layer under a fixed
     mask of the hops in front (`padMask`), so the paddings after the relay agree
     (`padAt_comb`); its head is the head of world 1's keystream for the replacement, shifted
     by the difference of what the two mask, so the bytes under the relay's tag agree
     (`hdrMsg_comb`, from `hdrMsg_shift` and `hopContent_congr`). This is the form
     `evalDistEq_headTail` of the KEM proof joins into one uniform keystream.
     World 1 on a draw is written in the terms of `fnRun_eq_short` (`finRun_layerFn`): the
     relay's header is the replacement's layer at the relay, the layer forwarded is the
     original's next layer from its own keys, and the relay's other answers are world 0's,
     because the element that reaches the relay is the same in the two worlds
     (`drawElem_fwd1`). Its conditions on the draw: the replacement's path builds, its body
     has a payload's length, the bytes under the relay's tag have their length, and the relay
     would not reply to the replacement (`finNoReply`).
     The two are joined on a draw (`blindPost_comb`): take a draw of world 1's last game
     before the end of the path; handed the tail of the original's path from the original's
     own secret, with the joined keystream for the relay (`finComb`) and a block `g` for a
     changed payload, the blinding adversary plays exactly the game `finRun_layerFn` gives for
     world 1. Its conditions: both paths build and both bodies have a payload's length. So
     world 1 on such a draw, when the relay would not reply to the replacement, is the
     blinding adversary's game on the joined keystream with `g` drawn
     (`finOwnRun_blindPost`). The draws after the game's own are `finRest`
     (`finDraw_bind`). The joined keystream
     is uniform: it reads the head of the replacement's keystream under a mask of the tail of
     the other, and that tail under a fixed mask (`finComb_eq`, `padMask_congr`), so by
     `evalDistEq_headTail` the blinding adversary's game on it is its game on one uniform
     keystream, and the draws it does not read drop out (`finRest_comb_evalDistEq`). That
     game is world 0 with the hops after the relay from an independent secret, for fixed game
     draws (`world0P`), and `world0B` is the game's draws followed by `world0P`
     (`world0B_evalDistEq`).
     For the end of the path, and for `finNoReply`: a relay given the last layer of a path
     hands over what follows the zero tag of the decrypted payload, with the hop's commands,
     when that tag is zero, and refuses otherwise (`procD_lastHdr`, from `procD_last` through
     `procD_last_append` and `nikeFragment_parse_last`; in the games' form,
     `procD_join_last`). With it, world 1's relay does not reply to the replacement before the
     end of the path (`finNoReply_of`): the replacement has no reply block (`body_get_zero`),
     and a changed payload is decrypted to a uniform block, which the relay refuses unless it
     begins with the zero tag. That last case is a carried event.
     At the end of the path the two relays have one closed form too
     (`NIKESphinxTLUExit.lean`): `lastRelay` answers one header as the last hop for a
     recipient, handing over what follows the zero tag of the decrypted block (`lastRes`). A
     relay that answers the last layer of a path is that (`hdrRelay_eq_lastRelay`; its
     blinding factor is not read), and world 1's patched relay is that for the original's
     recipient and decryption (`hdrRelay_patchWith_last`), when for the unchanged block both
     decryptions begin with the zero tag and the original's carries its message and reply,
     and for a changed block neither begins with the zero tag. Applied to world 0: on a draw
     at the end of the path it is the game against `lastRelay` for the original's recipient
     (`strRun_fwd0_last`, `hdrRelay_onion_last`, `hdrMsg_size_last`), when the path's last hop
     builds; the relay's blinding seed is not read. The exit relay's reply to the sender's
     payload is the first layer of the reply onion when the request's two paths build
     (`replyOf_body`, from `reply_spec` of the correctness proof). Applied to world 1: on a
     draw at the end of the path, the relay patched around the replacement's layer is
     `lastRelay` for the original's recipient, the unchanged block decrypted to the original's
     payload and a changed block to a uniform block (`finOwnRun_last`), when the replacement's
     path builds, both bodies have a payload's length, the original's two paths build, and
     that block does not begin with the zero tag. Two headers that end at the same hop have
     the same bytes under that hop's tag when the head of the one's keystream is the other's
     shifted by the difference of what the two mask (`hdrMsg_shift_last`). So at the end of
     the path, world 1 on a draw is world 0 on the replacement's keystream with its head
     shifted by a constant (`finOwnRun_eq_fwd0_last`, `finShift`, in
     `NIKESphinxTLUExitDraws.lean`), whatever blinding seed world 0's relay has, when both
     paths build, both bodies have a payload's length, the original's two paths build, and the
     block a changed payload is decrypted to does not begin with the zero tag. The shifted
     keystream is uniform (`finRest_last_evalDistEq`, by `evalDistEq_headPad`), and at the end
     of the path `world0P` is world 0's run on its own draws, the blinding adversary's game
     there being that run with a blinding seed of its own (`exitE`,
     `world0P_exit_evalDistEq`).
     **For fixed game draws, world 1 is `world0P`, before the end of the path and at it**
     (`fin_fixed_le`), off the draws that are not good (`finAll`): a path does not build, a
     body does not have a payload's length, the original's two paths do not build, or the
     block a changed payload is decrypted to begins with the zero tag. These are events on
     the draws alone; none is bounded. This uses `abs_prEvent_bind_sub_le_bad_dist` of
     `KEMSphinxSLURelay.lean`, which `NIKESphinxTLUFn.lean` imports; the lemma is general and
     would sit better in a shared file.
     Over the game's draws, world 1 is `world0B` off the draws that are not good (`fin_le`),
     and `world0E` with `exitE` is world 0 after its chain (`world0E_evalDistEq`).
     **TLU→ for NIKE Sphinx** is `forwardUnlinkable_le` (`NIKESphinxTLUFinal.lean`). Its
     terms: the chain of each world down to its draws (`forward_world0_le`,
     `forward_world1_le`); for the original's hidden layer in world 1, the draws that are not
     good (`nextBad`), `keyAdvantage` of `nextAdv`, the chance that the adversary sends a
     packet carrying the original's element (once when the relay starts to refuse it, once
     when it answers it again), the keystream generator's advantage for `nextStreamAdv`, and
     the draws on which the bytes under the relay's tag do not carry the replacement's
     element (`finCar`); for the last comparison, the draws of world 1 that are not good
     (`finAll`), the draws of world 0 whose path does not build (`fwdBad0`), and
     `blindAdvantage` of `blindAdv`. What it does not say: none of the events is bounded
     (several should be zero whenever the onions build, and the zero-tag event should be
     `2^(-8·payloadTagLength)`); `keyGame` and `blindGame` are games on our NIKE and KDF,
     not reduced to Gap Diffie-Hellman; the statement was not compared line by line with the
     paper's Theorem for TLU→.
     The last comparison is in nine files, so that no file is large to build:
     `NIKESphinxTLUFn.lean` (the hops' functions, no games), `NIKESphinxTLURelay.lean`,
     `NIKESphinxTLUBlind.lean`, `NIKESphinxTLUWorld1.lean`, `NIKESphinxTLUJoin.lean`,
     `NIKESphinxTLUDraws.lean`, `NIKESphinxTLUExit.lean`, `NIKESphinxTLUExitDraws.lean` and
     `NIKESphinxTLUFinal.lean`.
     Not yet proved: that `world0E` is world 0 for the right `E`; the
     two games over their draws (that the joined keystream and the relabelled draws are
     uniform, by `evalDistEq_headTail`); `finNoReply`; the end of the path.
     Proved for it: two packets that agree at the relay's hop and on the hops in front are
     the same packet, though their paths differ after the relay (`nikePktFn_front`,
     `nikeHdrTrace_front`, `encTrace_front`).
   - The relay's answer is then the header of the next layer, which reads the hops in front
     through their padding only (`procD_layerHdr`, `layerHdr_congr_tail`), and that padding
     is the tail of the uniform keystream with a fixed mask (`padAt_step`).
   - The hops after the relay: their keys and the element that reaches them come from the
     sender's secret and the replaced blinding factor. World 1 draws an independent secret
     for the original. That the two are distributed alike is a property of the NIKE
     (blinding by a uniform factor). It is stated as a game, `blindGame`, with advantage
     `blindAdvantage` (`NIKESphinxTLUFn.lean`): the adversary names a secret, a path and
     a hop, and is given what lies after the hop (`tailOf`: the element that reaches the next
     hop and the later hops' keys), from its secret or from an independent uniform one, the
     hop's blinding factor uniform. In a prime-order group with uniform scalars the advantage
     is zero; that is not proved for any NIKE here. No axiom is added. The tail of a path
     with replaced keys is `tailOf` (`tailOf_hopKeysWith`), and the next layer is a function
     of the later hops and the padding (`layerFn`, `nextOfStream_eq_layerFn`). The onion
     shown, at any layer up to the relay's, is the same function (`onionOfStream_eq_layerFn`,
     from `peels_enc`, `hdr_size`, `encTrace_size_const`). The reduction to the game is
     `blindAdv` (below).
   - World 1 after its hidden-layer steps is the same game under a relabelling of its draws.
   How the pieces fit:
   - Both final games are `strRunP`: world 0 on the original with the empty patch, world 1 on
     the replacement with `patchWith` around the original's next layer. World 1 reaches that
     form by undoing the refusal of step 3 after step 4 (`Relay.gameHand_sub_le` again, one
     more chance-of-sending term) and then `nextPost_real`.
   - The oracle of `strRunP` is `Protocols.RSOR.oracle` with pure answers, so two runs are
     compared answer by answer with `oracle_patch_congr`, after the random payload of
     `patchWith` is drawn first (`patchWith_draw`, `patchDrawn`) and identified with the ideal
     cipher's other block.
   - The replacement's path is the original's cut after the relay, so its hops' keys are the
     first keys of the original's (`hopKeysWith_cut`, `hopKeysWith_take_le`,
     `hopKeysWith_congr_hops`). The keys each final game uses are these, written out
     (`fwd0_keys`, `fwd1_keys`).
   - The onion shown is compared with `nikePktFn_front`; its hypothesis at the relay's hop
     comes from `nikeHdrTrace_at`, `hdrMsg_struct` (original) and `hdrMsg_last`
     (replacement), with the keystream's head shifted by `xorBytes_shift`.
   - The relabelling of the two uniform keystreams of world 1 into the one of world 0 is
     `evalDistEq_headTail` (in `KEMSphinxTLUFinal.lean`, independent of the KEM).
   Both cases are needed: the relay before the end of the original's path, and the relay as
   its exit, where it delivers and replies. A changed payload under the challenge header is
   answered with a random payload in world 1 and with the ideal cipher's other block in world
   0; these have to be matched as well.

SLU← for NIKE Sphinx is started (`NIKESphinxSLU.lean`): the reply block in the sender's payload
is the header of the first layer on the backward path (`surb_fst`), and a reply layer has the
header of the layer on the backward path (`formBack_fst`), as for KEM Sphinx. The games with
any onion sent on in world 1 (`backwardWith`, in `KEMSphinxSLU.lean`) are stated for any scheme
and will be used as they are. Both worlds are written as their draws with the secret of the
honest relay's path drawn apart (`backward_play_false_evalDistEq`,
`backward_play_true_evalDistEq`, `relayKey`): the forward path's secret when the relay is the
exit relay, the backward path's otherwise. The adversary's first layer is written as a
function of the backward path's first group element and hop keys, which enter through the
reply block in the sender's payload (`backOnionOfKeys`, `backHdrOfKeys`, `bodyH`, `body_eq`); on
the sender's own keys it is the sender's onion when the reply's first layer builds
(`backOnionOfKeys_real`). The layers of the reply's packet over the backward path are written
from the same keys (`backLayerOfKeys`, `backLayerOfKeys_real`), and with them world 0 around
the honest relay's keys (`backView0`, `backPlace`, the adversary `backAdv0` on the key game):
at the exit the relay's layer is the last of the forward path; on the backward path its keys
enter the adversary's onion through the reply block, and the header the sender refuses
through the reply's last layer. On the sender's own keys this view is world 0, at the exit
when the adversary's onion builds (`backView0_real_exit`) and on the backward path when the
reply's packet builds and its last layer has at least a header's length
(`backView0_real_back`). So world 0 is the key game's real world against `backAdv0`, up to
the chance of the draws on which those packets do not build (`backward_false_sub_keyGame_le`,
the event `backBad0`, not bounded). World 1 has the same step: its view around the relay's
keys carries the adversary's first layer, the header of the relay's own reply layer and the
header of the relay's own forward layer (`backView1`, `backView1_real_exit`,
`backView1_real_back`), and world 1 is the key game's real world against `backAdv1` off its
bad draws (`backward_true_sub_keyGame_le`, the event `backBad1`, not bounded). Together
(`backwardUnlinkable_le_keyGame`): the SLU← advantage is at most the two bad-draw chances,
the key-game advantage of each world's adversary, and the distance between the two key games
with the relay's keys replaced. That distance is not bounded yet. The MAC step is done
for world 0 (`backward0_keyGame_sub_macOnly_le`): the reply's packet, like the forward one,
uses the replaced hop's MAC key for one tag only (`nikePktFn_restKeys`, `peels_restKeys`,
`backOnionOfKeys_tag`, `backLayerOfKeys_tag`, `backView0_tag`), so the relay may answer the
element of its place under the challenge's header only, at the cost of a forgery and the
chance that the bytes its tag covers do not have a header's length. World 1 has the same
step (`backward1_keyGame_sub_macOnly_le`, `backView1_tag`).

The payload cipher step is stated once for any property of NIKE Sphinx, in
`NIKESphinxPay.lean` (`macOnly_sub_propPay_le`, the game `propPay`): if the bytes under the
relay's tag have a header's length, carry the element of its place and do not read its payload
key, and the world shown is some `viewE` at the encryption of some `plain` under that key, then
the game after the MAC step differs from its payload game with an ideal cipher by a one-query
advantage against the cipher and the chance of a draw that is not good. The TLU→ proof has its
own copy of this step, typed to its game (`forward_only_sub_ideal_le`); it could be restated
through the general one. The same file has the probability part of the keystream step
(`propPay_exp_false_evalDistEq_prg`, the adversary `propStreamAdv`): if the payload game with
the ideal cipher reads the relay's header key and IV through its keystream only, as some `run`
on that keystream, it is the real experiment of the keystream generator. The relay's side of
that is general too (`propStrRun`, `propPayIdealRun_eq_strRun`): the relay answers one header
and reads its keystream as given, so the game is such a `run` as soon as its tagged bytes,
the sender's block and the world shown are given from the keystream. Those three are left to
the property; SLU← does not have them yet. Towards them, `NIKESphinxSLUStream.lean` writes the reply
packet's headers in closed form: the header of each layer is `layerHdr` on the hops'
keystreams, tags and group elements (`backHdrFn`, `backLayerOfTag_fst`), and the reply
block's header is the first of them (`backHdrBytes`, `backHdrOfTag_eq`). With that, world 0
is written from the honest relay's header keystream (`backMS0`, `backPlainS0`, `backViewS0`):
at the exit by the onion with that hop's keystream given, on the backward path by the closed
forms with the keystream substituted, including the header of the last layer, which the
sender refuses. Its payload game with the ideal cipher reads the relay's header key and IV
through the keystream only (`backPay0_ideal_eq`), so it is the real experiment of the
keystream generator (`backward0_pay_evalDistEq_prg`). World 1 has the same step in
`NIKESphinxSLUStream1.lean` (`backward1_pay_evalDistEq_prg`, `backViewS1`); there the
keystream enters the relay's own reply layer, or at the exit its own forward layer. The steps
are chained in `NIKESphinxSLUChain.lean` (`backwardUnlinkable_le_stream`): the SLU← advantage
is at most, for each world, the bad-draw chance, the key-game advantage, a forgery and the
tag-length chance, the payload step's bad-draw chance and one-query advantage, and the
keystream generator's advantage, plus the distance between the two worlds played from a
uniform header keystream at the relay, an ideal payload cipher there and one header. That
distance is not bounded yet: it is the sender's chain and the last comparison. As for KEM Sphinx,
the
property itself is split through the onion built like a reply layer (`replySwap` for NIKE
Sphinx, `backwardUnlinkable_le_split` in `NIKESphinxSLUSplit.lean`): the advantage is at most
the advantage in telling the fresh forward onion from that onion in world 1 (a game at the
honest sender, bounded in `NIKESphinxSLUSender.lean`), the chained terms with that onion sent
on, and
the distance between the two worlds with it from a uniform keystream at the relay. For that
distance only the first two lemmas exist (`NIKESphinxSLURelay.lean`): a game played from the
relay's keystream is a game against the relay in the closed form of the TLU→ proof
(`propStrRun_eq_hdrRelay`), and a sender that refuses one header is part of the relays'
answers (`hdrRelay_refuse`). With them, world 0 on the backward path before its end is a
game against the forwarding relay (`backRun0_fwd`, from the general `hdrRelay_hdrFn`): under
the challenge header the relay forwards the header of the reply's next layer with the block
it decrypts, and the sender refuses the reply's last header; this holds when the reply's
header builds up to the relay's layer. World 1 there is a game against the same relay
(`backRun1_fwd`, from `hdrRelay_sentOn`): under the same header the relay forwards the onion
sent on, whatever block it is given, and the sender refuses the header that goes with it; this
holds when the reply's header builds. So before the end of the backward path the two worlds
differ in what the relay forwards and what the sender refuses. World 0 there is also written
as a run on the hops' functions (`backFnRun0`, `backRun0_fn` in `NIKESphinxSLUFn.lean`), the
form in which the hops after the relay can be replaced; the relay's tag is there its MAC on
whatever the header puts under it (`backRun0_fnMac`, from `layerHdr_tagAt`: a layer's header
uses a hop's tagging function once). And it reads the hops after the relay through what
lies after the relay only, the element that reaches the next hop and those hops' keys
(`backPost0`, `backPost0_real` in `NIKESphinxSLUTail.lean`, from `tail_splice`). Comparing the two
worlds, the last
backward hop and the exit are not done.

The comparison uses one more game on the NIKE (`dropGame`, `NIKESphinxSLUDrop.lean`). The
reply's next layer starts from the sender's element blinded by the hops up to the relay, the
relay's factor uniform; the paper's world 1 sends a fresh onion over the rest of the path,
which starts from a fresh element. That these look the same needs group structure the NIKE
type does not state, so it is a game with an advantage term and no axiom, as `blindGame` is
for TLU→: what lies after a hop comes from the adversary's secret through the hop's uniform
blinding factor (`tailOf`), or from a fresh secret over the rest of the path (`freshTail`).
World 0 gives an adversary on it (`backDropAdv`), and replacing what lies after the relay by a
fresh start costs that adversary's advantage and the chance that the reply's header does not
build from the relay's layer on (`back0E_sub_back0F_le`, the event `backBadT`, not bounded).
The world it leaves (`back0F`) is not yet shown to be world 1 with the reply-like onion. Towards
that, the reply-like onion is in closed form (`NIKESphinxSLUSwap.lean`): the header of a layer
of a sender's header-only packet is `layerHdr` on the sender's hop keys (`layer_fst_closed`),
so the onion sent on and the header that goes with it are the first and the last layer header
of a packet over the rest of the backward path (`replySwap_fst`, `replySwap_snd`), when that
packet builds. What remains for the identification is that a header over the whole
backward path is, from the relay's next hop on, a header over the rest of the path whose
filler is the long filler followed by the front of the padding. Of that only the first
byte-level lemma is proved (`padAt_drop` in `NIKESphinxSLUShift.lean`): the padding after a
later hop, past the first hops' length, is the padding of the later hops by themselves. The front
of the padding follows the hops' keystreams one hop at a time (`frontPad`, `frontPad_succ`,
`frontPad_unmask`), and a mask over two parts is a mask over each (`xorBytes_split`). On
these rests the header-trace lemma (`nikeHdrTrace_drop`, with `drop_step` and
`nikeFragment_drop`): built from the last hop back, the header over the hops after hop `j`,
with the long filler followed by the front of the padding as its filler, has at each step the
long header's routing information followed by the front of the padding that far, and the long
header's tag. So the bytes under each hop's tag and each layer's header are the long header's
(`hdrMsg_drop`, `layerHdr_drop`). In the other direction, two headers whose bytes under the
relay's tag agree are the same up to the relay, whatever lies after it (`layerHdr_front`).
These are not yet used on the draws. The comparison of the two worlds through one game
has begun in `NIKESphinxSLUJoin.lean` with one fact: the forwarding relay answers its header
once, so the block it hands on in world 0 is one uniform block (`fwdRelay_fresh`). It also has the
lemma that joins two headers at the relay: they are the
same up to the relay when what the relay's keystream head masks comes out the same
(`layerHdr_join`); the lemma for the other side of the relay, that with the hops' functions
spliced there the long header's later layers are a short header's layers
(`layerHdr_spliceAt_drop`); and the front of the padding as the tail of the relay's keystream
under a mask that does not read that keystream (`frontMask`, `frontPad_mask`,
`frontMask_congr`). World 1 on the backward path is written on the hops' functions as world
0 is (`backFnRun1`, `backRun1_fnMac`). Both are one game (`backJoinRun`, `backFnRun0_join`,
`backFnRun1_join`) on what they differ in: the header the adversary's onion carries, the header
the relay answers, the header and block it forwards, and the header the sender refuses. For
the hops after the relay, the path of a route from a hop on is the path from there on
(`path_drop_getElem!`, `path_modify_extract`), so a header spliced at the relay has, after the
relay, the layers of a header over the route from the next hop on (`layerHdr_spliceAt_route`),
and the fresh start's hop keys are the keys of that route (`backTail_keys`), the route the
onion sent on in world 1 is built over. So with a fresh start after the relay, world 0's
layers there are the layers of a sender's packet over that route from the fresh secret
(`shortHdr`, `backFresh_layerHdr`), its filler the long filler followed by the front of the
padding. For the layers up to the relay there is the keystream shift: a uniform string whose
head is masked by a function of its tail is a uniform head and a uniform tail (`maskVec`,
`maskVec_bijective`, `evalDistEq_shiftHead`), what the
relay's keystream masks reads that keystream through its tail only (`hopContent_congr_tail`),
and two headers are the same up to the relay when the head of its keystream in one is the head
in the other shifted by the difference of what the two mask (`layerHdr_shift`). Both worlds
are to be shifted onto one reference header over the backward path with a fixed reply ID; for
that, whether the header of a reply's path builds does not depend on the reply's ID
(`nikeHdrTrace_isSome_path`, `pathBuilds_surbReply`). The step itself, on the hops' functions
(`layerHdr_shift_splice`): a header whose functions are spliced at the relay, the relay's
keystream a head and a tail, is up to the relay the header from the front functions alone over
the reference path, with the relay's keystream the head shifted by the difference of what the
two mask and a zero tail. So the reference reads the head only, and the tail is left for the
filler of world 0's layers after the relay. A route's header builds when its last hop's
fragment does (`pathBuilds_route`), so a header that builds from the relay's layer on builds
whole. With these the reply's header in either world, its hops' functions spliced at the
relay, has the first layer's header and the relay's layer's header of the reference header
(`backHdr_shift`; the difference of what the two mask is `backDelta`). So world 0 with a fresh
start after the relay is, on a draw on which the reply's header builds, the shared game on the
reference header (`backRefRun`, `back0F_refRun`, with `backFrontKeys`, `filler_size`): the
relay's keystream there is its head shifted, and what the relay forwards and the sender refuses
are the first and the last layer's header of a sender's packet from the fresh secret, whose
filler is the long filler followed by the front of the padding. World 1 on a draw is the same
game (`back1_refRun`): its hops after the relay are the path's own (`tailOf`), the relay
forwards the onion sent on, and the sender refuses the header that goes with it. So on the
backward path the two worlds now differ in three things only: the shift of the relay's
keystream head, what the relay forwards, and what the sender refuses. What remains on the
backward path is on the draws. The plan: split the relay's uniform keystream into its head and
its tail; for a fixed tail the shift of the head is a bijection, so in both worlds the
reference header's keystream is a fresh uniform string; in world 0 the tail then enters the
filler of the layers after the relay only, and that filler, a prefix of the uniform filler
followed by a masked uniform string, is a longer prefix of a uniform filler
(`evalDistEq_prefix`, `evalDistEq_filler`), which with the fresh secret and the reply ID is
what world 1 draws for the onion it sends on (`replySwap_fst`, `replySwap_snd`). The draws on
which the reply's header or the onion sent on do not build are left as events. The two worlds
draw different things for the challenger, so each is first written as the shared draws (the
honest relays' keys, the adversary's first phase, the secret of the path) and then its own
(`backSet`, `propDrawOf_set`; world 1 so in `back1_pre`, its own part `back1Inner`). World 1's run
from a uniform
keystream is, on a draw on the backward path whose reply header builds, the shared game on the
reference header (`back1_run_refRun`, from `backRun1_fnMac`, `tail_splice` and
`back1_refRun`). For world 0's side of the last step: the front of the padding of a header
spliced at the relay is the tail of the relay's keystream under a mask that reads the other
hops only (`frontPad_spliceAt`), and the first layer's header of a sender's packet has a
header's length when its path's header builds (`shortHdr_zero_size`). The form both worlds are
brought to is the shared game with a sender's packet after the relay (`backTailRun`): the relay
forwards the first layer's header of a sender's packet over the route from the challenge
position on, from a secret, a reply ID and a filler, and the sender refuses its last layer's.
World 1 with the onion built like a reply layer is that game from what it draws for the onion
(`back1_tailRun`), when the reply's header and the onion build; the header of a route's path
from a hop on builds when the route's does (`pathBuilds_drop`). World 0 with a fresh start is
that game as well (`back0F_tailRun`), from the fresh secret, the reply's own ID, and the long
filler followed by the tail of the relay's keystream under a mask. So on a draw the two worlds
are one game on different arguments, and what is left is that those arguments have the same
distribution. That is argued with no Sphinx in it, in `NIKESphinxSLUDraws.lean` (the facts
on uniform strings above are there too): a uniform tuple is its components drawn one by one
(`evalDistEq_prod`, `evalDistEq_quad`); `drawsCommon` is the form both worlds come to; and
world 1's draws are that form (`evalDistEq_world1`), its keystream head shifted and the draws
it does not read dropped. World 0's draws with a fresh start are that form as well
(`evalDistEq_world0`): the block handed on is fresh, the keystream's head is shifted, the
filler after the relay becomes a longer prefix of a uniform filler, and the draws are put in
the common order. For that the shared games take the relay's decryption as a function, and world 1
hands on
one block. World 0 is instantiated: what it does with a fresh start, on a draw, is the shared
game with a sender's packet after the relay (`backPost0_tailRun`), and after the shared draws
its own draws are the common form (`backH`, `back0F_draws`), when the reply's header builds.
World 1's draws after the shared draws are the common form too (`back1_draws`), with no
condition. So after the shared draws the two worlds are equal in distribution on the backward
path. They are compared through a hybrid after the shared draws (`backMid`): world 1 at the
exit or when the reply's header does not build, the common draws on the backward path. At the
exit the hybrid's world 0 plays world 1 from the shared draws (`backE1`). World 0 with a fresh
start is the hybrid off the draws on which the reply's header does not build
(`back0F_inner_mid`). World 1 after its challenger's draws is the shared game on the backward
path when the reply's header and the onion sent on build (`back1Rest`, `back1Tail`,
`back1Rest_eq_tail`, `back1Hyb`), which after the shared draws is the hybrid (`swapDraw_bind`,
`back1Hyb_mid`); so world 1 is the hybrid off the draws on which the header builds and the
onion does not (`backBadS`, `back1_mid_le`). Together, **the backward path**
(`back0F_sub_back1_le`): world 0 with a fresh start after the relay, playing world 1 at the
exit, differs from world 1 played from a uniform keystream by at most the chance that the
relay is on the backward path and the reply's header does not build, and the chance that it
builds there and the onion sent on does not. Neither chance is bounded. With
`back0E_sub_back0F_le` this leaves, for the distance between the two worlds from a uniform
keystream, the exit case: world 0 against the hybrid that plays world 1 at the exit. The plan
for it is the KEM proof's (`KEMSphinxSLURelay.lean`, from `exitRelay` to `backUniform_le`):
under its own header the exit relay delivers the sender's message and replies with one
encryption under the SURB's payload key (`exitRelay`); so at the exit world 0 from a uniform
keystream is a game whose relay asks for one encryption (`exitRun0_eq`, `exitOracle`,
`exitOracle_once`), up to draws that are not good (`exitGood`, `exit_real_le`), and that game
is the encrypt-once game with the cipher (`exit_real_evalDistEq`); world 1 at the exit is the
same game with a uniform block for the encryption (`exitRun1_eq`, `exit_ideal_le`); so the
two differ by the advantage against one encryption (`Primitives.WideBlockCipher.oneEncExp`)
and the draws that are not good. For NIKE Sphinx the first step is there
(`NIKESphinxSLUExit.lean`): the exit relay's reply to the sender's own payload is the next
relay's name, the header of the reply's first layer, and one encryption under the SURB's
payload key (`replyOf_body_enc`); so the last-hop relay of the TLU→ proof (`lastRes`), with
the sender's block for the unchanged payload and a block without the zero tag for any other,
delivers the sender's message and replies with that encryption, and does nothing for any
other payload (`lastRes_exit`). So the relay that answers the exit's header as the last hop is
a relay whose reply under that header is one encryption given as a function
(`lastRelay_exit`, in the form `Protocols.RSOR.withEnc`; `ite_congr_inst` is a fact about
conditionals it uses). World 0 at the exit, played from a uniform keystream, is a game against
the last-hop relay (`backRun0_last`, from `propStrRun_eq_hdrRelay`, `hdrRelay_refuse` and
`hdrRelay_onion_last`), when the forward path's header builds; the sender refuses the header
of the reply's last layer. The block the last hop encrypts is the sender's (`onionBlock_last`),
so world 0 at the exit is a game whose relay replies with one encryption given as a function,
the encryption of the padded message under the SURB's payload key (`backRun0_enc`), when the
forward path's header builds, the onion and the reply can be built, the sender's payload has a
payload's length, and the block for a changed payload has no zero tag. Towards showing that
nothing else in that game reads the SURB's payload key: the onion with the last hop's
encryption given does not read the sender's payload beyond its length; it is `exitOnion` on
the forward path's draw (`onionOfStream_last`). The last-hop relay of the TLU→
proof and its closed forms (`lastRelay`, `hdrRelay_eq_lastRelay`, `hdrRelay_onion_last`) now
take a patch, so world 1 at the exit is a game against that relay under world 1's patch
(`backRun1_last`): the relay's reply under the exit's header is replaced by the onion sent on,
and the sender refuses the header that goes with it. The header that patch is keyed on, the
header of the onion's last layer, is the relay's header: the bytes under its tag, then the tag
(`onionMsgStream_size_last`, `onionOfStream_last_hdr`). With that patch absorbed into the
relay's answers, world 1 at the exit is world 0's game with one encryption in which the block
of the onion sent on stands for the encryption, its header for the header of the reply's first
layer, and the sender refuses the header that goes with it (`backRun1_enc`, with
`ite_pos_inst`, `ite_neg_inst`). So at the exit the two worlds are one game on different
arguments: the encryption (the cipher under the SURB's payload key, or a block), the header
replied with, and the header refused. That game is `backExitRun`: of the challenger's
randomness it reads the forward path's draw only. World 1 at the exit is that game
(`back1_exitRun`), and so is world 0 (`back0_exitRun`): the sender refuses the header of the
reply's last layer, and the relay replies with the header of the reply's first layer and the
encryption of the padded message under the SURB's payload key. Not yet ported: the two worlds'
draws at the exit (the headers come from different draws that nothing else reads). The game
has an oracle form (`backExitOracle`): the relay asks an oracle for its one encryption, and
with the oracle answering one block by a function it is the game with that function
(`backExitOracle_once`, from the general `Protocols.RSOR.viaEnc_once`), since after the
adversary's first phase the log is well-formed and holds no onion twice (`backDraw_log`).
For the headers world 0 replies with and refuses: every layer of a sender's header-only
packet builds and has at least a header's length when the packet builds (`layer_hdr_le`; its
proof repeats the first half of `layer_fst_closed`'s and the two could share it), so the
header of a reply's layer is the header of that layer of the SURB's packet (`formBack_hdr`),
which reads the backward path's draw and the reply's ID only, as the onion sent on in world 1
does (`backHdrOf`, `replySwap_exit`). So at the exit the two worlds are the common game on
the same forward draw, with the headers from a draw and a reply ID and with an encryption:
world 0's from the backward path's draw, its reply's ID and the cipher under the SURB's
payload key (`back0_exitHdr`), world 1's from what it draws for the onion sent on and that
onion's block (`back1_exitHdr`, when that onion builds). Their draws, with no Sphinx in the
argument (`NIKESphinxSLUDraws.lean`): a uniform string is its head and its tail drawn apart
(`evalDistEq_split`), so the SURB's key material is the cipher's key and IV; world 0's draws at
the exit are those of the encrypt-once game with the cipher (`evalDistEq_exit0`), and world 1's
those of the encrypt-once game with a uniform block (`evalDistEq_exit1`). World 0 played from
a uniform keystream is the shared draws and then its own (`back0Inner`, `back0_pre`), and
`backEX` is the exit game after the shared draws. The adversary against one encryption
(`backExitAdv`) makes the shared draws, at the exit draws what the exit game reads besides the
encryption and plays it through its oracle, and on the backward path plays world 0; its
encrypt-once game is, after the shared draws, the exit game with the cipher under a uniform
key and IV, or with a uniform block, at the exit, and world 0 on the backward path
(`oneEnc_backExitAdv`). At the exit, after the shared draws, world 0 is the exit game with the
cipher under a uniform key and IV, off the draws that are not good (`backGoodX`,
`back0_exit_real`), and world 1 with the onion built like a reply layer is the exit game with
a uniform block for the encryption, off the draws that are not good or on which the onion sent
on does not build (`back1_exit_ideal`). Under the shared draws, **the exit** (`backExit_le`):
world 0 played from a uniform keystream differs from the hybrid that plays world 1 at the exit
(`backExitMid`) by at most the advantage of `backExitAdv` against one encryption
(`Primitives.WideBlockCipher.oneEncExp`), the chance that the relay is the exit and world 0's
draws are not good, and the chance that it is the exit and world 1's draws are not good or the
onion sent on does not build. Neither chance is bounded. The game of the fresh-start step
that plays world 1 at the exit is that hybrid (`back0E_mid`), so the three steps join
(`backUniform_le`): **the two worlds from a uniform keystream**, world 0 and world 1 with the
onion built like a reply layer, differ by at most the exit's terms, the fresh start's
(`dropAdvantage` and the chance that the reply's header does not build from the relay's layer
on), and the backward path's two event chances. This is the distance
`backwardUnlinkable_le_split` leaves, and it is put into that statement:
**`backwardUnlinkable_le_sender`**, SLU← for NIKE Sphinx down to the comparison at the honest
sender. Its terms are the advantage in telling the fresh forward onion from the onion built
like a reply layer in world 1 (`swapPair`), each world's chain (key game, forgery, payload
cipher, keystream generator, and the draws those steps do not cover), the advantage against
one encryption at the exit, the advantage in `dropGame`, and the event chances above. What
this does not give: the `swapPair` term is bounded apart (the comparison at the honest sender,
below), the event chances are not bounded, and `keyGame` and `dropGame` are games on our NIKE
and KDF, not reduced to a Diffie-Hellman assumption.

The plan for the comparison at the honest sender is the KEM proof's (`KEMSphinxSLUSender.lean`,
up to `swapPair_le`). The fresh forward onion over the rest of the backward path
(`Protocols.RSOR.freshSwap`) and the onion built like a reply layer (`replySwap`) differ in
their last layer only, which is the sender's: its commands (a recipient, or a reply ID) and its
payload (the padded message, or a uniform block). So both worlds are taken, at the sender's
place, through the key game, the MAC, the payload cipher and the keystream generator, with the
steps of `NIKESphinxPay.lean` at `Role.sender`; then, from a uniform keystream at the sender
and an ideal payload cipher there, the last layer's header bytes of the one are those of the
other with the head of the keystream shifted (as in `hdrMsg_shift`), and the block under the
hops in front is uniform in both. The first step is there (`NIKESphinxSLUSender.lean`): each
of the two worlds is written as its draws, with the sender's key pair drawn first and the
secret of the path of the onion sent on drawn apart (`swapFresh_play_evalDistEq`,
`swapReply_play_evalDistEq`, with `freshSwap_draw_bind`, `replySwap_draw_bind`). The path
whose keys the key game replaces is the rest of the backward path, and the sender's place is
its last hop (`swapPlace`). Each world has its view around those keys (`swapFreshView`,
`swapReplyView`, with the request `swapReplyReq`), and on the sender's own keys the view is
the world, when the onion sent on builds (`swapFreshView_real`, `swapReplyView_real`). So
each world is the key game's real world, up to the chance that the onion sent on does not
build (`swapFresh_sub_keyGame_le`, `swapReply_sub_keyGame_le`, with the events `swapFreshBad`
and `swapReplyBad`; the sender's key is at the last hop by `getLast?_drop_of_lt`). Together
(`swapPair_le_keyGame`, with `abs_sub_le_five`): the advantage in telling the two onions apart
is at most those two chances, the key game advantage of each world's adversary, and the
distance between the two key games with the sender's keys replaced. The MAC step is there
for both worlds (`swapFresh_keyGame_sub_macOnly_le`, `swapReply_keyGame_sub_macOnly_le`): each
view uses the sender's MAC key for one tag only (`swapFreshView_tag`, `swapReplyView_tag`,
`swapFreshView_draw_tag`, `swapReplyView_draw_tag`, with `swapFreshViewTAt`,
`swapReplyViewTAt`, `swapFreshM`, `swapReplyM`, `swapFreshViewT`, `swapReplyViewT` and
`swapPos_lt`), so with the keys replaced the sender may answer under one header only, up to a
MAC forgery and the chance that the bytes under its tag do not have a header's length. The
payload cipher step is there for both worlds (`swapFresh_macOnly_sub_pay_le`,
`swapReply_macOnly_sub_pay_le`). The fresh onion uses the sender's payload key for one
encryption only, of its block at the sender (`swapFreshViewTAt_enc`, with `swapFreshPlain`,
`swapFreshW`, `swapFreshViewE`, `swapFreshGoodP`); the onion built like a reply layer does not
read that key (`swapReplyViewTAt_congr`, with `swapReplyPlain`, `swapReplyViewE`,
`swapReplyGoodP`). Both rest on `swapPay_keys`, `swapPay_peels` and `swapHops_size`. The
keystream step is there for both worlds (`swapFresh_pay_evalDistEq_prg`,
`swapReply_pay_evalDistEq_prg`): the payload game with the ideal cipher reads the sender's
header key and IV through its keystream only (`swapFreshPay_ideal_eq`,
`swapReplyPay_ideal_eq`), so it is the real experiment of the keystream generator for an
adversary that plays the world from the keystream it is given (`swapFreshMS`,
`swapFreshPlainS`, `swapFreshViewS`; `swapReplyMS`, `swapReplyPlainS`, `swapReplyViewS`, whose
headers are the closed form `backHdrFn`). The steps are joined in `swapPair_le_stream`: the
advantage in telling the two onions apart is at most the terms above for each of the two, the
advantage of each world's adversary against the keystream generator, and the distance between
the two games played from a uniform keystream at the sender. That last distance is what is
left: from a uniform keystream and an ideal payload cipher the two worlds should be equal in
distribution, by a shift of the head of the keystream and a bijection on the payload block.
Two lemmas for it are there: `withDec_eq_of_patch` (two relays that decrypt under one header
give the same oracle when their steps and replies under that header are the same once
patched) and `procD_cmds` (whatever a relay answers, its commands are those the routing
information parses to under its keystream). From the second: a relay given the last layer of
a path hands over that hop's commands (`procD_cmds_append`, `procD_lastHdr_cmds`; the middle
of the second's proof is that of `procD_lastHdr`), so it does not reply under the last layer
of a path that ends in a reply command (`replyOf_join_reply`), nor under the last layer of a
path to a recipient when the block it decrypts has no reply block (`replyOf_join_none`). That
is step 3 below, but for its use. For step 2 the fact about the cipher is there: a run of
hops' payload encryptions from the last hop's block keeps a uniform block uniform
(`evalDistEq_encTrace_last`, from `encTrace_last_size` and `encTrace_last_injective`). For
step 1 the fact about headers is there, for any two paths that end at the same hop and are
the same in front (`lastHdr_shift`, with the shifted keystream `lastShiftU`): the bytes under
the last hop's tag are the same, and with the same tag there so is every layer's header. The
fresh onion's first and last layers are in closed form (`onionOfStream_end`, with
`layerHdr_size_end`): the header of that layer of the header function, and the block the hops
from that layer on left. Put together (`swapView_shift`): on the draws on which the fresh
onion's payload has a payload's length and both headers build (`swapGood`), the world with
the fresh onion at the shifted keystream (`swapShift`) has the bytes under the sender's tag
and the view of the other world on the draws `swapToReply`, which have the same randomness
for the onion sent on and the fresh onion's block under the hops in front (`swapPayF`) as the
payload. With that, steps 1 and 2 are done but for the use of `evalDistEq_encTrace_last` in
step 4. Step 3 is done too (`swapRun_shift`): on those draws, and when the block a changed
payload is decrypted to does not begin with the zero tag, the game with the fresh onion at
the shifted keystream is the game of the other world on the draws that go with it, whatever
blocks the latter's cipher answers with. The patch refuses the one header the sender would
answer, and the sender replies to nothing under it. Step 4 is done (`swap_uniform_le`): the
two games played from a uniform keystream at the sender differ by at most the chance of a
draw that is not good (`swapFinalDraw`, `swapFinalGood`). The shifted keystream of a uniform
keystream is uniform (`evalDistEq_swapShift`, from `evalDistEq_headMask`), each game is
written with its keystream drawn last (`propIdeal_evalDistEq`, `propZ`, for any property and
role), a world's draws are the shared draws and then the challenger's own
(`swapDrawOf_set`), the fresh onion's block
under the hops in front is uniform, and its message and receiver are not read. Step 5 is done
as well. The five steps, with what each uses:

1. The headers. The fresh onion's layers are `layerFn` (`onionOfStream_eq_layerFn`,
   `layerFn_eq`), so their headers are `layerHdr` over the path that ends in the recipient;
   the other world's are `backHdrFn`, which is `layerHdr` over the path that ends in the reply
   command. With the head of the sender's keystream shifted by the difference of what the two
   last hops mask, the bytes under the sender's tag are the same (`hdrMsg_shift_last`), so the
   tag is, and so are all layers' headers (`layerHdr_front`).
2. The payload. The fresh onion's first payload is the ideal cipher's block under the hops in
   front (`encTrace`), which is a uniform block: a run of encryptions loses nothing
   (`cipher.roundTrip`, as `evalDistEq_payUp` for KEM Sphinx).
3. The sender's answers. The patch refuses the one header the sender would answer, so its
   steps are the same. It replies to nothing under that header: in the fresh world the block
   has no reply block (`procD_join_last`, `body_get_zero`) and any other block does not begin
   with the zero tag, off a bad draw; in the other world the commands are a reply command
   (`procD_cmds`), to which `replyOf` does not reply.
4. The draws: the shifted keystream is uniform (`maskVec_bijective`), the fresh onion's
   message and receiver are not read, and the two games are the same run off the draws that
   are not good (`abs_prEvent_bind_sub_le_bad`).
5. The statement of SLU← for NIKE Sphinx without the `swapPair` term.

The statement is **`backwardUnlinkable_le`** (`NIKESphinxSLUSender.lean`). The advantage in
SLU←, with the first layer of a fresh forward onion sent on, is at most the sum of two groups
of terms. The first group is the comparison at the honest sender (`swapPair_le_stream`), for
each of the two onions: the chance that it does not build, the key game advantage, a MAC
forgery and the chance that the bytes under the sender's tag do not have a header's length,
the chance of a draw on which the payload game is not exact and a one-query advantage against
the payload cipher, the advantage against the keystream generator; and then the chance of a
draw of `swapFinalDraw` that is not good. The second group is that of
`backwardUnlinkable_le_sender` for the onion built like a reply layer. What this does not
give: the event chances are not bounded by numbers, and `keyGame` and `dropGame` are games on
our NIKE and KDF, not reduced to a Diffie-Hellman assumption.

For the record, the payload cipher step at the relay. World 0 uses the general step
(`backward0_macOnly_sub_pay_le`): at the exit the relay's payload key encrypts one block, the
onion's block at the relay (`backViewTAt_exit`); on the backward path the sender encrypts
nothing under it and the world does not read it (`backViewTAt_back`), so the block is one the
challenger draws (`backPlain0`, `backViewE0`). The draws not covered are those on which the
bytes under the relay's tag do not have a header's length or do not carry the element of its
place, or at the exit the block does not have a payload's length (`backGoodP0`, not bounded).
World 1 has the same step in `NIKESphinxSLUPay.lean` (`backward1_macOnly_sub_pay_le`,
`backGoodP1` not bounded); at the exit its block is carried by the first layer and by the
relay's own forward layer, and on the backward path there is none. Two lemmas the step needs
on the backward path are `peels_append_hdr` and `hdrPeels_congr` (a peeled packet's header
does not read the payload or the hops' payload keys), and from them that a packet's header and
its later layers' headers do not read the hops' encryptions (`nikePktFn_hdr_enc`,
`nikePktFn_peels_fst`). So for two lists of hop keys that differ in payload keys only, the
bytes a tag covers in the reply's packet, the header of its first layer and the header of each
later layer are the same (`keyFns_congr`, `backMsg_congr`, `backHdrOfTag_congr`,
`backLayerOfTag_fst_congr`).

STI↔ for NIKE Sphinx is started (`NIKESphinxSTI.lean`). The world in the middle is defined as
for KEM Sphinx (`tailMidWorld`, `tailMid`: the first layer of an onion over the rest of the
forward path, with a forward draw of its own, around the payload of the adversary's onion),
and the property is split through it (`tailIndistinguishable_le_mid`, from the scheme-free
`tailPair_advantage_le`): the advantage is at most the advantage in telling the middle world
from world 1 and the advantage in telling world 0 from the middle world. The second half is
bounded, the first is not started. For the second half the two worlds have one shape
(`backWorld`, `backWorldOf`):
the first layer of a request, with the honest backward relay answering nothing to the reply's
layer at its position. The middle world is that world for the request with the whole backward
path (`midReq`, `tailMid_evalDistEq`), world 1 for the request with the path cut at the relay
(`cutReq`, `tailWorld_true`), so the second half is the game of those two
(`tailSecond_advantage_eq`). The key game step at the honest backward relay is done for that
game (`tailBack_le_keyGame`): the advantage is at most the chance that the reply's packet does
not build for either request (`tailBackBad`), the key game advantage of each world's
adversary (`tailBackAdv`), and the distance between the two key games with the relay's keys
replaced. It rests on the view of a request's world around the relay's keys (`tailBackView`,
`tailBackPlace`), which on the sender's own keys is the world (`tailBackView_real`, from
`backOnionOfKeys_real`, `backLayerOfKeys_real` and `formBack_hdr`), on the world written as
its draws with the backward path's secret drawn apart (`tailBack_play_evalDistEq`), and on the
step for one request (`tailBack_sub_keyGame_le`). The MAC step is done for either request
(`tailBack_keyGame_sub_macOnly_le`, with `tailBackViewTAt`, `tailBackView_tag`, `tailBackM`,
`tailBackViewT`, `tailBackView_draw_tag`, `tailBackPos_lt`), and so is the payload cipher
step (`tailBack_macOnly_sub_pay_le`): the world does not read the relay's payload key
(`tailBackViewTAt_congr`, `tailBackPay_keys`, with `tailBackPlain`, `tailBackViewE`,
`tailBackGoodP`). The keystream step is done as well (`tailBack_pay_evalDistEq_prg`, from
`tailBackPay_ideal_eq`): from the relay's header keystream the world is the first layer around
the reply block's header in closed form (`backOnionOfHdr`, `backHdrBytes`), with the relay
answering nothing to the header of the reply's layer at its position (`backHdrFn`); the forms
are `tailBackMS`, `tailBackPlainS`, `tailBackViewS`. The four steps are joined in
`tailBack_le_stream`: the second half is at most the terms above for each request, the
advantage of each world's adversary against the keystream generator, and the distance between
the two games played from a uniform keystream at the relay. For that distance, the comparison
of the whole backward path with the path cut at the relay, the fact about headers is there
(`midHdr_shift`, with the shifted keystream `midShiftU`, from `hdrMsg_shift`, `hopContent_congr`,
`hopContent_congr_tail` and `layerHdr_front`): a header over a path that goes on past a hop, at
that hop's keystream with its head shifted, and a header over a path that ends at the hop have
the same bytes under the hop's tag and, with the same tag there, the same header at every
layer up to it. What the hop masks on the longer path reads its keystream through the tail
only, so the shift is a mask of the head by a function of the tail. In
`NIKESphinxSTIBack.lean` this is applied to the reply's header (`tb_hdr_shift`, with the
shifted keystream `tailBackShift` and the draws `tailBackGood` on which both reply headers
build): over the whole backward path at the shifted keystream, and over the path cut at the
relay, the bytes under the relay's tag are the same and so is every layer's header up to the
relay. When the relay is the last backward hop the two paths end at the same hop, and the
lemma for that case is used (`lastHdr_shift`, now for different key functions on the two
paths). The hops up to the relay have the same keys on both paths (`tbK_front`, `tb_front`,
with the short forms `tbK`, `tbKs`, `tbTg`, `tbGe`; the elements are stated from the base
element, so that no comparison of the two key lists is left to the checker). The views
follow (`tailBackView_shift`): the world of the request with the whole backward path, at the
shifted keystream, has the bytes under the relay's tag and the view of the world of the
request with the cut path. Both worlds are written in one closed form (`tbWorld`, with
`tailBackMS_mid`, `tailBackMS_cut`, `tailBackViewS_mid`, `tailBackViewS_cut`,
`backHdrBytes_some`); the payload carries the same reply block, since the two backward paths
have the same first hop. The run follows too (`tailBackRun_shift`, with `tbHops_mid`,
`tbHops_cut`): on the good draws the game of the request with the whole path, at the shifted
keystream, is the game of the request with the cut path. The relay refuses the header of the
reply's layer at its position, and replies to nothing under it: on the whole path it is the
header of a hop in the middle (`replyOf_layerHdr`) or of the end of a reply's path, on the cut
path of the end of a reply's path (`replyOf_join_reply`). The draws are done
(`tailBack_uniform_le`, with `tailBackFinalDraw`, `tailBackIdeal_mid`, `tailBackIdeal_cut`,
`evalDistEq_tailBackShift`): the shifted keystream of a uniform keystream is uniform, so the
two games from a uniform keystream differ by at most the chance of a draw on which a reply
header does not build. So the second half is bounded: **`tailSecond_le`**. The world in the
middle and world 1 are told apart with at most the terms of `tailBack_le_stream` for each
request and that chance. The first half is split into its two steps (below). The
plan follows the KEM proof (`KEMSphinxSTI.lean`), with the steps stated once for any property
of NIKE Sphinx (`propAdvOf`, `NIKESphinxPay.lean`):

1. The first half, the relay before the shown layer (`NIKESphinxSTIFront.lean`). The hybrid
   is defined (`tailDone`, `tailHybWorld`, `tailHyb`, with `tailHyb_all`,
   `tailMidWorld_congr`, `tailWorld_zero`, `tailWorld_evalDistEq_tailHyb`), and the first half
   is split through it (`tailFirst_le_steps`): at most the advantage in telling the hybrid with
   the role `.relay` handled from the hybrid with both roles handled, and the advantage in
   telling the hybrid with no role handled from the one with `.relay` handled. For one step
   the key game at the relay is done (`tailFront_sub_keyGame_le`): a hybrid world is the key
   game's real world, off the draws on which that relay still waits for its step and the
   adversary's onion does not build (`tailFrontBad`). It rests on `tailRho`, `tailFrontOn`,
   the place `tailFrontPlace`, the view `tailFrontView` with `tailFrontView_real`, the draws
   `tailFrontDraw`, `tailFrontKey` with `evalDistEq_tailFrontKey`, and the hybrid as its draws
   (`tailFront_play_evalDistEq`). For the steps after it, the layer after a hop, its keystream
   given, reads that hop's keys through its blinding factor only (`nextOfStream_keys`, from
   `nextOfStream_eq_layerFn`, `layerHdr_congr_tail` and `encTrace_congr`): not its MAC key
   and not its payload key. So the hybrid's view with the relay's keys replaced reads them
   through its header keystream and its blinding seed only (`tailFrontView_stream`, with the
   keystream form `tailFrontViewU`, from `onionOfKeys_succ`, `keysHdr_size` and
   `hopKeysWith_congr`). With this the three general steps of `NIKESphinxPay.lean` hold for
   a hybrid world: the MAC step (`tailFront_keyGame_sub_macOnly_le`; no tag under the relay's
   MAC key is shown, so the bytes of the step only carry the element that reaches the relay,
   `tailFrontM`), the payload cipher step (`tailFront_macOnly_sub_pay_le`; that relay's
   payload key is not read) and the keystream step (`tailFront_pay_evalDistEq_prg`, from
   `tailFrontPay_ideal_eq`; the world from the keystream is `tailFrontViewS`). The steps are
   joined for the two hybrids of a step (`tailFront_le_keyGame`, `tailFront_le_stream`): the
   advantage in telling a hybrid from the one with the role `ρ` handled too is at most the
   terms above for each, the advantage of each world's adversary against the keystream
   generator, and the distance between the two games played from a uniform keystream at the
   relay. That distance is what is left of a step: where the relay still waits for its step
   the one game shows the layer after it from a uniform keystream and a uniform blinding
   seed, the other the first layer over the rest of the path under a forward draw of its own.
   It needs the fresh start after the relay (`dropGame`) and the relabelling of the
   keystream's tail as the filler of the rest of the path; it is not started. Two things are in
   place for it. The relay's place is the same for the two hybrids of a
   step (`tailFrontPlace` reads the hybrid `dn` only), so in both games the relay refuses the
   same element; and the bytes of the MAC step begin with a version no relay accepts
   (`procD_badVersion`, `tailFrontH_version`), so the relay answers nothing under the one
   header of the game. Hence the game from a uniform keystream reads the keystream and the two
   blocks through the world it shows only (`tailFrontRun_congr`), and what is left is a
   statement about the two shown worlds. The game on a world is
   `tailFrontRunW` (`tailFrontRun_world`); the hybrid with the role handled shows the world
   in the middle where the relay waited and the earlier hybrid's world elsewhere
   (`tailHybWorld_step`, `tailFrontViewS_done`). In `NIKESphinxSTIStep.lean` the shown world
   is a function of what lies after the relay (`tailFrontWT`, from the hops' functions
   spliced at the relay; `tailFrontPostW`), which with the sender's own tail is the hybrid's
   world (`tailFrontWT_real`, from `tail_splice` and `nextOfStream_eq_layerFn`). The
   adversary on `dropGame` is `tailFrontDropAdv`, and the hybrid's game from a uniform
   keystream is that game's side with the sender's own secret
   (`tailFrontIdeal_evalDistEq_drop`). With a fresh secret after the relay the shown layer is
   the first layer
   of an onion over the rest of the path from that secret, when the middle world's onion
   builds and its filler is the forward path's filler followed by the front of the padding
   (`tailFrontWT_fresh`, from `layerHdr_spliceAt_route`, `layer_zero_pktFn`,
   `tailFrontTail_keys` and `encTrace_shift`). The distribution of that filler: the front of
   the padding
   is the keystream's tail masked by the other hops' keystreams (`frontPad_spliceAt`), and
   exchanging the keystream's tail with the middle of a filler draw under that mask
   (`swapMid`) is its own inverse (`swapMid_involutive`), puts the right bytes in the filler
   (`swapMid_filler`) and keeps the draws uniform (`evalDistEq_swapFiller`). So on the draws
   of the hybrid with the role handled, the fresh-secret side shows that hybrid's world
   (`tailFrontSwapW`, `tailFrontSwapW_mid`), off the draws on which the forward path's
   header or the middle world's onion does not build (`tailFrontMidBad`). The two games as draws
   (`tailFrontIdealDone_evalDistEq`; `tailFrontDropTrue_evalDistEq`, from
   `tailFrontDrawOf_redraw` and `tailFrontCore_evalDistEq`) give the last comparison of a
   step (`tailFront_uniform_le`): the advantage of `tailFrontDropAdv` in `dropGame` and the
   chance of `tailFrontMidBad`. **One step of the hybrid is bounded** (`tailFront_step_le`).
   In `NIKESphinxSTIFinal.lean` the bounds are named (`tailBackCost` for the honest relay on
   the backward path, `tailStepCost` for one step of the hybrid, `tailHalfCost` for the two
   steps, one for each honest role), and **STI↔ holds for NIKE Sphinx**
   (`tailIndistinguishable_le`): the advantage is at most `tailBackCost` plus
   `tailHalfCost`, from `tailIndistinguishable_le_mid`, `tailSecond_le`,
   `tailFirst_le_steps` and `tailFront_step_le`. The terms are advantages against the
   primitives (the key game on the Diffie-Hellman assumption, MAC forgery, the payload
   cipher, the keystream generator, `dropGame`) and chances of draws on which a packet or a
   header does not build; the latter are not bounded further here. Two
   points on the step, the first already used. First, the key game needs a place
   for the
   role's key on every challenge, also when the hop before the shown layer has the other role
   or there is none: there the two hybrids show the same world, and the place can be a path of
   one hop with the role's own key, with a view that does not read the keys. Second, the
   layer after a keyed relay from its header keystream is `nextOfStream` of TLU→
   (`nextOfStream_eq_layerFn`), so the comparison with a first layer over the rest of the path
   should reuse TLU→'s last comparison (`NIKESphinxTLUNext.lean` and the files after it,
   with `blindGame`) rather than be built again. In order:
   - The hybrid over the relay's role, as for KEM Sphinx (`tailHyb`, `tailDone`, `tailRho` in
     `KEMSphinxSTI.lean`): the challenge lets that relay be `.relay` or `.back`, the key game
     fixes the role first, so the step is done once per role. When the shown layer is the
     first there is no relay and world 0 is the middle world after renaming the forward draw.
   - For one role: the hybrid world as its draws, with the forward path's secret drawn apart
     (`play_evalDistEq_honAt`, `evalDistEq_setKey`), and its view around the relay's keys
     (`propAdvOf` at that role, place: the forward path and the hop before the shown layer).
     The shown layer reads the relay's keys through the tail of its header keystream and its
     blinding factor only: no tag under its MAC key is shown and its payload key is not used.
   - The MAC step with no tag shown (the relay refuses the element of its place; this is the
     case `noneAns`), then the keystream step (`propPay_exp_false_evalDistEq_prg` after a
     payload step that changes nothing, or a direct step as `keyedReal_sub_uniform_le` for KEM
     Sphinx).
   - The hops after the relay from a secret of their own: the fresh start after a hop
     (`dropGame`, used as in `back0E_sub_back0F_le` for the backward path of SLU←).
   - From a uniform keystream and that secret, the layers after the relay are the layers over
     the rest of the path under a forward draw of their own: the tail of the keystream gives
     the filler (`layerHdr_drop`, `nikeHdrTrace_drop`, `padAt_drop`, `frontPad` in
     `NIKESphinxSLUShift.lean`; `fwdShift_spec`, `evalDistEq_fwdShift` for KEM Sphinx), and
     the payload is under the keys of the hops from the shown layer on.
2. The second half, the honest relay on the backward path. The two worlds are the first layer
   of a request whose backward path is whole, or cut at the relay. At the relay: the key game,
   the MAC step, the payload cipher step and the keystream step, as in SLU←. From a uniform
   keystream the header over the whole path is the header over the cut path at a shifted
   keystream, and the relay answers nothing to the reply's layer in either world.
3. The statement of STI↔ for NIKE Sphinx from the two halves.

## How the bounds are built

The structural lemmas are stated for packets built from any keys (`newKEMPacketFrom`), not only
from keys the KDF derives. A packet with uniform keys at one hop is covered by taking the KDF
that returns those keys whatever its input (`keysKDF`). So the lemmas about real packets are
corollaries, and the same lemmas serve the games after the keys are replaced.

A step that changes how the relay answers is one use of `Util.UntilBad`: two oracles without
state that agree except on bad queries differ by at most the chance of a bad query, counted on
the second oracle with a record of its queries. A reduction answers as the second oracle does
and hands the record to its own challenger.

## Checks

`make test` runs every suite, including the Katzenpost vectors and honest runs of the three
games in both worlds. `make axioms` is the axiom check above. A security bound has no
executable test; its check is the honest run of its game and a comparison with the paper.
