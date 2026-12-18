# Strong Wormald colourings: progress

Labels: LEAN (checked by Lean), PROVED (hand proof), COMPUTED (with range), CONJECTURED.

## Results

0. LEAN (18 Dec 2026). `StrongWormald.infinite_family`: for every k there is a connected cubic graph of order 34 + 24k with no Strong Wormald
   colouring. `StrongWormald.Family.inflate_no_sw`: the general theorem for trees with w != b. Axioms: propext, Classical.choice,
   Quot.sound. This settles goal A and covers goal B (Lemmas 1 to 4 are by hand in PROOF.md and, since 18 Dec 2026, by the
   same arguments in Lean; see result 7).

1. PROVED by hand (family/PROOF.md; checked by an independent AI reviewer, not by a human expert); its conclusion is in Lean. Goal B.
   In a copy of the 11-vertex block that does not involve xy ("plain"), the bridge is the only edge of its colour at the root, and the bridge's colour has exactly one more
   even-length path than the other colour. In the block containing xy the two numbers also differ by exactly 1.
   So in G34 the surplus of even-length paths of one colour is 1 + 1 + 1 +- 1 = 4 or 2, never 0.
2. PROVED by hand and LEAN. Goal A. T a tree with all degrees 1 or 3 and t >= 1 nodes of degree 3; replace each leaf by
   the block. The graph has order 12t + 22 = 2 (mod 4). If the two bipartition classes of the nodes have sizes w != b,
   it has no Strong Wormald colouring (surplus 4(w-b), changed by at most 2). Every odd t works: orders 34, 58, 82, ...
3. COMPUTED. Trees with t <= 5 (7 trees, orders 34 to 82; all trees for t <= 5): no colouring exactly when w != b. Two independent programs:
   family/frontier.cpp (dynamic programming for any cubic graph, knows nothing about blocks) and
   family/check_lemmas.py (composes exact block signatures along the tree).
   A third program, written by the reviewer without reading ours, agrees on orders 34, 46 and 58.
   Controls that do have a colouring: K3,3, random cubic graphs of order 26 and 30, the graphs T_ijk of
   arXiv:1504.03500 of order 22 to 34, and the trees with w = b (orders 46 and 70). 3K3,3 has none, as expected.
4. COMPUTED. Every lemma in PROOF.md holds for all colourings of the block (family/check_lemmas.py).
5. CONJECTURED. If w = b the graph always has a Strong Wormald colouring (true for t = 2 and the path with t = 4).
6. CHECK of the family proof (18 Dec 2026): six separate AI checkers (definition against the paper, global argument,
   Lemmas 1-2, Lemmas 3-4, Lean audit, fresh computer search). No error found. Not checked by a human expert.
   - The definition was compared with the arXiv TeX source: it is Definition 3.8 in v2 (3.9 in v1); the Lean definition
     is never stricter than the paper's. "Paths of length at least 2" is in the definition, and the result depends on it:
     without that rule G34 can be coloured (COMPUTED).
   - COMPUTED again by programs written from the definition only: no colouring for orders 34, 58, 70 (star), 82 (path
     and spider); a colouring exists for w = b (orders 46 and 70) and for 15 graphs with one block replaced.
   - The checkers found seven places where PROOF.md skipped a true step, and symbols with two meanings. PROOF.md is
     revised: the steps are written out, Lemma 3 states which colour is ahead, and T, L, w are no longer reused.
     A seventh checker re-read the revised text (no error; four wording points, applied afterwards).
   - Two wrong Lean comments found by the checkers are corrected (19 Dec 2026): `StrongWormald.lean` had "(connected)"
     inside a quotation of Problem 3.12, and `Sanity.lean` said "cubic, connected" where only cubic is proved.
7. LEAN (18 Dec 2026). Lemmas 1 to 4 of PROOF.md are formalised without enumerating colourings:
   `StrongWormaldFamily/Components.lean` (components of a coloured graph, and the lemma that one more edge inside a
   colour merges two components or changes nothing) and `StrongWormaldFamily/BlockSpec.lean` (`lemma1`, `lemma2`,
   `lemma3`, `block_surplus`, `block_plain`). The check of all 2048 colourings of the block is removed; the statements
   of `block_surplus` and `block_plain` are unchanged, and so is the rest of the proof. Axioms as before.
   - How it was done: three AI agents tried three designs (merging only; explicit components only; explicit components
     inside the two halves and merging for the two links). All three compiled. The first was rejected because it
     evaluated 22 concrete namings of the vertices; the second found that explicit components for the whole block
     need about 48 cases and switched to merging for the links. The third design was kept and reworked for reading.
   - An independent AI auditor read the final file for hidden enumeration and compared the statements with PROOF.md:
     no enumeration of colourings, no use of the old check, statements match; its minor points (two comments, one
     overstated header) are fixed. PROOF.md section 4 lists where the Lean argument is arranged differently.
   - Not done: no mathematician has compared the Lean statements with the text. The old check is in the git history
     (commit bc0e94b and earlier) and can serve as a second, independent proof of the same two statements.

## Comparison with earlier work (papers opened)

- arXiv:1504.03500: T_ijk is also a centre with three bridges to modules built on K3,3 minus an edge. Its 11-vertex module is
  not isomorphic to our block, and T_ijk of order 22, 26, 30, 34 all have a Strong Wormald colouring (COMPUTED).
- arXiv:1705.06928, Proposition 5.8: an infinite 2-connected family for order 0 (mod 4), also built from K3,3 minus an edge.
- arXiv:2610.00086: disconnected counterexamples to Wormald's conjecture (order 0 mod 4), by a parity argument on path orders.
- arXiv:2210.11458 and arXiv:2610.35274 do not settle order 2 (mod 4) for the strong version.

- arXiv:2612.24444 (Cui, 15 Dec 2026; introduction read): characterises connected cubic graphs with no 2-bisection by two
  infinite families with 3 and 9 bridges, also trees with blocks at the leaves. About vertex bisections, not this problem,
  but the closest construction found and should be cited. It also reports that Ando's conjecture is now settled.
- Literature search on 18 Dec 2026 (arXiv, OpenAlex citations, GitHub, web): no answer to Problem 3.12 and no connected family
  for order 2 (mod 4) found. Not checked: Google Scholar, Semantic Scholar (blocked), House of Graphs (blocked), the
  published JGT version (paywalled). No priority is claimed.

## Failed or superseded routes

- Counting only 2-edge and 3-edge paths (the old proof): works for G34 but gives no reason. A plain block can have surplus
  (2,1), (-1,-2) or, if cycles are allowed, (0,0), so nothing has a fixed sign. Counting all even-length paths does.
- Note: the old proof never used acyclicity. The new one does (Lemmas 1 and 2).

## Goal C: are bridges essential? (open)

The working files for this part are not in the repository. Nothing below is in Lean.

- PROVED by hand: an SWC exists if and only if V = W u B with G[W], G[B] isomorphic linear forests, where the graph of W-B edges has exactly one tree
  component and all its other components have exactly one cycle. xy can then be any edge of the tree.
- PROVED by hand: let K be K3,3 minus an edge. In a connected bridgeless cubic multigraph replace one edge by an even chain of K's (or nothing) and
  every other edge by an odd chain. The result, if simple, always has an SWC, because a bridgeless cubic graph can be cut into two connected halves of equal size.
- PROVED by hand (doubling): gadgets that always pick more than half of their outgoing edges, as our block does, exist for bridgeless graphs only if some bridgeless
  cubic graph has no such colouring even without the balance condition (no "plain colouring").
- COMPUTED: about 24600 bridgeless graphs built from gadgets with two exits, and about 60 built from the pieces of Proposition 5.8 of 1705.06928, all have an SWC.
- Failed: gadgets with two exits (their two ends choose colours independently and the surpluses cancel); repeating the 0 (mod 4) obstruction of
  Proposition 5.8 (one uncoloured edge loosens the whole structure, not just one place).

### Round 2

- PROVED by hand (reviewed by a second AI agent, not by a mathematician): a ring of an odd number of K's has no plain colouring. So such bridgeless graphs do exist, and our first guess was wrong.
- PROVED by hand, USING A COMPUTATION: a gadget with two exits has a colouring that needs to push through at most one of them, provided the 3-edge-connected components of its closure
  have at most 16 vertices. So the mechanism of our bridged block (always pushing through more than half of the exits) cannot work for those gadgets. The review found one false side
  statement (deleted; nothing used it) and three gaps (closed). The computation covers all 3-edge-connected cubic graphs up to order 16; three independent programs agree up to order 14, and two at order 16.
  Without the size limit this is CONJECTURED.
- PROVED by hand, USING A COMPUTATION (written by one AI agent, checked by another, not by a mathematician): the first half of that conjecture holds for infinitely many graphs of unlimited size.
  Formally: if a 3-edge-connected cubic graph is put together along 3-edge-cuts from cyclically 4-edge-connected pieces with at most 10 vertices, then every signature class has a "0-state"
  (the signed form of a plain colouring), except the balanced class of theta, K4 and K3,3. So every such simple graph except K3,3 has a plain colouring.
  In plain words: if a network splits into small blocks by cutting three wires at a time, each block can be shrunk to a dot without losing anything, apart from two tiny blocks that need separate care.
  The finite check behind it (orders 4 to 10, 73728 cases at order 10) was repeated with a program written from scratch, with the same result. Order 12 (4063232 cases) also passes, so 10 can be replaced by 12; at order 12 only one program has run the full check. This does not yet extend the statement about gadgets
  with two exits, which also needs the second half of the conjecture.
- COMPUTED: every connected bridgeless cubic graph of order 6, 10, 14 or 18 has an SWC (3K3,3 is bridgeless, disconnected, and has none). The smallest numbers of SWCs are 36, 144, 120 and 576.
- HEURISTIC: a guided (not exhaustive) search at order 22 met no graph with fewer than 5664 SWCs.
- COMPUTED: 17 graphs made from K3,3 by inserting K's into its edges (orders 18, 30, 42) all have an SWC. Seven of them, those with an even number of K's in each edge, have no plain
  colouring; for these the free edge xy repairs the problem. (An earlier version of this file wrongly said that all 17 have no plain colouring.)
- Failed, "necklace": put rigid two-exit gadgets in a long ring, so that the ring splits into two arcs of opposite sign, and choose three kinds of gadget whose surpluses
  two cuts cannot halve. COMPUTED with exact arithmetic for 1340 units made from 33 rigid gadgets: every unit can average the same multiple of (1, 3, -3) (surplus of
  components of sizes 1, 2, 3) in both directions, so one number decides the balance and moving the two cuts makes it zero up to rounding. This concerns averages
  for this library only. It does not prove that every ring has an SWC, and we do not know why (1, 3, -3) always occurs.

### Goal C in plain words

With bridges, each block is a room with one door, and it always pushes the same surplus out through that door. The surpluses add up and the two colours cannot match.
Without bridges every room has at least two doors. In every case we could test, the second door gives enough freedom for a surplus here to be cancelled by a surplus
there. So we found no bridgeless counterexample, but we also have no proof that there is none. The question is open.

## Next steps

1. Goal C: try to remove the limit of 16 vertices in the two-exit result.
2. The family is in the README (19 Dec 2026). A second version of the note is written and not yet published. Not yet read by a mathematician.
