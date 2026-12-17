# Strong Wormald colourings: progress

Branch `strong-wormald-family`, local only. Labels: PROVED (hand proof, see status), COMPUTED (with range), CONJECTURED.

## Results

1. PROVED by hand (family/PROOF.md; checked by an independent AI reviewer, not by a human expert), not yet in Lean. Goal B.
   In a copy of the 11-vertex block that does not involve xy ("plain"), the bridge is the only edge of its colour at the root, and the bridge's colour has exactly one more
   even-length path than the other colour. In the block containing xy the two numbers also differ by exactly 1.
   So in G34 the surplus of even-length paths of one colour is 1 + 1 + 1 +- 1 = 4 or 2, never 0.
2. PROVED by hand, not yet in Lean. Goal A. T a tree with all degrees 1 or 3 and t >= 1 nodes of degree 3; replace each leaf by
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

## Next steps

1. Formalise: vertex form, Lemmas 1 to 4, then induction on the tree.
2. Goal C: the argument uses bridges in two places (the root picks the bridge; components cannot leave a block).
   Look for a block with two or three outgoing edges and the same two properties.
