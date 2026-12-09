# Five graph-theory problems: counterexamples and a proof

The first four sections cover the Graffiti.pc conjectures. The last covers Problem 3.12 of Abreu, Goedgebeur, Labbate and Mazzuoccolo.

Throughout, G is a finite simple graph on vertex set V with n = |V|, and Ḡ is its complement.

The invariants, with the conventions of the *Written on the Wall II* (WOWII) glossary:

* **α(G)**: the independence number.
* **α_core(G)**: the number of vertices lying in *every* maximum independent set.
* **μ(G)**: the matching number.
* **γ_t(G)**: the total domination number. This is the least |D| such that every vertex, including those in D, has a neighbour in D.
* **dist_even(v)**: the number of vertices u with d(v,u) even. This counts v itself.
* **λ_H(v)**: the local independence of v in H, i.e. α of the subgraph of H induced by N_H(v). For H = Ḡ this equals ω(G − N_G[v]).
* **freq(λ_min(H))** and **freq(λ_max(H))**: the number of vertices v at which λ_H(v) attains its minimum or maximum value.
* **path(G)**: the number of vertices of a largest induced path.
* **p(G)**: the path cover number, the minimum number of vertex-disjoint paths covering V.

---

## Conjecture 281 is false

> **WOWII 281.** If G is connected with n > 2, then γ_t(G) ≤ freq(λ_min(Ḡ)) + μ(G).

**Construction (m ≥ 1).** Take a hub h and two disjoint triangles T₁ and T₂, and join h to all six triangle vertices. Then attach m pendant paths h – s_i – a_i – b_i for i = 1, …, m. This gives n = 7 + 3m vertices.

**Local independence in Ḡ.** In G, the vertices outside N[h] are the a_i and b_i, which induce a perfect matching. So λ_Ḡ(h) = ω(G − N[h]) = 2.

Every other vertex u is non-adjacent to all of at least one triangle, so G − N[u] contains a triangle and λ_Ḡ(u) ≥ 3. Hence λ_min(Ḡ) = 2 and **freq = 1**.

**Total domination.** Each leaf b_i forces a_i ∈ D. Each a_i must itself be dominated, which needs s_i or b_i in D: one more vertex per path. The triangle vertices need a dominator distinct from all of these. So γ_t ≥ 2m + 1, and {h} ∪ {s_i} ∪ {a_i} attains it: **γ_t = 2m + 1**.

**Matching number.** Every edge either meets {h, a₁, …, a_m} or lies inside a triangle, and a matching uses at most one edge per triangle. So μ ≤ m + 3, which is attained: **μ = m + 3**.

So the conjecture requires 2m + 1 ≤ m + 4, i.e. m ≤ 3. **For m ≥ 4 it fails, with gap m − 3.** The Lean file formalizes the case m = 4 (n = 19: γ_t = 9 > 1 + 7).

---

## Conjecture 302 is false

> **WOWII 302.** If G is connected with n > 2, then γ_t(G) ≤ min_v dist_even(v) + freq(λ_max(Ḡ)).

**Counterexample (n = 18, 40 edges).** The vertices are v₀; y₀, y₁, y₂, y₃; a; w₁, w₂, w₃; b₁, …, b₆; z₁, z₂, z₃. The edges are:

* v₀y_i (i = 1, 2, 3), y₀a, y_ia, y_iw_i, w_ib_i, w_iz_i, z_ib_{i+3};
* all edges of the 7-clique K = {a, b₁, …, b₆}.

Its invariants:

* **γ_t = 7.** The open neighbourhoods of y₀, z₁, z₂, z₃, w₁, w₂, w₃ are pairwise disjoint, giving the lower bound, and {y₁, y₂, y₃, a, w₁, w₂, w₃} attains it.
* **min dist_even = 5**, attained only at v₀, whose even-distance set is {v₀, a, w₁, w₂, w₃}.
* **λ_Ḡ(v₀) = 7**, because K avoids N[v₀]. Every other vertex lies in or next to K, and every triangle of G lies inside K, so λ_Ḡ ≤ 6 elsewhere. Hence **freq(λ_max(Ḡ)) = 1**.

So γ_t = 7 > 5 + 1 = 6. The violation persists if dist_even excludes v itself.

An exhaustive check of all graphs with n ≤ 8 found no violation, so small counterexamples do not exist. This one was built by hand and then reduced from a 22-vertex family.

---

## Conjecture 108 is false

> **WOWII 108.** If G is connected, then α(G) ≤ max_v dist_even(v) + 2⌊α_core(G)/3⌋.

**Counterexample (n = 19, 46 edges, not bipartite).** In graph6 format:

```
R?A??ABAoW@_B?_Bn@ro[]B`o_B`??
```

It is an independent blow-up of the 11-vertex base graph `JCAHPa@WQG?`. Each base vertex is replaced by pairwise non-adjacent twins, with multiplicities 1, 3, 1, 1, 2, 1, 1, 3, 1, 3, 2.

* **α = 9.** V splits into 9 cliques, so α ≤ 9, and an explicit independent set of size 9 exists.
* **α_core = 2.** There are exactly two maximum independent sets, and they share 2 vertices.
* **max dist_even = 8.**

So the right-hand side is 8 + 2⌊2/3⌋ = 8 < 9 = α.

An exhaustive search of all connected graphs with n ≤ 10 found no counterexample, so a minimum counterexample has 11–19 vertices. The Lean proof turns a BFS distance table into exact distances, which also proves connectivity. It bounds α with the clique partition and α_core with two explicit maximum independent sets.

---

## Conjecture 137 holds for n ≥ 2

> **WOWII 137.** If G is connected, then path(G) ≥ 4 / p(Ḡ).

For G = K₁ the statement is literally false: path = p(Ḡ) = 1, and 1 < 4. We prove it for every connected G with n ≥ 2.

**Proof.** Let k = p(Ḡ) ≥ 1.

* **path(G) ≥ 4.** Then path(G) ≥ 4 ≥ 4/k.
* **path(G) ≤ 3.** Then G has no induced P₄, so we use Seinsche's lemma:

  > If G is P₄-free, then for every S ⊆ V with |S| ≥ 2, either G[S] or Ḡ[S] is disconnected.

  Apply it with S = V. Since G is connected, Ḡ is disconnected. A path cover cannot cross components, so k ≥ 2.

  Since G is connected with n ≥ 2, it has an edge, so path(G) ≥ 2. Hence path(G) · k ≥ 4.

The Lean proof establishes Seinsche's lemma in finset form, by induction on |S|, using the self-complementarity of P₄.

The bound is tight. A brute-force check over connected graphs shows that min path(G) · p(Ḡ) equals 4 for n = 2 and for n = 4, 5, 6, and equals 6 for n = 3. This conjecture turned out to be elementary. It is included because it was listed as open.

---

## Problem 3.12 (Strong Wormald colourings) is false for connected graphs

**Source.** M. Abreu, J. Goedgebeur, D. Labbate, G. Mazzuoccolo, *Colourings of cubic graphs inducing isomorphic monochromatic subgraphs*, J. Graph Theory; arXiv:1705.06928, Definition 3.8 and Problem 3.12.

**Definition.** Let G be a cubic graph of order 2 (mod 4). A *Strong Wormald colouring* consists of an edge xy, left uncoloured, and a colouring of every other edge white (W) or black (B), such that:

* each colour class is a linear forest, i.e. a disjoint union of paths;
* the two colour classes are isomorphic, i.e. they have the same multiset of path lengths;
* every monochromatic path has at least 2 edges;
* x is incident with two white edges and y with two black edges.

**Problem 3.12.** *Does every cubic graph of order 2 (mod 4) have a Strong Wormald colouring?*

The paper reports that the answer is yes for all cubic graphs with at most 26 vertices (Observation 4.7). Read literally, the problem fails for disconnected graphs. In K₃,₃, every split of the edges into two linear forests is P₆ against P₄ ∪ P₂, so one colour always contains a 1-edge path. Hence three disjoint copies of K₃,₃ have no Strong Wormald colouring. The question that matters is therefore the connected one.

**Theorem.** There is a connected cubic graph on 34 vertices with no Strong Wormald colouring.

**The graph.** Let Q be the following 11-vertex block. Its root 9 has degree 2 inside Q, and every other vertex has degree 3.

* K₃,₃ on {0,1,2} × {3,4,5} with the edge 0–3 removed;
* K₃,₃ minus a vertex on {6,7} × {8,9,10};
* the two connecting edges 0–8 and 3–10.

G₃₄ is a centre vertex c joined by three bridges to the roots of three copies of Q. It is connected and cubic, with 34 ≡ 2 (mod 4). The edge list is produced by `StrongWormald/scripts/check_graph.py`. The block Q appears in the unique connectivity-1 graph of order 16 that has no Strong Wormald colouring of the order-0 (mod 4) kind, which the paper also counts.

**Why there is no colouring (outline of the Lean proof).** Suppose (x, y, W, B) is a Strong Wormald colouring of G₃₄.

1. **Local consequences.** Every vertex other than x and y has colour degrees (2,1) or (1,2). With 50 coloured edges, each colour has 25 edges forming 8 paths.
2. **Counting invariants.** Isomorphic linear forests have the same number of paths of length 2 and of length 3. Both numbers can be computed locally, as the number of vertices that are the middle of a 2-edge path and the number of vertices that are inner vertices of a 3-edge path (two per such path). So W and B must agree on these two counts. The proof uses only these local facts, the colour-degree conditions, the condition that no monochromatic path has 1 edge, and the two count equalities. A computer search had shown that this weaker system already has no solution.
3. **Where xy sits.** The uncoloured edge lies inside one copy of Q or is that copy's bridge (34 possible placements). Every edge outside that copy has exactly one colour.
4. **The two other copies.** In a copy of Q without x and y whose bridge has colour X, the root has X-degree 1. The copy's contribution to the four counts (2-edge W paths, 2-edge B paths, 3-edge W paths, 3-edge B paths) is one of only 3 possible tuples.
5. **The copy containing xy.** Once the centre's colours are fixed, its contribution is one of 13 possible tuples.
6. **The centre.** The two plain bridges must share a colour X, and the third bridge cannot have colour X.
7. **Combining.** Each of the 3 × 3 × 13 combinations makes the W and B counts unequal, a contradiction.

In Lean, each local claim is a `decide +kernel` lemma over at most about 17 edges (88 lemmas in all), and the case analysis glues them together. `StrongWormald.not_conjecture` states ¬`Conjecture`, where `Conjecture` is the problem for all finite connected cubic graphs of order 2 (mod 4). It depends only on `[propext, Classical.choice, Quot.sound]`.

**Independent check.** Two exhaustive backtracking searches, `StrongWormald/scripts/search_a.c` and `StrongWormald/scripts/search_b.c`, written separately from each other and from the Lean proof, try every choice of the uncoloured edge xy and every colouring of the remaining edges, checking the full definition. Neither finds a Strong Wormald colouring of G₃₄; they visit about 1.5 × 10⁸ and 2.9 × 10⁸ search nodes, in a few seconds each. As controls, both find colourings for K₃,₃ and for random connected cubic graphs of orders 26 and 30, and none for 3K₃,₃.
