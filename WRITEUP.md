# Four Graffiti.pc conjectures: counterexamples and a proof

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
