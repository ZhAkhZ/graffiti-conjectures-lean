# An explicit, formally verified Hamilton cycle in B(15015; 2310, {0, 455, 3575, 1001}, 1155)

Draft of 2026-12-08.

## 1. Result

For m ≥ 1 and R, S, T ⊆ Z_m with R = −R, T = −T, 0 ∉ R ∪ T, 0 ∈ S, the bicirculant
B(m; R, S, T) has vertices u_i, v_i (i ∈ Z_m) and edges u_i u_{i+j} (j ∈ R),
v_i v_{i+j} (j ∈ T), u_i v_{i+j} (j ∈ S); B(m; a, S, b) abbreviates
B(m; {±a}, S, {±b}) [1].

**Theorem.** G = B(15015; 2310, {0, 455, 3575, 1001}, 1155) has a Hamilton cycle that is
invariant under the translation i ↦ i + 13. It consists of 1155 translates of the 26-step
path given in Section 3.

G is named in [1, Section 5] and [2, Section 7] as an example of a first case not covered
by the theorems listed there. Section 5 below records how the existence statement relates
to [2] and [5]. The contribution of this note is the explicit cycle and its formal
verification.

## 2. Lifting criterion

A *pattern* of length k consists of layers l_0, …, l_{k−1} ∈ {u, v} and integers
δ_0, …, δ_{k−1}. Put p_i = δ_0 + … + δ_{i−1} and D = δ_0 + … + δ_{k−1}. Call the step i
*admissible* if moving from (l_i, x) to (l_{i+1}, x + δ_i) is along an edge (indices of l
modulo k): δ_i ∈ R for two outer vertices, δ_i ∈ T for two inner vertices, δ_i ∈ S from
u to v, −δ_i ∈ S from v to u.

**Lemma.** Let g = gcd(m, D). Suppose every step is admissible, the pairs
(l_i, p_i mod g), 0 ≤ i < k, are pairwise distinct, and k = 2g. Then the sequence

  (l_i, p_i + qD mod m),  0 ≤ q < m/g, 0 ≤ i < k,

ordered by (q, i), is a Hamilton cycle of B(m; R, S, T).

*Proof.* Consecutive terms are adjacent because steps are admissible and translation is
an automorphism. If two terms coincide, reducing modulo g (which divides D) gives equal
layers and p_i ≡ p_{i′} (mod g), so i = i′; then qD ≡ q′D (mod m) gives
q ≡ q′ (mod m/g), so q = q′. Hence the k·m/g = 2m terms are distinct, so they are all the
vertices. The term after the last is (l_0, (m/g)·D) = (l_0, 0). ∎

This is the standard lifting of a Hamilton cycle from the quotient by a semiregular
automorphism: the voltage-graph statement is in [8, Section 2.1], and for Cayley graphs it
is the Factor Group Lemma [6, Section 2.2], [7, Corollary 2.8].

## 3. The pattern

m = 15015, k = 26. Layers (u = outer, v = inner) and steps:

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| l_i | u | u | v | v | u | u | u | v | v | v | u | u | u |
| δ_i | −2310 | 455 | 1155 | −3575 | 2310 | 2310 | 3575 | 1155 | 1155 | 0 | 2310 | 2310 | 455 |

| i | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| l_i | v | v | u | u | v | v | v | u | u | u | v | v | v |
| δ_i | 1155 | 0 | −2310 | 3575 | −1155 | −1155 | −1001 | −2310 | −2310 | 3575 | −1155 | −1155 | −455 |

- Every step is admissible (16 rim steps, 10 spokes).
- D = 6604 = 13 · 508 and gcd(508, 1155) = 1, so g = gcd(15015, 6604) = 13 and k = 2g.
- The pairs (l_i, p_i mod 13) are, in order,
  (u,0) (u,4) (v,4) (v,2) (u,2) (u,11) (u,7) (v,7) (v,5) (v,3) (u,3) (u,12) (u,8) (v,8)
  (v,6) (u,6) (u,10) (v,10) (v,12) (v,1) (u,1) (u,5) (u,9) (v,9) (v,11) (v,0):
  all 26 classes, each once.

The Lemma gives the Theorem. The cycle uses 9240 outer edges, 9240 inner edges, and
2310, 3465, 1155, 4620 spokes of types 0, 455, 1001, 3575.

## 4. Remarks

**Quotient.** Modulo 13 the spokes become parallel and the rim steps become 9 and 11.
Since 2310 = 2 · 1155, the quotient of G by the translation by 13 is the generalized
Petersen graph GP(13, 2) with every spoke of multiplicity 4. The pattern is a Hamilton
cycle of GP(13, 2); the choice of spoke types at its 10 spokes makes D/13 a unit modulo
1155.

**The period 26 is smallest possible.** Suppose a pattern satisfies the hypotheses of the
Lemma for G with 13 ∤ g. Then g | 1155, both rim steps vanish modulo g, so no rim step can
occur, every step is a multiple of 13, and 13 | gcd(m, D) = g, a contradiction. Since any
Hamilton cycle invariant under a nontrivial translation arises from such a pattern (the
translation acts on the cycle as a rotation), no Hamilton cycle of G is invariant under a
translation group of order greater than 1155.

**Spanning subgraphs.** Each sub-bicirculant of G with three of the four spoke types is
disconnected (gcd(m, a, b, S′ − c) = 3, 11, 7, 5), so the theorem on bicirculants with at
most three spokes [2, Theorem 1.1] cannot be applied to a spanning subgraph.

## 5. Relation to the literature

- G satisfies the hypotheses of [2, Proposition 6.2(ii)]: gcd(m, S) = 13, the rim steps
  are 9 and 11 modulo 13, 11 ≡ 7 · 9, and by [2, Lemma 3.1] every non-uniform
  representation with μ > 1 has ρ = 0 ((λ, μ, ρ) = (5, 2, 0) or (1, 6, 0)); so G is of
  type II with |S| = 4. That proposition asserts Hamiltonicity of such graphs through a
  multi-step construction from Hamilton cycles in cubic cyclic Haar graphs [3] and
  three-spoke bicirculants. This reading is in tension with the remark in [1], [2] that G
  is not covered.
- The preprint [5] asserts that every connected Cayley digraph on a generalized dihedral
  group of order at least 4 has a directed Hamilton cycle. With the reduction
  [2, Theorem 1.3] this would give Hamiltonicity of every connected bicirculant with
  |S| ≥ 4, in particular of G.
- Neither route produces an explicit cycle for G. The cycle above is independent of both
  and is checked by machine.
- The other two graphs listed with G in [1, Section 5] satisfy hypotheses of results
  quoted in [1]: for B(9240; 2310, {0, 70, 220, 154}, 1155), m/gcd(m, S) = 4620 is even
  [1, Theorem 2.7]; for B(3465; 2310, {0, 35, 77, 275}, 1155), 2310 ≡ −1155 (mod 3465),
  so R = T [4].

## 6. Verification

- `checker/check_bicirculant.py` builds G from the definition and checks the 30030-term
  vertex list (length, distinctness, coverage, all 30030 adjacencies).
- Lean 4.36.0 with Mathlib v4.36.0: `Bicirculant.B15015_isHamiltonian : B15015.IsHamiltonian`,
  where `IsHamiltonian` is Mathlib's `SimpleGraph.IsHamiltonian` and `B15015` is defined
  from the edge set above. The Lemma is `Bicirculant.isHamiltonian_of_pattern`. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`. The minimal-period remark and Section 5 are
  not formalized.

Provenance of the pattern and division of work: `CONTRIBUTION_LOG.md`.

## References

[1] S. Bonvicini, T. Pisanski, A. Žitnik, Hamilton cycles in bicirculants with non-coprime
connection sets, arXiv:2611.05531v1, 2026.
[2] S. Bonvicini, T. Pisanski, A. Žitnik, On the hamiltonicity problem of bicirculants: a
reduction to cyclic Haar graphs, arXiv:2604.21607v1, 2026.
[3] B. Alspach, C.-Q. Zhang, Hamilton cycles in cubic Cayley graphs on dihedral groups,
Ars Combin. 28 (1989) 101–108.
[4] A. Pastine, D. Jaume, On Hamilton circuits in Cayley digraphs over generalized dihedral
groups, Rev. Un. Mat. Argentina 53 (2012) 79–87.
[5] J. Chen, J. Ou, Y.-L. Qin, B. Xia, K. Yuan, Hamilton cycles in generalized dihedral
Cayley graphs and digraphs, arXiv:1810.13311v3, 2026.
[6] D. Witte, J. A. Gallian, A survey: Hamiltonian cycles in Cayley graphs, Discrete Math.
51 (1984) 293–304.
[7] K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, Hamiltonian cycles in Cayley
graphs whose order has few prime factors, arXiv:1009.5795v3.
[8] J. L. Gross, T. W. Tucker, Topological Graph Theory, Wiley, 1987.
