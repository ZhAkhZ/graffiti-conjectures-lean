# Audit of the Hamilton-cycle certificate for B(15015; 2310, {0,455,3575,1001}, 1155)

Audit date: 2026-12-08. Certificate audited: `input/bicirculant_15015_certificate.py`
(SHA-256 `89f49717216b28b3e892c08adc8e99935b73bcb1d58a33fcda035351011eeaa0`).

## Verdicts

| Question | Verdict |
|---|---|
| Correctness | **Correct.** The 30030 listed vertices form a Hamilton cycle of the graph. Confirmed by an independent checker and by a Lean proof. |
| Correspondence to the paper | **Matches.** The certificate's graph is the graph printed in Section 5 of arXiv:2611.05531v1, with the paper's conventions. |
| Novelty | **The existence statement appears to be already implied by earlier work**, in two separate ways (below). No explicit Hamilton cycle, certificate or formal proof for this graph was located. This is a search result, not a priority claim. |

## 1. The graph, recovered from the paper

Source: S. Bonvicini, T. Pisanski, A. Žitnik, *Hamilton cycles in bicirculants with
non-coprime connection sets*, arXiv:2611.05531v1, submitted 3 November 2026.

- Definition (Section 1). For m ≥ 1 and R, S, T ⊆ Z_m with R = −R, T = −T, 0 ∉ R ∪ T and
  0 ∈ S, the graph B(m; R, S, T) has vertices u_0, …, u_{m−1} (outer) and v_0, …, v_{m−1}
  (inner) and edges
  - u_i u_{i+j} for j ∈ R (outer edges),
  - v_i v_{i+j} for j ∈ T (inner edges),
  - u_i v_{i+j} for j ∈ S (spokes).
- Notation (end of Section 2). B(m; a, S, b) means B(m; {a, −a}, S, {b, −b}).
- Target: m = 15015 = 3·5·7·11·13, R = {±2310} on the outer layer, T = {±1155} on the
  inner layer, S = {0, 455, 3575, 1001}, spoke of type c joining u_i to v_{i+c}.
- gcd(m, S) = 13, so the spokes alone form 13 components, each a copy of the cyclic Haar
  graph H(1155; {0, 35, 275, 77}). 2310 ≡ 9 and 1155 ≡ 11 (mod 13), both coprime to 13.
  R ∩ T = ∅. gcd(m, R, S, T) = 1, so the graph is connected (Proposition 2.9 of the paper).
- 30030 vertices, 90090 edges, 6-regular.

What the authors say about it. Section 5 of 2611.05531 lists three graphs, this one among
them, as examples of the first bicirculants whose Hamiltonicity is not known, attributes
the examples to the earlier paper arXiv:2604.21607 (Section 7 there), and says the
results of the new paper do not settle them because every element of R ∪ T is coprime to
gcd(m, S). The authors' Conjecture 1 predicts that the graph is Hamiltonian. They do not
claim it is a counterexample.

Conventions do not matter for the conclusion: B(m; R, S, T) ≅ B(m; R, −S, T) by i ↦ −i,
and ≅ B(m; T, −S, R) by exchanging the layers. The certificate uses the paper's own
orientation anyway (layer 0 = u with rim step 2310, layer 1 = v with rim step 1155,
`offset = y − x` from u to v).

## 2. Correctness: independent check

`checker/check_bicirculant.py` (pure standard library, no code shared with the
certificate):

1. builds the vertex set and the edge set from the three formulas above;
2. checks R = −R, T = −T, 0 ∉ R ∪ T, 0 ∈ S, R ∩ T = ∅, 30030 vertices, 90090 distinct
   edges, 6-regular, connected (BFS);
3. checks a vertex list for length 30030, no repeated vertex, all vertices present, and
   every one of the 30030 consecutive pairs (including last → first) in the edge set.

It was run on two lists: the list exported from the certificate's own generator
(`checker/export_cycle.py` calls only `cycle()`, never the certificate's `adjacent`), and
a list regenerated from the 26 layer/step values. Both pass. Output:
`checker/check_output.txt`.

Numbers confirmed:

- 26 steps, total displacement D = 6604 = 13 · 508, gcd(15015, 6604) = 13,
  gcd(508, 1155) = 1, 1155 copies, 26 · 1155 = 30030.
- The 26 pattern vertices occupy each class (layer, index mod 13) exactly once.
- Edges used: 9240 outer, 9240 inner, and 2310 / 3465 / 1155 / 4620 spokes of types
  0 / 455 / 1001 / 3575. All four spoke types and both rims are needed in some form: each
  of the four sub-bicirculants with three spoke types is disconnected (gcd 3, 11, 7, 5).

A second, independent confirmation is the Lean proof (`lean/`, see `lean/BUILD_LOG.md`).

## 3. Novelty: was the case already resolved?

### 3.1 It appears to follow from the authors' own April 2026 paper

Source: S. Bonvicini, T. Pisanski, A. Žitnik, *On the hamiltonicity problem of
bicirculants: a reduction to cyclic Haar graphs*, arXiv:2604.21607v1, 23 April 2026.

- Definition 6.1 there splits the graphs B(m; R, S, T) with |S| ≥ 4, gcd(m, S) > 1,
  m/2 ∉ R ∪ T, R ∪ T ≠ ∅ and all of R ∪ T coprime to gcd(m, S) into type I and type II.
  Type II means: for every a ∈ R, b ∈ T, b ≢ ±a (mod gcd(m, S)) and B(m; a, S, b) has no
  (λ, μ, ρ)-non-uniform representation with ρ > 0 and μ > 1.
- Proposition 6.2(ii) there: a type II graph with |S| = 4 is Hamiltonian.
- Lemma 3.1 there gives the parameters: solve b ≡ h·a (mod gcd(m, S)), put
  h* = min(h, gcd − h), λ = h* − 1, and gcd(m, S) = μ·h* + ρ + 1.

For the target: gcd = 13, a ≡ 9, b ≡ 11, so h = 7, h* = 6, 13 = 2·6 + 1 and
(λ, μ, ρ) = (5, 2, 0). Exchanging the roles of a and b gives h* = 2, 13 = 6·2 + 1,
(λ, μ, ρ) = (1, 6, 0). The two remaining arrangements have μ = 1. So ρ = 0 whenever μ > 1,
and b ≢ ±a (mod 13): the target is of type II with |S| = 4, and Proposition 6.2(ii)
states that it is Hamiltonian. The hypotheses of the lemmas its proof uses also hold
(Lemma 5.3 with c = 1001: S′ = {0, 455, 3575}, δ = gcd(m, a, S′, b) = 5,
gcd(m, S′) = 65 = 13 · 5; the pieces are cubic cyclic Haar graphs and three-spoke
bicirculants, covered by Alspach–Zhang and by Theorem 1.1 of that paper).

This conflicts with the remark in both papers that the example is not covered. The likely
reason is that the examples were chosen as the smallest m beyond the bounds of Theorem 1.5,
without testing them against Proposition 6.2. I checked hypotheses only; I did not
re-derive the authors' proofs. This should be confirmed with the authors before it is
stated as fact.

For comparison, among the rim pairs a = 1155·i, b = 1155·j with this S, the type I ones are
exactly those with j ≡ ±5·i (mod 13), for example (a, b) = (2310, 3465) or (1155, 5775).
Those are not reached by Proposition 6.2(ii).

### 3.2 It also follows if a preprint of October 2026 is correct

Source: J. Chen, J. Ou, Y.-L. Qin, B. Xia, K. Yuan, *Hamilton cycles in generalized
dihedral Cayley graphs and digraphs*, arXiv:1810.13311v3, 5 October 2026.

- Theorem 1.3 there: every connected Cayley digraph on a generalized dihedral group of
  order at least 4 has a directed Hamilton cycle. Cyclic Haar graphs H(m; S) are Cayley
  graphs of dihedral groups, so this gives a Hamilton cycle in every connected cyclic Haar
  graph with m ≥ 2.
- Theorem 1.3 of arXiv:2604.21607: if every connected cyclic Haar graph of valence ≥ 4 is
  Hamiltonian, then so is every connected bicirculant with |S| ≥ 4. Theorem 1.1 there
  handles |S| ≤ 3.
- Together these would give the whole bicirculant conjecture, the target included.

Cautions. Version history of 1810.13311: v1 (31 Oct 2018, by H. Zhou and B. Xia) claimed
the undirected result; v2 (4 Nov 2018) withdrew it, stating an error in the proof of the
main theorem; v3 is a new paper with new authors and a new method. It is not peer-reviewed as far
as I could see (no journal reference on the abstract page). arXiv:2611.05531, posted four
weeks later, does not cite it and describes the odd cyclic Haar case as open.

### 3.3 Things that do not resolve it

- Theorems 1.1 and 1.2 of arXiv:2611.05531 need an element of R ∪ T not coprime to
  gcd(m, S), or R ∩ T ≠ ∅. Neither holds.
- Theorem 1.5 of arXiv:2604.21607 covers odd m < 15015 when the spokes are disconnected.
- The |S| ≤ 3 theorem does not apply to a spanning subgraph: all four three-spoke
  sub-bicirculants are disconnected.
- Pastine–Jaume (Rev. Un. Mat. Argentina 53 (2012) 79–87) needs R = T. Here R ≠ T.
- Alspach–Chen–Dean (Ars Math. Contemp. 3 (2010) 29–47) is about dihedral Cayley graphs
  (R = T); it gives Hamilton cycles for m even and, for cyclic Haar graphs with m odd,
  Hamilton paths only.
- Order-based results on Cayley graphs (orders kp, kpq, pqr, pqrs and similar) do not
  apply: the graph is not presented as a Cayley graph and 30030 has six prime factors.

### 3.4 Side observations on the other printed examples

These came out of the audit. They are observations to check with the authors.

1. B(9240; 2310, {0, 70, 220, 154}, 1155): gcd(m, S) = 2 and m/gcd(m, S) = 4620 is even,
   so Theorem 1.2 of arXiv:2604.21607 applies. Also 2310 is even, so it is not coprime to
   gcd(m, S), and Theorem 1.1 of arXiv:2611.05531 applies.
2. B(3465; 2310, {0, 35, 77, 275}, 1155): 2310 ≡ −1155 (mod 3465), so R = T = {1155, 2310}
   and the graph is a dihedral Cayley graph with R ≠ ∅, Hamiltonian by the Pastine–Jaume
   result as quoted in Section 2 of arXiv:2611.05531.
3. Theorem 1.5(v) of arXiv:2604.21607 (m a product of four distinct odd primes) is proved
   from Lemma 6.3 by saying that gcd(m, R, T) has at most three prime factors. For a
   cyclic Haar graph (R = T = ∅) that gcd is m itself. So the proof does not cover, for
   example, H(1155; {0, 35, 77, 275}), in which no three spoke types are connected.

### 3.5 Search record

All searches on 2026-12-08.

| Where | Query | Result |
|---|---|---|
| arXiv full text (HTML) | 2611.05531v1, 2604.21607v1 read in full; 1810.13311v3 statements | see above |
| arXiv API | `all:bicirculant`; `all:"cyclic Haar"`; `ti:Hamilton AND all:dihedral`, newest first | nothing on bicirculants after 2611.05531; 1810.13311v3 found |
| zbMATH Open API | "bicirculant hamiltonian"; "Haar graph" hamilton | 4 and 2 records, all by Bonvicini–Pisanski–Žitnik |
| Semantic Scholar API | papers citing 2611.05531, 2604.21607, 2510.23420 | 0; 1 (2611.05531); 2 (the authors' own). Requests for 2504.16205 and 1810.13311 were rate-limited |
| Web search | printed parameters "15015" "2310" "1155"; bicirculant + Hamilton; MathOverflow; GitHub code | no page mentioning this graph's parameters outside the two papers; no code |
| Not accessible | MathSciNet (subscription); Google Scholar citation lists; paywalled journal versions | not searched |

Equivalent descriptions considered: shifts S − c, multiplication by units of Z_15015,
reversal S ↦ −S, exchange of layers; the cyclic-cover (voltage graph) description; the
quotient by translation by 13, which is GP(13, 2) with quadrupled spokes. None of these
leads to a different known theorem that I could find.

## 4. Reference list

1. S. Bonvicini, T. Pisanski, A. Žitnik, Hamilton cycles in bicirculants with non-coprime
   connection sets, arXiv:2611.05531v1 (3 Nov 2026). https://arxiv.org/abs/2611.05531
2. S. Bonvicini, T. Pisanski, A. Žitnik, On the hamiltonicity problem of bicirculants: a
   reduction to cyclic Haar graphs, arXiv:2604.21607v1 (23 Apr 2026).
   https://arxiv.org/abs/2604.21607
3. S. Bonvicini, T. Pisanski, A. Žitnik, On the Hamiltonian Bicirculants, Mediterr. J.
   Math. 23 (2026), Article 158; arXiv:2510.23420 (27 Oct 2025).
4. S. Bonvicini, T. Pisanski, A. Žitnik, All generalized rose window graphs are
   hamiltonian, Graphs Combin. 42 (2026), Article 27; arXiv:2504.16205.
5. J. Chen, J. Ou, Y.-L. Qin, B. Xia, K. Yuan, Hamilton cycles in generalized dihedral
   Cayley graphs and digraphs, arXiv:1810.13311v3 (5 Oct 2026).
   https://arxiv.org/abs/1810.13311
6. A. Pastine, D. Jaume, On Hamilton circuits in Cayley digraphs over generalized dihedral
   groups, Rev. Un. Mat. Argentina 53 (2012) 79–87.
7. B. Alspach, C. C. Chen, M. Dean, Hamilton paths in Cayley graphs on generalized
   dihedral groups, Ars Math. Contemp. 3 (2010) 29–47.
8. B. Alspach, C.-Q. Zhang, Hamilton cycles in cubic Cayley graphs on dihedral groups, Ars
   Combin. 28 (1989) 101–108.
9. B. Alspach, The classification of Hamiltonian generalized Petersen graphs, J. Combin.
   Theory Ser. B 34 (1983) 293–312.
10. K. Kutnar, D. Marušič, D. W. Morris, J. Morris, P. Šparl, Hamiltonian cycles in Cayley
    graphs whose order has few prime factors, arXiv:1009.5795v3 (Factor Group Lemma:
    Corollary 2.8 in that version).
11. D. Witte, J. A. Gallian, A survey: Hamiltonian cycles in Cayley graphs, Discrete Math.
    51 (1984) 293–304 (Section 2.2 is the usual citation for the Factor Group Lemma).
12. J. L. Gross, T. W. Tucker, Topological Graph Theory, Wiley 1987 / Dover 2001
    (lifting of cycles in voltage graphs; I recall this as Theorem 2.1.3 but could not
    check the numbering).
