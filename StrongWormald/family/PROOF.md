# An infinite family of connected cubic graphs of order 2 (mod 4) with no Strong Wormald colouring

Status: hand proof. The theorem is also checked in Lean (`../StrongWormaldFamily.lean`), for trees with at least one node.
Lemmas 1 to 4 have formal versions in Lean (`../StrongWormaldFamily/BlockSpec.lean`), proved by following the arguments
of section 2 and not by trying all colourings of the block; section 4 says which Lean theorem is which lemma and where
the two arguments are arranged differently. For section 3 the Lean proof replaces the induction by a count.
Lean certifies its own statements. That they say the same as the text below was compared by AI tools, not by a person.
On 18 Dec 2026 six AI checkers went through the previous version of this text and found no error. The steps they found
missing are now written out, and a seventh checker re-read the revised text and found no error
(its four wording suggestions were applied afterwards).
No mathematician has read it yet.
Plain-language version: [EXPLAINED.md](EXPLAINED.md).

## Definitions

G is a cubic graph of order 2 (mod 4). A Strong Wormald colouring (SWC; Definition 3.8 of arXiv:1705.06928v2) leaves
one edge xy uncoloured and colours all others white or black, so that the two colour classes are isomorphic linear
forests, every path has at least 2 edges, the other two edges at x are white and the other two at y are black.

**The block Q** has vertices 0,...,10 and edges

- L: all edges between L1 = {0,1,2} and L2 = {3,4,5} except 03;
- M: all edges between {6,7} and {8,9,10};
- the two links 0-8 and 3-10.

All degrees are 3 except the root 9, which has degree 2. The map 0<->3, 1<->4, 2<->5, 8<->10 (fixing 6, 7, 9) is a symmetry
of Q; it exchanges L1 and L2 and the two links, and fixes the root. "By symmetry" below refers to it.

**The graph G_T.** T is a tree in which every vertex has degree 1 or 3, with t >= 1 vertices of degree 3 ("nodes").
Replace each of the t+2 leaves by a copy of Q, attached at its root. G_T is connected and cubic, of order
t + 11(t+2) = 12t + 22, which is 2 (mod 4). The edges of T are bridges of G_T, so every G_T has bridges.
For t = 1 the graph G_T is a centre joined by three bridges to three copies of Q; this is the 34-vertex graph G34 of
`../StrongWormald.lean` (that the two are isomorphic is COMPUTED, not proved in Lean; the theorem does not use it).
The nodes of T form a tree with t - 1 edges. Let w and b be the sizes of the two classes of its bipartition
(for t = 1 one class is empty).

> **Theorem.** If w != b, then G_T has no Strong Wormald colouring. In particular this holds whenever t is odd,
> which gives connected examples of every order 34 + 24k, k >= 0 (take the t = 2k+1 nodes along a path).

The condition w != b is needed: for t = 2 (two adjacent nodes, order 46) the graph G_T has an SWC (COMPUTED, by two
independently written programs).

## 1. From edges to vertices

Fix an SWC. Away from x and y every vertex sees one colour twice and the other once (max degree 2 in each colour).
Colour each vertex by the colour it sees twice; x is white and y is black. Write c' for the colour opposite to c.

- **(1)** If u, v are adjacent with the same colour c, the edge uv has colour c. Otherwise uv would be the only edge
  of its colour at both ends, a path with 1 edge. (x and y have no edge of the other colour at all, and xy joins
  different colours.)
- **(2)** Every vertex other than x, y has exactly one edge of the opposite colour; we say it *picks* that edge.
  By (1) a picked edge joins different colours. Conversely let uv != xy be an edge with different end colours. It has the
  colour of exactly one end, say of u. Then v is not x or y, because every coloured edge at x is white and every coloured
  edge at y is black. So v picks uv, and u does not: the edge is picked by exactly one end. The edge xy is picked by
  nobody, and x, y pick nothing.
- **(3)** A vertex has at most two neighbours of its own colour, and there is no cycle whose vertices all have the same
  colour: by (1) these would be three edges of one colour at a vertex, or a cycle in one colour class. So the
  components of each vertex colour class are paths.
  Call a path of the colour class c a *c-path*. Every vertex of colour c, x and y included, has exactly two edges of
  colour c, so it is an inner vertex of exactly one c-path; conversely every inner vertex of a c-path has colour c. An end of a c-path has only one edge of colour c, so it has
  colour c'. If an inner vertex u of a c-path has a neighbour v of colour c, then uv has colour c by (1), so v is an inner
  vertex of the same c-path. Hence the inner vertices of a c-path with m edges form exactly one component of the vertex colour c, with
  m - 1 >= 1 vertices, and every component of the vertex colour c arises from exactly one c-path in this way.
  So **colour paths of even length correspond one-to-one to components with an odd number of vertices** ("odd components").
- **(4)** There is no K_{2,3} in which one side is entirely white and the other entirely black: its 6 edges must each be picked by one of its 5
  vertices, and each vertex picks at most one. If xy is one of the six, the other 5 edges have only 3 pickers.

Since the colour classes are isomorphic, they have equally many paths of each length. So the numbers of white and of
black odd components are equal.

## 2. The two halves of the block

Throughout this section an SWC of G_T is fixed, the vertices are coloured as in section 1, and Q is any one of the
blocks. So every vertex of Q has degree 3 in G_T; the root 9 has one neighbour outside Q. Q may contain x or y.
"Components inside L" are the components of the vertex colour classes in the graph L, and likewise for M and Q.

**Lemma 1 (L).** One of the following cases holds. In each case the components inside L are exactly the ones listed.

- (a) 0 and 3 have the same colour c. Colour c has a single vertex, which is 0 or 3, and a pair, formed by the other one
  and a neighbour; colour c' has one 3-vertex path. Exactly 5 edges of L join different colours.
- (b) 0 and 3 have different colours; each colour has one 3-vertex path. Exactly 4 edges of L join different colours.
- (c) 0 and 3 have the same colour c, and colour c has one 4-vertex path with ends 0 and 3; colour c' has one pair.
  Exactly 4 edges of L join different colours.

*Proof.* Suppose L1 has only one colour d. If 4 or 5 has colour d, it has three neighbours of its own colour,
contradicting (3). So 4 and 5 have colour d', and {4,5}, L1 form a K_{2,3} that contradicts (4). So L1 has both colours,
and by symmetry so has L2. Let d be the colour with two vertices in L1. It has one or two vertices in L2.

Suppose d has two vertices in L2. The only missing edge between L1 and L2 is 03. So unless 0 and 3 are both among these
four vertices, they form a 4-cycle of colour d, contradicting (3). So the four vertices are 0, 3, one vertex g of {1,2}
and one vertex h of {4,5}. The edges among them are 0-h, h-g and g-3: the path 0-h-g-3 with ends 0 and 3. The two
remaining vertices, one in {1,2} and one in {4,5}, have colour d' and are adjacent, so they form a pair. This is case (c),
and the common colour of 0 and 3 is d.

Suppose d has one vertex in L2. Then d has two vertices in L1 and one in L2, and d' has one in L1 and two in L2.
If 0 and 3 differ, the missing edge 03 is not between two vertices of the same colour, so each colour has both of its
possible edges and forms a 3-vertex path. This is case (b). If 0 and 3 agree, with colour c, then one of the two possible
edges of colour c is the missing edge 03. So one of 0, 3 is alone, and the other forms a pair with the third vertex of
colour c. The colour c' has both of its edges and forms a 3-vertex path. This is case (a).

Edges: L has 8 edges. The number of them inside the colours is 1 + 2 = 3 in (a), 2 + 2 = 4 in (b) and 3 + 1 = 4 in (c).
So 5, 4, 4 of them join different colours. []

**Lemma 2 (M).** One of the following cases holds. In each case the components inside M are exactly the ones listed.

- (I) 6 and 7 differ; one of them, p, has two neighbours of its colour among 8,9,10 and the other has one. Components
  inside M: a 3-vertex path with middle p and a pair of the other colour. Exactly 3 edges of M join different colours.
- (II) 6 and 7 have the same colour z, exactly one vertex q in {8,9,10} has colour z, and the other two have colour z'.
  Components inside M: the path 6-q-7 and two single vertices. Exactly 4 edges of M join different colours.
  The third neighbour of q, the one outside M, has colour z'.

*Proof.* Suppose 6 and 7 differ. Each of 8,9,10 is adjacent to both, so it agrees with exactly one of them. By (3) neither
6 nor 7 has three neighbours of its own colour, so one of them, p, agrees with two of 8,9,10 and the other with one.
The components are the 3-vertex path with middle p, and the pair formed by the other one and its neighbour of the same
colour. There are 2 + 1 = 3 edges inside the colours, so 6 - 3 = 3 edges of M join different colours. This is (I).

Suppose 6 and 7 both have colour z. Two vertices of colour z among 8,9,10 would form a 4-cycle of colour z with 6 and 7,
contradicting (3). If there were none, {6,7} and {8,9,10} would contradict (4). So exactly one of them, q, has colour z.
The components are the path 6-q-7 and the other two vertices, which are not adjacent. There are 2 edges inside the
colours, so 4 edges of M join different colours. Finally q already has two neighbours of its own colour, so by (3) its
third neighbour has colour z'. This is (II). []

**Lemma 3 (the block is always off by one).** Suppose the edge from the root to the outside joins different colours.
Then every component that meets Q lies inside Q, and the numbers of white and black odd components inside Q differ by
exactly 1. More precisely, let A be the colour of p in case (I) and the colour z' of Lemma 2 in case (II), and let A' be the other
colour. If neither link joins two vertices of the same colour, then A has exactly one more odd component inside Q than A'.

*Proof.* The edge from the root to the outside is the only edge leaving Q, and it joins different colours. So every
component meeting Q lies in Q. Start with the components inside L and inside M, then add the two links.
In L both colours have equally many odd components, one each in (a), (b) and none in (c). In M the colour A is
ahead by 1: in (I) A has one odd component and A' none, and in (II) A has two and A' one.
So before adding links A is ahead by exactly 1, and if neither link joins two vertices of the same colour, this is the
final count. A link between different colours changes nothing. A link inside one colour merges
two components of that colour, and they are distinct, as otherwise the link would close a monochromatic cycle; this changes the number of odd ones only if both are odd, and then lowers it by 2.

- Colour A' loses nothing. Each link has exactly one end in M, so a link inside colour A' attaches to the only component of
  colour A' in M. In (I) this is a pair; it contains only one of 8, 9, 10, so it meets at most
  one link, and merging with an even component changes no parity. In (II) it is 6-q-7, and the third neighbour
  of q has the other colour, so no link attaches to it inside colour A'.
- Colour A loses at most 2, because it starts with at most 2 + 1 = 3 odd components and each loss uses up two of them.

So at the end A is ahead by 1 or by -1. []

**Lemma 4 (plain blocks).** Call Q *plain* if xy is neither an edge of Q nor the edge from its root 9 to
the outside; then x and y are not in Q. In a plain block 9 picks the edge to the outside, so that edge joins different
colours, and the colour opposite to the colour of 9 has exactly one more odd component in Q than the colour of 9.

*Proof.* All 11 vertices of Q pick an edge, and no edge of Q is xy, so by (2) every edge of Q that joins different colours
is picked by exactly one of its ends. Let s be the number of vertices of L that pick a link; only 0 and 3 can.
The other 6-s vertices of L pick the edges of L that join different colours, one each, so by Lemma 1
s = 1 in case (a) and s = 2 in cases (b), (c).

Case (II). Four of the five vertices of M pick the four edges of M between different colours. The fifth is q, as both
its edges in M are inside colour z; it picks its third edge.
If q = 8, it picks the link 0-8, so 0 does not, so s = 1 and we are in case (a), and 3 picks 3-10. Then 0 has colour z' (it
differs from 8) and 3 has colour z (it differs from 10, which has colour z'). But in case (a) they agree, a contradiction.
q = 10 is excluded by symmetry. So q = 9 picks the edge to the outside. Then 8 and 10 pick edges of M, so they pick no link.
If s = 1, only one link is picked; the other link is not xy and is picked by nobody, so by (2) it joins two vertices of
the same colour, and the picked link joins different colours. As 8 and 10 have the same colour z', the vertices 0 and 3
differ. But s = 1 means case (a), where they agree, a contradiction. So s = 2,
both links are picked and so join different colours. The edge from 9 to the outside is picked too, so Lemma 3 applies,
and by its last sentence A = z' is ahead by exactly 1. This is the colour opposite to 9, since q = 9 has colour z.

Case (I). Three vertices of M pick the three edges of M between different colours, and two vertices of M pick an edge
leaving M; these two are among 8, 9, 10.
If 9 is not one of these two, then 8 and 10 pick both links and s = 0, a contradiction. So 9 picks the edge to the outside,
and one of 8, 10 picks a link. That link is not picked by its end in L, so s <= 1, and s >= 1 by the first paragraph. So s = 1, case (a) holds, both links are picked and
so join different colours. Since 0 and 3 agree, 8 and 10 agree, with colour e say. Then 9 has colour e'
(otherwise all of 8, 9, 10 would have the colour of 6 or 7, which would then have three neighbours of its own colour).
So p has colour e, the 3-vertex path is 8-p-10, and A = e is opposite to the colour of 9. The edge from 9 to the outside
is picked, so Lemma 3 applies, and by its last sentence A is ahead by exactly 1. []

## 3. Proof of the theorem

Suppose G_T has an SWC. The edge xy is either an edge f of T, or an edge inside one block Q*. Direct all other edges
of T towards f, or towards Q*. The leaves of T are the roots of the blocks. A block is plain unless it is Q*, or f is
the edge at its root.

**Claim.** Every edge of T other than f is picked by its tail, the end further from f or Q*. So all edges of T join
different colours.

*Proof.* Induct from the leaves. For a plain block this is Lemma 4. Let v be a node whose two incoming edges are picked by
their tails. If the third edge of v is f = xy there is nothing to show. Otherwise v is not x or y, and v picks an edge, which
can only be its third edge, since an edge has at most one picker. Finally f = xy joins different colours by definition. []

Since every edge of T joins different colours, every component of a vertex colour class is either a single node or lies
inside one block. So the numbers of odd components can be added up over the nodes and the blocks.

The nodes of T in one class of the bipartition are all white and those in the other are all black. Exchanging the colours (and x with y) if necessary, w of them are white and b black. Each node is a component on its own, hence odd. A block attached to a white node has a black root.
If it is plain, white is ahead by 1 in it (Lemma 4); a plain block attached to a black node has black ahead by 1.
The t - 1 edges between nodes each join a white node and a black one, so
there are 3w - (t-1) blocks at white nodes and 3b - (t-1) at black ones.
If all blocks were plain, the white odd components would exceed the black ones by

  (w - b) + (3w - (t-1)) - (3b - (t-1)) = 4(w - b).

At most one block is not plain: Q*, or the block next to f if f joins a node to a block. Its root edge joins different
colours, by the Claim or because it is xy. So Lemma 3 applies, and its
contribution is still +1 or -1. Hence the total is 4(w - b), or differs from it by exactly 2. If w != b the total is at least 4 - 2 = 2 in absolute
value. But it must be 0. Contradiction. []

For t = 1 this is a proof for G34 without computer enumeration: the colour of the centre is ahead by 4 or by 2.

## 4. The Lean version of section 2

Files: `../StrongWormaldFamily/Components.lean` (general lemmas about components of a coloured graph) and
`../StrongWormaldFamily/BlockSpec.lean` (the block). No colouring is enumerated. An earlier version checked the two
facts used in section 3 over all 2048 colourings of the block; that check is no longer part of the proof.

| Here | Lean |
|---|---|
| "S is a component with n vertices" | `Comp K S n`; obtained from `comp_single`, `comp_star` or `comp_class` |
| number of odd components of a colour | `oddOn` |
| a link inside one colour merges two components, or changes nothing | `odd_mono_add` |
| Lemma 1, cases (a), (b), (c) | `lemma1`, with `CaseA`, `CaseB`, `CaseC` |
| Lemma 1, the numbers 5, 4, 4 of edges | `lemma1_edges` |
| Lemma 2, cases (I), (II) | `lemma2`, with `CaseI`, `CaseII` |
| Lemma 2, the numbers 3, 4 of edges | `lemma2_edges` |
| Lemma 3, including its last sentence | `lemma3`; the form used in section 3 is `block_surplus` |
| Lemma 4 | `block_plain`; the count of s is `picks_L` and `s_eq` |

Where the Lean argument differs from the text:

1. The Lean hypotheses on the colouring of a block (`BlockOK`) are: every vertex other than the root has a neighbour of
   the other colour; no 4-cycle in one colour; no K_{2,3} as in (4). The first replaces "at most two neighbours of its
   own colour" from (3); for a vertex of degree 3 in the block the two say the same.
2. `BlockOK` does not say that there is no longer cycle in one colour. So in Lemma 3 the sentence "they are distinct, as
   otherwise the link would close a monochromatic cycle" is not used. The Lean merge lemma covers both possibilities:
   if the two ends of a link are already in one component, nothing changes.
3. The Lean statements are about the block alone. The first sentence of Lemma 3 (the edge from the root to the outside
   joins different colours, so components stay inside Q) is not needed there; section 3 of the Lean proof
   (`Tree.lean`) takes care of it. For the same reason the last sentence of Lemma 2 (II) is stated only for q = 8
   and q = 10.
4. In Lemma 2 the Lean proof first shows that 8, 9, 10 do not all have one colour, and then splits into (I) and (II).
5. In Lemma 1 the Lean proof counts the 9 pairs between L1 and L2 that have different colours and then removes the
   pair 03. `lemma1_edges` records only what Lemma 4 uses: either there are 5 such edges and 0, 3 agree, or there are 4.
6. In Lemma 3, "colour A loses at most 2" is proved from "A starts with at most 3 odd components" and "a count is
   never negative".
7. A few small case splits are explicit in Lean and implicit here, for example which of 0, 3 is the single vertex in
   case (a).
