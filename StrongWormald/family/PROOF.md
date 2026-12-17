# An infinite family of connected cubic graphs of order 2 (mod 4) with no Strong Wormald colouring

Status: hand proof. The theorem is also checked in Lean (`../StrongWormaldFamily.lean`), for trees with at least one node;
the Lean proof replaces the induction by a count and checks Lemmas 3 and 4 over all 2048 colourings of the block.
Plain-language version: [EXPLAINED.md](EXPLAINED.md).

## Definitions

G is a cubic graph of order 2 (mod 4). A Strong Wormald colouring (SWC; Definition 3.8 of arXiv:1705.06928) leaves
one edge xy uncoloured and colours all others white or black, so that the two colour classes are isomorphic linear
forests, every path has at least 2 edges, the other two edges at x are white and the other two at y are black.

**The block Q** has vertices 0,...,10 and edges

- L: all edges between T = {0,1,2} and U = {3,4,5} except 03;
- M: all edges between {6,7} and {8,9,10};
- the two links 0-8 and 3-10.

All degrees are 3 except the root 9, which has degree 2. The map 0<->3, 1<->4, 2<->5, 8<->10 (fixing 6, 7, 9) is a symmetry
of Q; it exchanges T and U and the two links, and fixes the root. "By symmetry" below refers to it.

**The graph G_T.** T is a tree in which every vertex has degree 1 or 3, with t >= 1 vertices of degree 3 ("nodes").
Replace each of the t+2 leaves by a copy of Q, attached at its root. G_T is connected and cubic, of order
t + 11(t+2) = 12t + 22, which is 2 (mod 4). The edges of T are bridges of G_T. For t = 1 this is G34.
Let w and b be the sizes of the two classes of the bipartition of the nodes of T.

> **Theorem.** If w != b, then G_T has no Strong Wormald colouring. In particular this holds whenever t is odd,
> which gives connected examples of every order 34 + 24k, k >= 0 (take the t = 2k+1 nodes along a path).

## 1. From edges to vertices

Fix an SWC. Away from x and y every vertex sees one colour twice and the other once (max degree 2 in each colour).
Colour each vertex by the colour it sees twice; x is white and y is black.

- **(1)** If u, v are adjacent with the same colour c, the edge uv has colour c. Otherwise uv would be the only edge
  of its colour at both ends, a path with 1 edge. (x and y have no edge of the other colour at all, and xy joins
  different colours.)
- **(2)** Every vertex other than x, y has exactly one edge of the opposite colour; we say it *picks* that edge.
  By (1) a picked edge joins different colours. Conversely an edge uv != xy with different end colours has the colour
  of exactly one end, so it is picked by exactly one end, the other one. The edge xy is picked by nobody, and x, y
  pick nothing.
- **(3)** A vertex has at most two neighbours of its own colour, and there is no monochromatic cycle. So the
  components of each vertex colour class are paths. A colour path with L edges has L-1 inner vertices, and these
  form exactly one such component. So **colour paths of even length correspond to components with an odd number of
  vertices** ("odd components").
- **(4)** There is no K_{2,3} in which one side is entirely white and the other entirely black: its 6 edges must each be picked by one of its 5
  vertices, and each vertex picks at most one. If xy is one of the six, the other 5 edges have only 3 pickers.

Since the colour classes are isomorphic, the numbers of white and of black odd components are equal.

## 2. The two halves of the block

Write c' for the colour opposite to c. Q may contain x or y here.

**Lemma 1 (L).** One of these holds, where components are taken inside L:

- (a) 0 and 3 have the same colour c. One of them is alone, the other forms a pair with a neighbour; the colour c'
  has one 3-vertex path. Exactly 5 edges of L join different colours.
- (b) 0 and 3 have different colours; each colour has one 3-vertex path. Exactly 4 edges join different colours.
- (c) 0 and 3 have the same colour c and are the ends of a 4-vertex path; c' has one pair. Exactly 4 such edges.

*Proof.* Suppose T has only one colour d. If 4 or 5 has colour d, it has three neighbours of its own colour. So 4 and 5
have colour d' and {4,5}, T contradicts (4). By symmetry U has both colours too. Let d be the colour with two vertices in T.
If d has two vertices in U, these four vertices would form a 4-cycle unless 0 and 3 are both among them; this is (c), with c = d.
If d has one vertex in U, then d has two vertices in T and one in U, and d' has one in T and two in U. If 0 and 3
differ, all edges inside the colours are present, which is (b). If they agree, one of the two 3-vertex paths loses
the edge 03; this is (a). Edges: L has 8 edges, and 3, 4, 4 of them are inside colours. []

**Lemma 2 (M).** One of these holds:

- (I) 6 and 7 differ; one of them, p, has two neighbours of its colour among 8,9,10 and the other has one. Components
  inside M: a 3-vertex path with middle p and a pair of the other colour. Exactly 3 edges join different colours.
- (II) 6 and 7 have the same colour c, exactly one w in {8,9,10} has colour c, and the other two have colour c'.
  Components inside M: the path 6-w-7 and two single vertices. Exactly 4 edges join different colours.
  The third neighbour of w has colour c'.

*Proof.* If 6 and 7 differ, each of 8,9,10 agrees with exactly one of them, and nobody has three neighbours of its own
colour. If 6 and 7 have colour c: two c-vertices among 8,9,10 give a 4-cycle, and none contradicts (4). In (II) w already
has two neighbours of its own colour. []

**Lemma 3 (the block is always off by one).** If the edge from the root to the outside joins different colours, then the
numbers of white and black odd components of Q differ by exactly 1.

*Proof.* Every component meeting Q lies in Q. Start with the components inside L and inside M, then add the two links.
In L both colours have equally many odd components, one each in (a), (b) and none in (c). In M one colour, call it A, is
ahead by 1: the colour of p in (I), where A has one odd component and A' none, and c' in (II), where A has two and A' one.
So before adding links A is ahead by 1. A link between different colours changes nothing. A link inside one colour merges
two components of that colour, and they are distinct, as otherwise the link would close a monochromatic cycle; this changes the number of odd ones only if both are odd, and then lowers it by 2.

- Colour A' loses nothing. Each link has exactly one end in M, so a link inside colour A' attaches to the only component of
  colour A' in M. In (I) this is a pair; it contains only one of 8, 9, 10, so it meets at most
  one link, and merging with an even component changes no parity. In (II) it is 6-w-7, and the third neighbour
  of w has the other colour, so no link attaches to it inside colour A'.
- Colour A loses at most 2, because it starts with at most 2 + 1 = 3 odd components and each loss uses up two of them.

So at the end A is ahead by 1 or by -1. []

**Lemma 4 (plain blocks).** Call Q *plain* if xy is neither an edge of Q nor the edge from its root 9 to
the outside; then x and y are not in Q. In a plain block 9 picks the edge to the outside, and the colour opposite to the colour of 9 has exactly one more odd
component in Q than the colour of 9.

*Proof.* All 11 vertices of Q pick an edge. Let s be the number of vertices of L that pick a link. The other 6-s vertices
of L pick the edges of L that join different colours, so s = 1 in case (a) and s = 2 in (b), (c).

Case (II). Four of the five vertices of M pick the four edges of M between different colours. The fifth is w, as both
its edges in M are inside colour c; it picks its third edge.
If w = 8, it picks the link 0-8, so 0 does not, so s = 1 and we are in (a), and 3 picks 3-10. Then 0 has colour c' (it
differs from 8) and 3 has colour c (it differs from 10, which has colour c'). But in (a) they agree, a contradiction.
w = 10 is excluded by symmetry. So w = 9 picks the edge to the outside. Also 8 and 10 pick no link. If s = 1, then in (a)
exactly one link joins different colours, and 8, 10 have the same colour, so 0 and 3 differ, a contradiction. So s = 2,
both links join different colours, nothing is merged, and colour c' is ahead by 1 (Lemma 3 with A = c').

Case (I). Three vertices of M pick the three edges of M between different colours, and two vertices of M pick an edge leaving M.
If 9 is not one of these two, then 8 and 10 pick both links and s = 0, a contradiction. So 9 picks the edge to the outside,
and one of 8, 10 picks a link. As the two links are picked at most once each, s = 1, so (a) holds, both links are picked and
so join different colours, and nothing is merged. Since 0 and 3 agree, 8 and 10 agree, with colour e say. Then 9 has colour e'
(otherwise all of 8, 9, 10 would have the colour of 6 or 7). So 8-p-10 is the 3-vertex path and A = e is opposite to 9. []

## 3. Proof of the theorem

Suppose G_T has an SWC. The edge xy is either an edge f of T, or an edge inside one block Q*. Direct all other edges
of T towards f, or towards Q*.

**Claim.** Every edge of T other than f is picked by its tail, the end further from f or Q*. So all edges of T join
different colours.

*Proof.* Induct from the leaves. For a plain block this is Lemma 4. Let v be a node whose two incoming edges are picked by
their tails. If the third edge of v is f = xy there is nothing to show. Otherwise v is not x or y, and v picks an edge, which
can only be its third edge. Finally f = xy joins different colours by definition. []

So the nodes of T in one class of the bipartition are all white and those in the other are all black. Exchanging the colours (and x with y) if necessary, w of them are white and b black. Each node is a component on its own, hence odd. A block attached to a white node has a black root.
If it is plain, white is ahead by 1 in it (Lemma 4); a plain block attached to a black node has black ahead by 1.
There are 3w - (t-1) blocks at white nodes and 3b - (t-1) at black ones.
If all blocks were plain, the white odd components would exceed the black ones by

  (w - b) + (3w - (t-1)) - (3b - (t-1)) = 4(w - b).

At most one block is not plain: Q*, or the block next to f if f joins a node to a block. By Lemma 3 its
contribution is still +1 or -1, so the total changes by 0 or +-2. If w != b the total is at least 4 - 2 = 2 in absolute
value. But it must be 0. Contradiction. []

For t = 1 this is a proof for G34 without computer enumeration: the colour of the centre is ahead by 4 or by 2.
