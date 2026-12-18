# The infinite family, formally and in plain words

Each step has the formal statement first and then the same thing in everyday language.
The full hand proof is in [PROOF.md](PROOF.md); the Lean proof is in `StrongWormaldFamily.lean` and the folder next to it.

## What is proved

**Formal (Lean: `infinite_family`).** For every k >= 0 there is a connected cubic graph G with |V(G)| = 34 + 24k, so
|V(G)| = 2 (mod 4), that has no Strong Wormald colouring (Definition 3.8 of arXiv:1705.06928v2).

**Plain words.** Think of dots joined by lines, where every dot has exactly three lines. The question was: can you always leave one line
blank and paint all other lines white or black so that the white lines and the black lines form exactly the same collection of
paths, with no path made of a single line? We build infinitely many pictures (34 dots, 58 dots, 82 dots, ...) where this is impossible.

## Step 1. Paint the dots instead of the lines

**Formal.** Give each vertex the colour that it sees on two of its edges (x is white, y is black). Every vertex other than x and y has exactly one
edge of the other colour and "picks" it. Every edge joining different colours, except xy, is picked by exactly one of its ends.

**Plain words.** Each dot has three lines, so one colour appears twice. Paint the dot in that colour. The third line has the other
colour: the dot points at it. A line between a white dot and a black dot is pointed at by exactly one of them, never both, never
none. The blank line xy is the only exception: nobody points at it, and x and y point at nothing.

*Why not both?* If both ends pointed at a line, it would be the only line of its colour at both ends: a path made of one line, which is forbidden.

## Step 2. What must be equal

**Formal.** A path with m edges corresponds to a connected one-coloured group of m - 1 vertices. The colour classes are isomorphic, so the numbers of
white and black groups with an odd number of vertices are equal.

**Plain words.** White dots that touch each other form chains, and so do black dots. The white and black paths must match, so in particular
there must be as many white chains of odd size as black chains of odd size. We show that they cannot be equal.

## Step 3. The block always tips the scale by one

**Formal (Lean: `block_surplus`, `block_plain`).** In every 11-vertex block the numbers of white and black odd groups differ by exactly 1.
If the block does not involve xy, its root picks the bridge, and the colour opposite to the root's colour is ahead.

**Plain words.** The block has 11 dots and one line going out, from the dot called the root. Whatever you do inside it, one colour ends up with exactly one
odd chain more. And if the blank line is somewhere else, the root has to point outward, and we know which colour is ahead: the one that the root does not have.

## Step 4. All tree lines join different colours

**Formal (Lean: `tree_proper`).** A tree with P vertices has P - 1 edges. Every tree vertex that does not contain x or y picks a tree edge, and no edge is picked
twice. The number of pickers equals the number of tree edges other than xy. So every one of them is picked, and every tree edge joins different colours.

**Plain words.** Count arrows and lines. Every block without the blank line sends one arrow out, and every joining dot sends one arrow. There are exactly as many
arrows as tree lines, and no line gets two arrows. So every tree line gets one, which means that its two ends have different colours. The tree is
painted like a chessboard: white, black, white, black.

## Step 5. The scale cannot be level

**Formal (Lean: `inflate_no_sw`).** Let w and b be the numbers of white and black nodes of degree 3. Each node is an odd group on its own. There are
3(w - b) more plain-type surpluses on the side of the larger class, so the total surplus is 4(w - b), changed by 0 or 2 by the one block that contains xy. If w != b this is not 0.

**Plain words.** Say there is one more white joining dot than black. Each joining dot is worth 1 and has three lines, and those lines lead to three extra blocks
that are each worth 1 for white as well. So white is ahead by 1 + 3 = 4. The blank line can spoil only one block, and that changes the lead by at most 2. The lead is still at least 2, not 0.
So the colouring is impossible. If the number of joining dots is odd, white and black joining dots can never be equally many, and that gives the sizes 34, 58, 82, ...

**Smallest case, 34 dots.** One white joining dot and three blocks: 1 + 1 + 1 + 1 = 4, and the block with the blank line may turn its +1 into -1, which leaves 2. Never 0.

## What Lean checks

Lean checks every step from the definition to the final sentence. The two block facts of step 3 are proved the way PROOF.md proves them:
first describe the chains inside each half of the block, then add the two joining lines and see which chains merge, then count who points at which line.
No list of paintings is tried one by one. (An earlier version went through all 2048 ways to paint the 11 dots; that check is no longer part of the proof.)
The proof uses only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
