import StrongWormaldFamily.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 11-vertex block

The block `QG` is `K_{3,3}` minus an edge, joined by two edges to `K_{2,3}`; vertex `9` is the root.
The two facts about its 2-colourings are checked by the kernel over all 2048 colourings.
-/

open SimpleGraph

namespace StrongWormald.Family

/-- first end of edge `e` of the block -/
def qa : Fin 16 → Fin 11 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 6, 6, 6, 7, 7, 7]

/-- second end of edge `e` of the block -/
def qb : Fin 16 → Fin 11 := ![4, 5, 8, 3, 4, 5, 3, 4, 5, 10, 8, 9, 10, 8, 9, 10]

/-- the block -/
def QG : SimpleGraph (Fin 11) where
  Adj a b := ∃ e, (qa e = a ∧ qb e = b) ∨ (qa e = b ∧ qb e = a)
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun a => by revert a; decide⟩

instance : DecidableRel QG.Adj := fun a b =>
  inferInstanceAs (Decidable (∃ e, (qa e = a ∧ qb e = b) ∨ (qa e = b ∧ qb e = a)))

/-! ### Bit-mask computation -/

/-- neighbours of vertex `a` of the block, as a bit mask -/
def nbM : ℕ → ℕ
  | 0 => 304 | 1 => 56 | 2 => 56 | 3 => 1030 | 4 => 7 | 5 => 7
  | 6 => 1792 | 7 => 1792 | 8 => 193 | 9 => 192 | 10 => 200 | _ => 0

/-- a colouring of the block as a bit mask -/
def mask (c : Fin 11 → Bool) : ℕ :=
  (c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat + 8 * (c 3).toNat + 16 * (c 4).toNat +
  32 * (c 5).toNat + 64 * (c 6).toNat + 128 * (c 7).toNat + 256 * (c 8).toNat +
  512 * (c 9).toNat + 1024 * (c 10).toNat

/-- one growth step: add to `R` all neighbours of `R` that lie in `D` -/
def stepL (D R : ℕ) (l : List ℕ) (s : ℕ) : ℕ :=
  l.foldl (fun s a => if R.testBit a then s ||| (nbM a &&& D) else s) s

def step (D R : ℕ) : ℕ := stepL D R (List.range 11) R

def grow (D : ℕ) : ℕ → ℕ → ℕ
  | 0, R => R
  | n + 1, R => grow D n (step D R)

def pop (R : ℕ) : ℕ := (List.range 11).foldl (fun s a => s + (R.testBit a).toNat) 0

/-- the vertices with the colour of `a`, as a mask -/
def colM (C a : ℕ) : ℕ := if C.testBit a then C else 2047 - C

def compM (C a : ℕ) : ℕ := grow (colM C a) 7 (2 ^ a)

def sumM (C : ℕ) : ℤ :=
  (List.range 11).foldl (fun s a => s + sgn (C.testBit a) * wt (pop (compM C a))) 0

def mono4 (C a b d e : ℕ) : Bool :=
  (C.testBit a == C.testBit b) && (C.testBit b == C.testBit d) && (C.testBit d == C.testBit e)

def k23 (C p q r s t : ℕ) : Bool :=
  (C.testBit p == C.testBit q) && (C.testBit r == C.testBit s) && (C.testBit s == C.testBit t) &&
    (C.testBit p != C.testBit r)

/-- the conditions every block satisfies -/
def baseM (C : ℕ) : Bool :=
  ((List.range 11).all fun a => a == 9 || (nbM a &&& (2047 - colM C a)) != 0) &&
  !(mono4 C 0 4 1 5) && !(mono4 C 0 4 2 5) && !(mono4 C 1 4 2 5) && !(mono4 C 1 3 2 4) &&
  !(mono4 C 1 3 2 5) && !(mono4 C 6 8 7 9) && !(mono4 C 6 8 7 10) && !(mono4 C 6 9 7 10) &&
  !(k23 C 4 5 0 1 2) && !(k23 C 1 2 3 4 5) && !(k23 C 6 7 8 9 10)

/-- components are correctly computed: nothing can be added -/
def closedM (C : ℕ) : Bool :=
  (List.range 11).all fun a => step (colM C a) (compM C a) == compM C a

/-- edge `e` joins different colours -/
def biM (C : ℕ) (e : Fin 16) : Bool := C.testBit (qa e) != C.testBit (qb e)

/-- number of edges joining different colours with both ends in `S` -/
def inM (C S : ℕ) : ℕ :=
  ((List.finRange 16).filter fun e => biM C e && S.testBit (qa e) && S.testBit (qb e)).length

/-- number of edges joining different colours with an end in `S` -/
def touchM (C S : ℕ) : ℕ :=
  ((List.finRange 16).filter fun e => biM C e && (S.testBit (qa e) || S.testBit (qb e))).length

/-- the counting conditions of a plain block; the masks are all vertices, all but 9, L + 8, L + 10 -/
def plainM (C : ℕ) : Bool :=
  decide (inM C 2047 ≤ 11) && decide (inM C 1535 ≤ 10) && decide (10 ≤ touchM C 1535) &&
  decide (7 ≤ touchM C 319) && decide (7 ≤ touchM C 1087)

def chk (C : ℕ) : Bool :=
  !(baseM C) || (closedM C && (sumM C == 3465 || sumM C == -3465) &&
    (!(plainM C) || (sumM C == -(sgn (C.testBit 9) * 3465) && touchM C 2047 == 10)))

theorem chk_all : (List.range 2048).all chk = true := by decide +kernel

end StrongWormald.Family
