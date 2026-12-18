import StrongWormaldFamily.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The 11-vertex block

The block `QG` is `K_{3,3}` minus an edge, joined by two edges to `K_{2,3}`; vertex `9` is the root.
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

end StrongWormald.Family
