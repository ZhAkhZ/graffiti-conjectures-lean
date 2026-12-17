import StrongWormaldFamily.Caterpillar
import StrongWormaldFamily.Sanity

/-!
# Infinitely many connected cubic graphs of order 2 (mod 4) without a Strong Wormald colouring

`IsSWColouring` and `deg` are the definitions of `StrongWormald.lean` (Definition 3.8 of arXiv:1705.06928).

In plain words: for every `k = 0, 1, 2, …` there is a connected graph with `34 + 24 k` vertices, every vertex
having exactly three neighbours, whose edges cannot be coloured in the way Problem 3.12 asks for.

`StrongWormaldFamily/Sanity.lean` proves that `K_{3,3}` does have such a colouring, so the definition can be satisfied.
-/

open SimpleGraph

namespace StrongWormald

/-- For every `k` there is a connected cubic graph of order `34 + 24 k` (so of order 2 mod 4) with no
Strong Wormald colouring. -/
theorem infinite_family (k : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = 34 + 24 * k ∧ Fintype.card V % 4 = 2 ∧ G.Connected ∧ (∀ v, deg G v = 3) ∧
      ¬ ∃ x y W B, IsSWColouring G x y W B := by
  have ht : 1 ≤ 2 * k + 1 := by omega
  have hT := Family.cat_isTree (2 * k + 1) ht
  have hN := Family.cat_deg_node (2 * k + 1)
  have hL := Family.cat_deg_leaf (2 * k + 1) ht
  have hcard := Family.card_inflate hT hN hL
  rw [Fintype.card_fin] at hcard
  refine ⟨Fin (2 * k + 1) ⊕ (Fin (2 * k + 1 + 2) × Fin 11), inferInstance,
    Family.inflate (Family.cat (2 * k + 1)), by omega, by omega,
    Family.connected_inflate hT.1, Family.deg_inflate hN hL,
    Family.inflate_no_sw hT hN hL fun κ _ => Family.sgn_sum_odd (by omega) _⟩

end StrongWormald

#print axioms StrongWormald.infinite_family
#print axioms StrongWormald.Family.inflate_no_sw
