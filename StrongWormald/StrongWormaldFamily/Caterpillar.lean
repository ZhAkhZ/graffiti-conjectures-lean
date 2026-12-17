import StrongWormaldFamily.Tree
import Mathlib.Data.Fintype.Sum

/-!
# An explicit tree with `t` nodes for every `t ≥ 1`

Nodes `0, …, t-1` form a path.  Leaf `i < t` hangs at node `i`, leaf `t` at node `0` and leaf `t+1` at node `t-1`.
-/

open SimpleGraph

namespace StrongWormald.Family

/-- leaf `l` hangs at node `i` -/
def hang (t : ℕ) (i : Fin t) (l : Fin (t + 2)) : Prop :=
  l.1 = i.1 ∨ (i.1 = 0 ∧ l.1 = t) ∨ (i.1 + 1 = t ∧ l.1 = t + 1)

/-- the caterpillar -/
def cat (t : ℕ) : SimpleGraph (Fin t ⊕ Fin (t + 2)) where
  Adj
    | .inl i, .inl j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .inl i, .inr l => hang t i l
    | .inr l, .inl i => hang t i l
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | l) (j | m) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | l) h
    · rcases h with h | h <;> omega
    · exact h⟩

theorem cat_deg_node (t : ℕ) (i : Fin t) : deg (cat t) (.inl i) = 3 := by
  have hi := i.2
  let a : Fin t ⊕ Fin (t + 2) := .inr ⟨i.1, by omega⟩
  let b : Fin t ⊕ Fin (t + 2) := if h : i.1 = 0 then .inr ⟨t, by omega⟩ else .inl ⟨i.1 - 1, by omega⟩
  let d : Fin t ⊕ Fin (t + 2) :=
    if h : i.1 + 1 = t then .inr ⟨t + 1, by omega⟩ else .inl ⟨i.1 + 1, by omega⟩
  refine Set.ncard_eq_three.mpr ⟨a, b, d, ?_, ?_, ?_, ?_⟩
  · simp only [a, b]; split <;> simp [Fin.ext_iff]; omega
  · simp only [a, d]; split <;> simp [Fin.ext_iff]; omega
  · simp only [b, d]; split <;> split <;> simp [Fin.ext_iff]
  · ext v
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff, a, b, d]
    rcases v with j | l
    · change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔ _
      have hj := j.2
      split <;> split <;> simp [Fin.ext_iff] <;> omega
    · change hang t i l ↔ _
      unfold hang
      split <;> split <;> simp [Fin.ext_iff] <;> omega

theorem cat_deg_leaf (t : ℕ) (ht : 1 ≤ t) (l : Fin (t + 2)) : deg (cat t) (.inr l) = 1 := by
  have hl := l.2
  let i : Fin t := ⟨if l.1 < t then l.1 else if l.1 = t then 0 else t - 1, by
    split
    · assumption
    · split <;> omega⟩
  refine Set.ncard_eq_one.mpr ⟨.inl i, ?_⟩
  ext v
  simp only [mem_neighborSet, Set.mem_singleton_iff]
  rcases v with j | m
  · change hang t j l ↔ _
    have hj := j.2
    simp only [Sum.inl.injEq, Fin.ext_iff, i, hang]
    split
    · omega
    · split <;> omega
  · simp [cat]

theorem cat_connected (t : ℕ) (ht : 1 ≤ t) : (cat t).Connected := by
  have h0 : ∀ i (hi : i < t), (cat t).Reachable (.inl ⟨0, ht⟩) (.inl ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; exact Reachable.refl _
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact Or.inl rfl
  have h1 : ∀ v, (cat t).Reachable (.inl ⟨0, ht⟩) v := by
    rintro (i | l)
    · exact h0 i.1 i.2
    · obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
        (show ((cat t).neighborSet (.inr l)).ncard ≠ 0 by
          rw [show ((cat t).neighborSet (.inr l)).ncard = 1 from cat_deg_leaf t ht l]
          exact one_ne_zero)
      rcases u with i | m
      · exact (h0 i.1 i.2).trans (Adj.reachable (Adj.symm hu))
      · exact hu.elim
  haveI : Nonempty (Fin t ⊕ Fin (t + 2)) := ⟨.inl ⟨0, ht⟩⟩
  exact ⟨fun u v => (h1 u).symm.trans (h1 v)⟩

theorem cat_isTree (t : ℕ) (ht : 1 ≤ t) : (cat t).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨cat_connected t ht, ?_⟩
  have h2 := (cat t).sum_degrees_eq_twice_card_edges
  have h3 : ∀ p, (cat t).degree p = deg (cat t) p := fun p => by
    unfold deg
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl
  simp only [h3, Fintype.sum_sum_type, cat_deg_node, cat_deg_leaf t ht, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_fin] at h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sgn_sum_odd {t : ℕ} (ht : t % 2 = 1) (f : Fin t → Bool) : ∑ i, sgn (f i) ≠ 0 := by
  have h : ∀ i, sgn (f i) = 2 * (if f i then 1 else 0) - 1 := fun i => by
    cases f i <;> rfl
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  omega

end StrongWormald.Family
