import StrongWormaldFamily.BlockSpec
import StrongWormaldFamily.Vertex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# The graphs `inflate T` and the main theorem

`T` is a tree on `N ⊕ L`: the nodes `N` have degree 3 and the leaves `L` have degree 1.
`inflate T` replaces every leaf by a copy of the 11-vertex block, attached at its root `9`.
-/

open SimpleGraph

namespace StrongWormald.Family

variable {N L : Type*}

/-- the vertex of `inflate T` that represents a vertex of `T` -/
def root : N ⊕ L → N ⊕ (L × Fin 11)
  | .inl n => .inl n
  | .inr l => .inr (l, 9)

/-- the vertex of `T` to which a vertex of `inflate T` belongs -/
def proj : N ⊕ (L × Fin 11) → N ⊕ L
  | .inl n => .inl n
  | .inr la => .inr la.1

@[simp] theorem proj_root (p : N ⊕ L) : proj (root p) = p := by cases p <;> rfl

theorem root_injective : Function.Injective (root : N ⊕ L → _) :=
  Function.LeftInverse.injective proj_root

/-- replace every leaf of `T` by a copy of the block, attached at its root -/
def inflate (T : SimpleGraph (N ⊕ L)) : SimpleGraph (N ⊕ (L × Fin 11)) where
  Adj u v := (∃ p q, T.Adj p q ∧ u = root p ∧ v = root q) ∨
    ∃ l a b, QG.Adj a b ∧ u = .inr (l, a) ∧ v = .inr (l, b)
  symm := ⟨fun _ _ h => h.elim (fun ⟨p, q, h1, h2, h3⟩ => Or.inl ⟨q, p, h1.symm, h3, h2⟩)
    (fun ⟨l, a, b, h1, h2, h3⟩ => Or.inr ⟨l, b, a, h1.symm, h3, h2⟩)⟩
  loopless := ⟨fun _ h => h.elim
    (fun ⟨_, _, h1, h2, h3⟩ => h1.ne (root_injective (h2.symm.trans h3)))
    (fun ⟨_, _, _, h1, h2, h3⟩ => h1.ne (by
      have := h2.symm.trans h3
      simpa using this))⟩

variable {T : SimpleGraph (N ⊕ L)}

theorem adj_root {p q : N ⊕ L} (h : T.Adj p q) : (inflate T).Adj (root p) (root q) :=
  Or.inl ⟨p, q, h, rfl, rfl⟩

theorem adj_block {l : L} {a b : Fin 11} :
    (inflate T).Adj (.inr (l, a)) (.inr (l, b)) ↔ QG.Adj a b := by
  constructor
  · rintro (⟨p, q, h1, h2, h3⟩ | ⟨l', a', b', h1, h2, h3⟩)
    · have h4 := congrArg proj h2
      have h5 := congrArg proj h3
      rw [proj_root] at h4 h5
      rw [← h4, ← h5] at h1
      exact absurd rfl h1.ne
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h2 h3
      rw [h2.2, h3.2]; exact h1
  · intro h; exact Or.inr ⟨l, a, b, h, rfl, rfl⟩

/-- neighbours of a vertex of a block -/
theorem adj_inr {l : L} {a : Fin 11} {v : N ⊕ (L × Fin 11)}
    (h : (inflate T).Adj (.inr (l, a)) v) :
    (a = 9 ∧ ∃ q, T.Adj (.inr l) q ∧ v = root q) ∨ ∃ b, QG.Adj a b ∧ v = .inr (l, b) := by
  rcases h with ⟨p, q, h1, h2, h3⟩ | ⟨l', a', b', h1, h2, h3⟩
  · left
    cases p with
    | inl n => simp [root] at h2
    | inr m =>
      simp only [root, Sum.inr.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, q, h1, h3⟩
  · right
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨b', h1, h3⟩

/-- neighbours of a node -/
theorem adj_inl {n : N} {v : N ⊕ (L × Fin 11)} (h : (inflate T).Adj (.inl n) v) :
    ∃ q, T.Adj (.inl n) q ∧ v = root q := by
  rcases h with ⟨p, q, h1, h2, h3⟩ | ⟨l', a', b', h1, h2, h3⟩
  · have h4 := congrArg proj h2
    rw [proj_root] at h4
    rw [← h4] at h1
    exact ⟨q, h1, h3⟩
  · simp at h2

/-! ### `inflate T` is cubic and connected -/

theorem QG_deg : ∀ a : Fin 11, (Finset.univ.filter fun b => QG.Adj a b).card = if a = 9 then 2 else 3 := by
  decide

theorem deg_inflate [Fintype N] [Fintype L] (hN : ∀ n, deg T (.inl n) = 3)
    (hL : ∀ l, deg T (.inr l) = 1) (v : N ⊕ (L × Fin 11)) : deg (inflate T) v = 3 := by
  classical
  rcases v with n | ⟨l, a⟩
  · have h : (inflate T).neighborSet (.inl n) = root '' T.neighborSet (.inl n) := by
      ext v
      constructor
      · intro hv
        obtain ⟨q, h1, h2⟩ := adj_inl hv
        exact ⟨q, h1, h2.symm⟩
      · rintro ⟨q, h1, rfl⟩
        exact adj_root h1
    unfold deg
    rw [h, Set.ncard_image_of_injective _ root_injective]
    exact hN n
  · have hf : Function.Injective (fun b : Fin 11 => (Sum.inr (l, b) : N ⊕ (L × Fin 11))) := by
      intro b b' h; simpa using h
    have hq : ((fun b : Fin 11 => (Sum.inr (l, b) : N ⊕ (L × Fin 11))) ''
        {b | QG.Adj a b}).ncard = if a = 9 then 2 else 3 := by
      rw [Set.ncard_image_of_injective _ hf, ← QG_deg a, ← Set.ncard_coe_finset]
      congr 1
      ext b; simp
    by_cases ha : a = 9
    · subst ha
      have h : (inflate T).neighborSet (.inr (l, 9)) =
          root '' T.neighborSet (.inr l) ∪ (fun b => .inr (l, b)) '' {b | QG.Adj 9 b} := by
        ext v
        constructor
        · intro hv
          rcases adj_inr hv with ⟨_, q, h1, h2⟩ | ⟨b, h1, h2⟩
          · exact Or.inl ⟨q, h1, h2.symm⟩
          · exact Or.inr ⟨b, h1, h2.symm⟩
        · rintro (⟨q, h1, rfl⟩ | ⟨b, h1, rfl⟩)
          · exact adj_root (p := .inr l) h1
          · exact adj_block.mpr h1
      have hd : Disjoint (root '' T.neighborSet (.inr l))
          ((fun b => (Sum.inr (l, b) : N ⊕ (L × Fin 11))) '' {b | QG.Adj 9 b}) := by
        rw [Set.disjoint_left]
        rintro _ ⟨q, h1, rfl⟩ ⟨b, _, h2⟩
        have h3 := congrArg proj h2
        rw [proj_root] at h3
        exact (T.ne_of_adj h1) h3
      unfold deg
      rw [h, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hq,
        Set.ncard_image_of_injective _ root_injective]
      have := hL l
      unfold deg at this
      rw [this]; rfl
    · have h : (inflate T).neighborSet (.inr (l, a)) = (fun b => .inr (l, b)) '' {b | QG.Adj a b} := by
        ext v
        constructor
        · intro hv
          rcases adj_inr hv with ⟨h1, _⟩ | ⟨b, h1, h2⟩
          · exact absurd h1 ha
          · exact ⟨b, h1, h2.symm⟩
        · rintro ⟨b, h1, rfl⟩
          exact adj_block.mpr h1
      unfold deg
      rw [h, hq, ite_eq_right ha]

theorem QG_reach (a : Fin 11) : QG.Reachable 9 a := by
  have s : ∀ {a b : Fin 11}, QG.Reachable 9 a → QG.Adj a b → QG.Reachable 9 b :=
    fun h h' => h.trans h'.reachable
  have h9 : QG.Reachable 9 9 := Reachable.refl _
  have h6 : QG.Reachable 9 6 := s h9 (by decide)
  have h7 : QG.Reachable 9 7 := s h9 (by decide)
  have h8 : QG.Reachable 9 8 := s h6 (by decide)
  have h10 : QG.Reachable 9 10 := s h6 (by decide)
  have h0 : QG.Reachable 9 0 := s h8 (by decide)
  have h3 : QG.Reachable 9 3 := s h10 (by decide)
  have h4 : QG.Reachable 9 4 := s h0 (by decide)
  have h5 : QG.Reachable 9 5 := s h0 (by decide)
  have h1 : QG.Reachable 9 1 := s h4 (by decide)
  have h2 : QG.Reachable 9 2 := s h4 (by decide)
  fin_cases a <;> assumption

theorem connected_inflate (hT : T.Connected) : (inflate T).Connected := by
  have h1 : ∀ p q, (inflate T).Reachable (root p) (root q) := fun p q =>
    (hT.preconnected p q).map (⟨root, fun h => adj_root h⟩ : T →g inflate T)
  have h2 : ∀ v, (inflate T).Reachable (root (proj v)) v := by
    rintro (n | ⟨l, a⟩)
    · exact Reachable.refl _
    · exact (QG_reach a).map
        (⟨fun b => .inr (l, b), fun h => adj_block.mpr h⟩ : QG →g inflate T)
  haveI : Nonempty (N ⊕ (L × Fin 11)) := hT.nonempty.map root
  exact ⟨fun u v => (h2 u).symm.trans ((h1 _ _).trans (h2 v))⟩

/-! ### Two counting facts about trees -/

/-- In a properly 2-coloured graph both colours have the same degree sum. -/
theorem handshake {P : Type*} [Fintype P] {T : SimpleGraph P} {κ : P → Bool}
    (hκ : ∀ p q, T.Adj p q → κ p ≠ κ q) : ∑ p, sgn (κ p) * (deg T p : ℤ) = 0 := by
  classical
  have h1 : ∀ p, (deg T p : ℤ) = ∑ q, if T.Adj p q then 1 else 0 := by
    intro p
    have : T.neighborSet p = ((Finset.univ.filter fun q => T.Adj p q : Finset P) : Set P) := by
      ext q; simp
    unfold deg
    rw [this, Set.ncard_coe_finset, Finset.card_filter]
    push_cast; rfl
  have h2 : ∑ p, sgn (κ p) * (deg T p : ℤ) = ∑ p, ∑ q, if T.Adj p q then sgn (κ p) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split <;> simp
  have h3 : ∑ p, ∑ q, (if T.Adj p q then sgn (κ p) else 0) =
      -∑ p, ∑ q, (if T.Adj p q then sgn (κ p) else 0) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : T.Adj p q
    · have := hκ p q h
      rw [ite_eq_left h, ite_eq_left h.symm]
      cases hp : κ p <;> cases hq : κ q <;> simp_all [sgn]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; rfl
  rw [h2]; omega

theorem no_leaf_leaf [Fintype N] [Fintype L] (hT : T.Connected) (hL : ∀ l, deg T (.inr l) = 1) (n : N) (l l' : L) :
    ¬ T.Adj (.inr l) (.inr l') := by
  intro h
  refine no_short T (fun C => ?_) h (hL l) (hL l')
  have h1 : ({.inl n, .inr l, .inr l'} : Set (N ⊕ L)) ⊆ C.supp := by
    intro v _
    induction C using ConnectedComponent.ind with
    | h w => exact ConnectedComponent.sound (hT.preconnected v w)
  have h2 : ({.inl n, .inr l, .inr l'} : Set (N ⊕ L)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, by simp, by simp, h.ne, rfl⟩
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

/-! ### Every edge of the tree joins different colours -/

section Main

variable [Fintype N] [Fintype L] {x y : N ⊕ (L × Fin 11)} {c : N ⊕ (L × Fin 11) → Bool}
  {pick : N ⊕ (L × Fin 11) → N ⊕ (L × Fin 11) → Prop}

theorem blockOK (h : VForm (inflate T) x y c pick) (l : L) :
    BlockOK (fun a => c (.inr (l, a))) where
  opp a ha := by
    obtain ⟨u, h1, h2⟩ := h.opp (.inr (l, a))
    rcases adj_inr h1 with ⟨h3, _⟩ | ⟨b, h3, rfl⟩
    · exact absurd h3 ha
    · exact ⟨b, h3, h2⟩
  no_c4 a b d e h1 h2 h3 h4 h5 h6 :=
    h.no_c4 _ _ _ _ (adj_block.mpr h1) (adj_block.mpr h2) (adj_block.mpr h3) (adj_block.mpr h4)
      (by simpa using h5) (by simpa using h6)
  no_k23 p q r s t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    h.no_k23 _ _ _ _ _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
      (by simpa using h4) (adj_block.mpr h5) (adj_block.mpr h6) (adj_block.mpr h7)
      (adj_block.mpr h8) (adj_block.mpr h9) (adj_block.mpr h10)

/-- vertex `a` of block `l` picks edge `e` of that block -/
def PR (pick : N ⊕ (L × Fin 11) → N ⊕ (L × Fin 11) → Prop) (l : L) (a : Fin 11) (e : Fin 16) :
    Prop :=
  (a = qa e ∧ pick (.inr (l, qa e)) (.inr (l, qb e))) ∨
  (a = qb e ∧ pick (.inr (l, qb e)) (.inr (l, qa e)))

theorem edge_unique : ∀ e e' : Fin 16, ((qa e = qa e' ∧ qb e = qb e') ∨
    (qa e = qb e' ∧ qb e = qa e')) → e = e' := by decide

theorem qadj (e : Fin 16) : QG.Adj (qa e) (qb e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩

theorem picks_block (h : VForm (inflate T) x y c pick) (l : L) (hx : proj x ≠ .inr l)
    (hy : proj y ≠ .inr l) : Picks (fun a => c (.inr (l, a))) (PR pick l) where
  bi a e hR := by
    rcases hR with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact h.pick_ne _ _ h1
    · exact (h.pick_ne _ _ h1).symm
  mem a e hR := hR.imp And.left And.left
  uniq a e e' h1 h2 := by
    apply edge_unique
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;>
      rw [← h1] at h3 <;> rw [← h2] at h4 <;>
      have h5 := h.pick_unique _ _ _ h3 h4 <;>
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h5
    · exact Or.inl ⟨h1.symm.trans h2, h5⟩
    · exact Or.inr ⟨h1.symm.trans h2, h5⟩
    · exact Or.inr ⟨h5, h1.symm.trans h2⟩
    · exact Or.inl ⟨h5, h1.symm.trans h2⟩
  inj a b e h1 h2 := by
    rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · exact h1.trans h2.symm
    · exact absurd h4 (h.pick_asymm _ _ h3)
    · exact absurd h4 (h.pick_asymm _ _ h3)
    · exact h1.trans h2.symm
  cover e he := by
    have hs : s((Sum.inr (l, qa e) : N ⊕ (L × Fin 11)), .inr (l, qb e)) ≠ s(x, y) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hx (by rw [← h1]; rfl)
      · exact hy (by rw [← h1]; rfl)
    rcases h.pick_cover _ _ (adj_block.mpr (qadj e)) he hs with h1 | h1
    · exact ⟨_, Or.inl ⟨rfl, h1⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, h1⟩⟩
  ex a ha := by
    obtain ⟨u, hu⟩ := h.pick_exists (.inr (l, a)) (fun hh => hx (by rw [← hh]; rfl))
      (fun hh => hy (by rw [← hh]; rfl))
    rcases adj_inr (h.pick_adj _ _ hu) with ⟨h3, _⟩ | ⟨b, ⟨e, h3⟩, rfl⟩
    · exact absurd h3 ha
    · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e, Or.inl ⟨rfl, hu⟩⟩
      · exact ⟨e, Or.inr ⟨rfl, hu⟩⟩

/-- every vertex of `T` that does not contain `x` or `y` picks an edge of `T` -/
theorem tree_pick (h : VForm (inflate T) x y c pick) (p : N ⊕ L) (hx : p ≠ proj x)
    (hy : p ≠ proj y) : ∃ q, T.Adj p q ∧ pick (root p) (root q) := by
  have h1 : root p ≠ x := fun hh => hx (by rw [← hh, proj_root])
  have h2 : root p ≠ y := fun hh => hy (by rw [← hh, proj_root])
  obtain ⟨u, hu⟩ := h.pick_exists _ h1 h2
  cases p with
  | inl n =>
    obtain ⟨q, h3, rfl⟩ := adj_inl (h.pick_adj _ _ hu)
    exact ⟨q, h3, hu⟩
  | inr l =>
    rcases adj_inr (h.pick_adj _ _ hu) with ⟨_, q, h3, rfl⟩ | ⟨b, ⟨e, h3⟩, rfl⟩
    · exact ⟨q, h3, hu⟩
    · refine absurd ?_ (block_plain (blockOK h l) (picks_block h l hx.symm hy.symm)).1
      rcases h3 with ⟨h3, rfl⟩ | ⟨rfl, h3⟩
      · exact ⟨e, Or.inl ⟨h3.symm, by rw [h3]; exact hu⟩⟩
      · exact ⟨e, Or.inr ⟨h3.symm, by rw [h3]; exact hu⟩⟩

theorem xy_tree (h : VForm (inflate T) x y c pick) (hne : proj x ≠ proj y) :
    T.Adj (proj x) (proj y) ∧ x = root (proj x) ∧ y = root (proj y) := by
  rcases h.adj_xy with ⟨p, q, h1, h2, h3⟩ | ⟨l, a, b, _, h2, h3⟩
  · rw [h2, h3, proj_root, proj_root]; exact ⟨h1, rfl, rfl⟩
  · exact absurd (by rw [h2, h3]; rfl) hne

/-- Every edge of `T` joins different colours: there are exactly as many vertices that must pick an
edge of `T` as there are edges of `T` to be picked. -/
theorem tree_proper (hT : T.IsTree) (h : VForm (inflate T) x y c pick) (p q : N ⊕ L)
    (hpq : T.Adj p q) : c (root p) ≠ c (root q) := by
  classical
  have hex : ∀ p, ∃ q, p ≠ proj x → p ≠ proj y → T.Adj p q ∧ pick (root p) (root q) := by
    intro p
    by_cases h1 : p ≠ proj x ∧ p ≠ proj y
    · obtain ⟨q, hq⟩ := tree_pick h p h1.1 h1.2; exact ⟨q, fun _ _ => hq⟩
    · exact ⟨p, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose f hf using hex
  let A : Finset (N ⊕ L) := (Finset.univ.erase (proj x)).erase (proj y)
  let E : Finset (Sym2 (N ⊕ L)) := T.edgeFinset.erase s(proj x, proj y)
  have hA : ∀ p, p ∈ A ↔ p ≠ proj x ∧ p ≠ proj y := fun p => by
    simp only [A, Finset.mem_erase, Finset.mem_univ, and_true]; exact and_comm
  have himg : A.image (fun p => s(p, f p)) ⊆ E := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hp' := (hA p).mp hp
    refine Finset.mem_erase.mpr ⟨fun hs => ?_, ?_⟩
    · rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp'.1 h1
      · exact hp'.2 h1
    · rw [mem_edgeFinset]; exact (hf p hp'.1 hp'.2).1
  have hinj : Set.InjOn (fun p => s(p, f p)) (A : Set (N ⊕ L)) := by
    intro p hp q hq hs
    have hp' := (hA p).mp hp
    have hq' := (hA q).mp hq
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · have h3 := (hf p hp'.1 hp'.2).2
      have h4 := (hf q hq'.1 hq'.2).2
      rw [h2] at h3
      rw [← h1] at h4
      exact absurd h4 (h.pick_asymm _ _ h3)
  have hcardT : T.edgeFinset.card + 1 = Fintype.card (N ⊕ L) := hT.card_edgeFinset
  have hcard : E.card ≤ A.card := by
    by_cases hxy : proj x = proj y
    · have h1 : E.card ≤ T.edgeFinset.card := Finset.card_erase_le
      have h2 : A.card = Fintype.card (N ⊕ L) - 1 := by
        simp only [A, hxy, Finset.erase_idem]
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    · have h1 : E.card = T.edgeFinset.card - 1 :=
        Finset.card_erase_of_mem (mem_edgeFinset.mpr (xy_tree h hxy).1)
      have h2 : A.card = Fintype.card (N ⊕ L) - 1 - 1 := by
        simp only [A]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun hh => hxy hh.symm,
          Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
  have heq : A.image (fun p => s(p, f p)) = E :=
    Finset.eq_of_subset_of_card_le himg (by rw [Finset.card_image_of_injOn hinj]; exact hcard)
  by_cases hs : s(p, q) = s(proj x, proj y)
  · have hne : proj x ≠ proj y := by
      intro h1
      rw [h1] at hs
      rcases Sym2.eq_iff.mp hs with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> exact hpq.ne (h2.trans h3.symm)
    obtain ⟨_, h1, h2⟩ := xy_tree h hne
    have e1 : c (root (proj x)) = true := h1 ▸ h.cx
    have e2 : c (root (proj y)) = false := h2 ▸ h.cy
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [e1, e2]; decide
    · rw [e1, e2]; decide
  · have h1 : s(p, q) ∈ A.image (fun p => s(p, f p)) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hs, mem_edgeFinset.mpr hpq⟩
    obtain ⟨r, hr, h2⟩ := Finset.mem_image.mp h1
    have hr' := (hA r).mp hr
    have h3 := h.pick_ne _ _ (hf r hr'.1 hr'.2).2
    rcases Sym2.eq_iff.mp h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [← h4, ← h5]; exact h3
    · rw [← h4, ← h5]; exact h3.symm

/-! ### Adding up -/

omit [Fintype N] [Fintype L] in
theorem mono_adj (hp : ∀ p q, T.Adj p q → c (root p) ≠ c (root q)) {u v : N ⊕ (L × Fin 11)}
    (h : (mono (inflate T) c).Adj u v) :
    ∃ l a b, QG.Adj a b ∧ u = .inr (l, a) ∧ v = .inr (l, b) := by
  rcases h with ⟨⟨p, q, h1, rfl, rfl⟩ | h1, h2⟩
  · exact absurd h2 (hp p q h1)
  · exact h1

omit [Fintype N] [Fintype L] in
theorem sz_node (hp : ∀ p q, T.Adj p q → c (root p) ≠ c (root q)) (n : N) :
    sz (mono (inflate T) c) (.inl n) = 1 := by
  have h := sz_map (K := mono (inflate T) c) (K' := (⊥ : SimpleGraph Unit))
    (fun _ => .inl n) (fun _ _ _ => rfl) (fun a b => by simp)
    (fun a v hv => by obtain ⟨l, a, b, _, h1, _⟩ := mono_adj hp hv; simp at h1) ()
  rw [h]
  unfold sz
  have : {u : Unit | (⊥ : SimpleGraph Unit).Reachable () u} = {()} := by
    ext u; simp
  rw [this, Set.ncard_singleton]

omit [Fintype N] [Fintype L] in
theorem sz_block (hp : ∀ p q, T.Adj p q → c (root p) ≠ c (root q)) (l : L) (a : Fin 11) :
    sz (mono (inflate T) c) (.inr (l, a)) = sz (mono QG fun a => c (.inr (l, a))) a :=
  sz_map (K := mono (inflate T) c) (K' := mono QG fun a => c (.inr (l, a)))
    (fun a => .inr (l, a)) (fun b b' h => by simpa using h)
    (fun a b => and_congr_left fun _ => adj_block.symm)
    (fun a v hv => by
      obtain ⟨l', a', b', _, h1, h2⟩ := mono_adj hp hv
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
      exact ⟨b', by rw [h2, h1.1]⟩) a

/-- **Main theorem.** Let `T` be a tree whose nodes have degree 3 and whose leaves have degree 1.
If the two colour classes of `T` never contain equally many nodes, then `inflate T` has no Strong
Wormald colouring. -/
theorem inflate_no_sw (hT : T.IsTree) (hN : ∀ n, deg T (.inl n) = 3)
    (hL : ∀ l, deg T (.inr l) = 1)
    (hw : ∀ κ : N ⊕ L → Bool, (∀ p q, T.Adj p q → κ p ≠ κ q) →
      ∑ n : N, sgn (κ (.inl n)) ≠ 0) :
    ¬ ∃ x y W B, IsSWColouring (inflate T) x y W B := by
  classical
  rintro ⟨x, y, W, B, hsw⟩
  obtain ⟨c, pick, h⟩ := vform_of_sw (deg_inflate hN hL) hsw
  have hp := tree_proper hT h
  have hd := hw (fun p => c (root p)) hp
  have hhs := handshake (κ := fun p => c (root p)) hp
  rw [Fintype.sum_sum_type] at hhs
  simp only [hN, hL, Nat.cast_ofNat, Nat.cast_one, mul_one, ← Finset.sum_mul] at hhs
  have hbal := h.balance
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hbal
  simp only [sz_node hp, sz_block hp, show wt 1 = 3465 by decide, ← Finset.sum_mul] at hbal
  -- the surplus of each block
  let S : L → ℤ := fun l =>
    ∑ a : Fin 11, sgn (c (.inr (l, a))) * wt (sz (mono QG fun a => c (.inr (l, a))) a)
  have hS : ∀ l, S l = 3465 ∨ S l = -3465 := fun l => block_surplus (blockOK h l)
  have hSp : ∀ l, proj x ≠ .inr l → proj y ≠ .inr l →
      S l + sgn (c (root (.inr l : N ⊕ L))) * 3465 = 0 := by
    intro l h1 h2
    have := (block_plain (blockOK h l) (picks_block h l h1 h2)).2
    change S l = _ at this
    rw [this]; exact neg_add_cancel _
  have hN0 : Nonempty N := by
    by_contra hh
    rw [not_nonempty_iff] at hh
    exact hd (Finset.sum_of_isEmpty _)
  obtain ⟨n0⟩ := hN0
  -- at most one block is not plain
  have hE : ∑ l, (S l + sgn (c (root (.inr l : N ⊕ L))) * 3465) = 0 ∨
      ∑ l, (S l + sgn (c (root (.inr l : N ⊕ L))) * 3465) = 6930 ∨
      ∑ l, (S l + sgn (c (root (.inr l : N ⊕ L))) * 3465) = -6930 := by
    by_cases hall : ∀ l, proj x ≠ .inr l ∧ proj y ≠ .inr l
    · exact Or.inl (Finset.sum_eq_zero fun l _ => hSp l (hall l).1 (hall l).2)
    · push Not at hall
      obtain ⟨l0, hl0⟩ := hall
      have hother : ∀ l, l ≠ l0 → proj x ≠ .inr l ∧ proj y ≠ .inr l := by
        intro l hl
        have hLL := no_leaf_leaf hT.1 hL n0
        by_cases hx0 : proj x = .inr l0
        · refine ⟨fun h1 => hl (Sum.inr.inj (h1.symm.trans hx0)), fun h1 => ?_⟩
          have := (xy_tree h (by rw [hx0, h1]; simpa using hl.symm)).1
          rw [hx0, h1] at this
          exact hLL _ _ this
        · have hy0 := hl0 hx0
          refine ⟨fun h1 => ?_, fun h1 => hl (Sum.inr.inj (h1.symm.trans hy0))⟩
          have := (xy_tree h (by rw [hy0, h1]; simpa using hl)).1
          rw [hy0, h1] at this
          exact hLL _ _ this
      rw [Finset.sum_eq_single l0 (fun l _ hl => hSp l (hother l hl).1 (hother l hl).2)
        (fun h1 => absurd (Finset.mem_univ _) h1)]
      rcases hS l0 with h1 | h1 <;> rw [h1] <;> cases c (root (.inr l0 : N ⊕ L)) <;>
        simp [sgn]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hE
  change _ + ∑ l, S l = 0 at hbal
  change (∑ n : N, sgn (c (root (.inl n : N ⊕ L)))) * 3465 + _ = 0 at hbal
  omega

/-- the order of `inflate T` -/
theorem card_inflate (hT : T.IsTree) (hN : ∀ n, deg T (.inl n) = 3)
    (hL : ∀ l, deg T (.inr l) = 1) :
    Fintype.card (N ⊕ (L × Fin 11)) = 12 * Fintype.card N + 22 := by
  classical
  have h1 : T.edgeFinset.card + 1 = Fintype.card (N ⊕ L) := hT.card_edgeFinset
  have h2 := T.sum_degrees_eq_twice_card_edges
  have h3 : ∀ p, T.degree p = deg T p := fun p => by
    unfold deg
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl
  simp only [h3, Fintype.sum_sum_type, hN, hL, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1 ⊢
  omega

end Main

end StrongWormald.Family
