import StrongWormald
import StrongWormaldFamily.Basic
import Mathlib.Data.Fintype.Card

/-!
# From a Strong Wormald colouring to a vertex colouring with picks

Colour every vertex by the colour it sees twice.  Every vertex other than `x`, `y` picks its only edge of the other colour.
-/

open SimpleGraph

namespace StrongWormald.Family

variable {V : Type*}

/-- the vertex form of a Strong Wormald colouring (`true` = white) -/
structure VForm [Fintype V] (G : SimpleGraph V) (x y : V) (c : V → Bool) (pick : V → V → Prop) :
    Prop where
  adj_xy : G.Adj x y
  cx : c x = true
  cy : c y = false
  pick_adj : ∀ v u, pick v u → G.Adj v u
  pick_ne : ∀ v u, pick v u → c v ≠ c u
  pick_unique : ∀ v u w, pick v u → pick v w → u = w
  pick_exists : ∀ v, v ≠ x → v ≠ y → ∃ u, pick v u
  pick_x : ∀ u, ¬ pick x u
  pick_y : ∀ u, ¬ pick y u
  pick_asymm : ∀ v u, pick v u → ¬ pick u v
  pick_cover : ∀ u v, G.Adj u v → c u ≠ c v → s(u, v) ≠ s(x, y) → pick u v ∨ pick v u
  no_c4 : ∀ a b d e, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e →
    ¬ (c a = c b ∧ c b = c d ∧ c d = c e)
  balance : ∑ v, sgn (c v) * wt (sz (mono G c) v) = 0

/-! ### Isomorphic colour classes have equal weights -/

/-- the graph induced on the vertices of degree 2 -/
def inner (H : SimpleGraph V) : SimpleGraph {v // deg H v = 2} := H.comap Subtype.val

theorem inner_iso {H H' : SimpleGraph V} (e : edgeSub H ≃g edgeSub H') :
    Nonempty (inner H ≃g inner H') := by
  have m : ∀ {K : SimpleGraph V} (v : {v // deg K v = 2}), v.1 ∈ supp K := fun {K} v =>
    mem_supp_of_deg K (by rw [v.2]; exact Nat.succ_ne_zero 1)
  have d1 : ∀ v : {v // deg H v = 2}, deg H' (e ⟨v.1, m v⟩).1 = 2 := fun v => by
    rw [← deg_edgeSub, deg_iso, deg_edgeSub]; exact v.2
  have d2 : ∀ v : {v // deg H' v = 2}, deg H (e.symm ⟨v.1, m v⟩).1 = 2 := fun v => by
    rw [← deg_edgeSub, deg_iso, deg_edgeSub]; exact v.2
  refine ⟨⟨⟨fun v => ⟨_, d1 v⟩, fun v => ⟨_, d2 v⟩, fun v => ?_, fun v => ?_⟩, ?_⟩⟩
  · apply Subtype.ext
    simp
  · apply Subtype.ext
    simp
  · intro a b
    exact e.map_adj_iff (v := ⟨a.1, m a⟩) (w := ⟨b.1, m b⟩)

theorem sum_inner_iso [Fintype V] {H H' : SimpleGraph V} (e : edgeSub H ≃g edgeSub H')
    [Fintype {v // deg H v = 2}] [Fintype {v // deg H' v = 2}] :
    ∑ v : {v // deg H v = 2}, wt (sz (inner H) v) =
      ∑ v : {v // deg H' v = 2}, wt (sz (inner H') v) := by
  obtain ⟨g⟩ := inner_iso e
  rw [← Equiv.sum_comp g.toEquiv]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact (sz_map (K := inner H') (K' := inner H) g g.injective (fun a b => g.map_adj_iff.symm)
    (fun a v _ => ⟨g.symm v, by simp⟩) v).symm

/-! ### A colour class contains no 4-cycle -/

theorem acyclic_no_c4 {H : SimpleGraph V} (h : H.IsAcyclic) {a b d e : V} (h1 : H.Adj a b)
    (h2 : H.Adj b d) (h3 : H.Adj d e) (h4 : H.Adj e a) (had : a ≠ d) (hbe : b ≠ e) : False := by
  refine h (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))) ?_
  rw [Walk.isCycle_def]
  have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
  refine ⟨?_, by simp, ?_⟩
  · rw [Walk.isTrail_def]
    simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons, Sym2.eq_iff,
      List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    tauto
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true]
    tauto

/-! ### The main translation -/

theorem deg_split [Fintype V] {G W B : SimpleGraph V} {v : V} {S : Set V}
    (h : G.neighborSet v \ S = W.neighborSet v ∪ B.neighborSet v)
    (hd : Disjoint (W.neighborSet v) (B.neighborSet v)) :
    (G.neighborSet v \ S).ncard = deg W v + deg B v := by
  rw [h, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  rfl

theorem eq_of_deg_le_one [Fintype V] {H : SimpleGraph V} {v u w : V} (h : deg H v ≤ 1)
    (hu : H.Adj v u) (hw : H.Adj v w) : u = w :=
  (Set.ncard_le_one (Set.toFinite _)).mp h u hu w hw

theorem deg_pos_of_adj [Fintype V] {H : SimpleGraph V} {v u : V} (hu : H.Adj v u) :
    1 ≤ deg H v :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩

theorem vform_of_sw [Fintype V] {G : SimpleGraph V} (hcub : ∀ v, deg G v = 3) {x y : V}
    {W B : SimpleGraph V} (h : IsSWColouring G x y W B) :
    ∃ (c : V → Bool) (pick : V → V → Prop), VForm G x y c pick := by
  classical
  obtain ⟨hxy, hWG, hBG, hcol, hdis, hW, hB, ⟨e⟩, hW2, hB2, hx, hy⟩ := h
  have hdisj : ∀ v, Disjoint (W.neighborSet v) (B.neighborSet v) := fun v =>
    Set.disjoint_left.mpr fun u h1 h2 => hdis v u ⟨h1, h2⟩
  -- degrees at ordinary vertices
  have hsum : ∀ v, v ≠ x → v ≠ y → deg W v + deg B v = 3 := by
    intro v h1 h2
    rw [← deg_split (G := G) (S := ∅) ?_ (hdisj v), Set.sdiff_empty]
    · exact hcub v
    · ext u
      simp only [Set.sdiff_empty, mem_neighborSet, Set.mem_union]
      constructor
      · intro hu
        refine (hcol v u hu).mpr fun hs => ?_
        rcases Sym2.eq_iff.mp hs with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact h1 h3
        · exact h2 h3
      · rintro (hu | hu)
        · exact hWG hu
        · exact hBG hu
  have hBx : ∀ u, ¬ B.Adj x u := by
    intro u hu
    by_cases huy : u = y
    · subst huy
      exact (hcol x u hxy).mp (Or.inr hu) rfl
    · exact hdis x u ⟨hx u (hBG hu) huy, hu⟩
  have hWy : ∀ u, ¬ W.Adj y u := by
    intro u hu
    by_cases hux : u = x
    · subst hux
      exact (hcol y u hxy.symm).mp (Or.inl hu) Sym2.eq_swap
    · exact hdis y u ⟨hu, hy u (hWG hu) hux⟩
  have hBx0 : deg B x = 0 := by
    have : B.neighborSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr hBx
    unfold deg; rw [this, Set.ncard_empty]
  have hWy0 : deg W y = 0 := by
    have : W.neighborSet y = ∅ := Set.eq_empty_iff_forall_notMem.mpr hWy
    unfold deg; rw [this, Set.ncard_empty]
  have hWx2 : deg W x = 2 := by
    have h1 : W.neighborSet x = G.neighborSet x \ {y} := by
      ext u
      simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hu
        refine ⟨hWG hu, ?_⟩
        rintro rfl
        exact (hcol x u hxy).mp (Or.inl hu) rfl
      · rintro ⟨h1, h2⟩; exact hx u h1 h2
    have h2 : (G.neighborSet x).ncard = 3 := hcub x
    unfold deg; rw [h1, Set.ncard_sdiff_singleton_of_mem (show y ∈ G.neighborSet x from hxy), h2]
  have hBy2 : deg B y = 2 := by
    have h1 : B.neighborSet y = G.neighborSet y \ {x} := by
      ext u
      simp only [mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hu
        refine ⟨hBG hu, ?_⟩
        rintro rfl
        exact (hcol y u hxy.symm).mp (Or.inr hu) Sym2.eq_swap
      · rintro ⟨h1, h2⟩; exact hy u h1 h2
    have h2 : (G.neighborSet y).ncard = 3 := hcub y
    unfold deg
    rw [h1, Set.ncard_sdiff_singleton_of_mem (show x ∈ G.neighborSet y from hxy.symm), h2]
  -- white vertices see black at most once, black vertices see black twice and white at most once
  have hw : ∀ v, deg W v = 2 → deg B v ≤ 1 := by
    intro v hv
    by_cases h1 : v = x
    · rw [h1, hBx0]; exact Nat.zero_le _
    by_cases h2 : v = y
    · rw [h2, hWy0] at hv; omega
    have := hsum v h1 h2; omega
  have hb : ∀ v, deg W v ≠ 2 → deg B v = 2 ∧ deg W v ≤ 1 := by
    intro v hv
    by_cases h1 : v = x
    · rw [h1] at hv; exact absurd hWx2 hv
    by_cases h2 : v = y
    · rw [h2]; exact ⟨hBy2, by rw [hWy0]; exact Nat.zero_le _⟩
    have := hsum v h1 h2
    have := hW.2 v
    have := hB.2 v
    omega
  -- an edge whose ends have the same colour has that colour
  have sameW : ∀ u v, G.Adj u v → deg W u = 2 → deg W v = 2 → W.Adj u v := by
    intro u v huv h1 h2
    have hne : s(u, v) ≠ s(x, y) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨_, h3⟩ | ⟨h3, _⟩
      · rw [h3, hWy0] at h2; omega
      · rw [h3, hWy0] at h1; omega
    rcases (hcol u v huv).mpr hne with h3 | h3
    · exact h3
    · exact (no_short B hB2 h3 (le_antisymm (hw u h1) (deg_pos_of_adj h3))
        (le_antisymm (hw v h2) (deg_pos_of_adj h3.symm))).elim
  have sameB : ∀ u v, G.Adj u v → deg W u ≠ 2 → deg W v ≠ 2 → B.Adj u v := by
    intro u v huv h1 h2
    have hne : s(u, v) ≠ s(x, y) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨h3, _⟩ | ⟨_, h3⟩
      · rw [h3] at h1; exact h1 hWx2
      · rw [h3] at h2; exact h2 hWx2
    rcases (hcol u v huv).mpr hne with h3 | h3
    · exact (no_short W hW2 h3 (le_antisymm (hb u h1).2 (deg_pos_of_adj h3))
        (le_antisymm (hb v h2).2 (deg_pos_of_adj h3.symm))).elim
    · exact h3
  let c : V → Bool := fun v => decide (deg W v = 2)
  have ct : ∀ v, c v = true ↔ deg W v = 2 := fun v => decide_eq_true_iff
  have cf : ∀ v, c v = false ↔ deg W v ≠ 2 := fun v => decide_eq_false_iff_not
  have hWmono : ∀ u v, c u = true → c v = true → (G.Adj u v ↔ W.Adj u v) := fun u v h1 h2 =>
    ⟨fun h => sameW u v h ((ct u).mp h1) ((ct v).mp h2), fun h => hWG h⟩
  have hBmono : ∀ u v, c u = false → c v = false → (G.Adj u v ↔ B.Adj u v) := fun u v h1 h2 =>
    ⟨fun h => sameB u v h ((cf u).mp h1) ((cf v).mp h2), fun h => hBG h⟩
  let pick : V → V → Prop := fun v u => if c v = true then B.Adj v u else W.Adj v u
  have pt : ∀ v u, c v = true → (pick v u ↔ B.Adj v u) := fun v u hv => by
    simp only [pick, hv, ite_true]
  have pf : ∀ v u, c v = false → (pick v u ↔ W.Adj v u) := fun v u hv => by
    simp only [pick, hv, Bool.false_eq_true, ite_false]
  have hcx : c x = true := (ct x).mpr hWx2
  have hcy : c y = false := (cf y).mpr (by rw [hWy0]; decide)
  refine ⟨c, pick, ⟨hxy, hcx, hcy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v u hp
    cases hv : c v
    · exact hWG ((pf v u hv).mp hp)
    · exact hBG ((pt v u hv).mp hp)
  · intro v u hp heq
    cases hv : c v
    · have h1 := (pf v u hv).mp hp
      exact hdis v u ⟨h1, (hBmono v u hv (heq ▸ hv)).mp (hWG h1)⟩
    · have h1 := (pt v u hv).mp hp
      exact hdis v u ⟨(hWmono v u hv (heq ▸ hv)).mp (hBG h1), h1⟩
  · intro v u w h1 h2
    cases hv : c v
    · exact eq_of_deg_le_one (hb v ((cf v).mp hv)).2 ((pf v u hv).mp h1) ((pf v w hv).mp h2)
    · exact eq_of_deg_le_one (hw v ((ct v).mp hv)) ((pt v u hv).mp h1) ((pt v w hv).mp h2)
  · intro v h1 h2
    have h3 := hsum v h1 h2
    cases hv : c v
    · have h4 := (hb v ((cf v).mp hv)).1
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
        (show (W.neighborSet v).ncard ≠ 0 from (show deg W v ≠ 0 by omega))
      exact ⟨u, (pf v u hv).mpr hu⟩
    · have h4 := (ct v).mp hv
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero
        (show (B.neighborSet v).ncard ≠ 0 from (show deg B v ≠ 0 by omega))
      exact ⟨u, (pt v u hv).mpr hu⟩
  · intro u hu; exact hBx u ((pt x u hcx).mp hu)
  · intro u hu; exact hWy u ((pf y u hcy).mp hu)
  · intro v u h1 h2
    cases hv : c v
    · have h3 := (pf v u hv).mp h1
      cases hu : c u
      · exact hdis v u ⟨h3, (hBmono v u hv hu).mp (hWG h3)⟩
      · exact hdis v u ⟨h3, ((pt u v hu).mp h2).symm⟩
    · have h3 := (pt v u hv).mp h1
      cases hu : c u
      · exact hdis v u ⟨((pf u v hu).mp h2).symm, h3⟩
      · exact hdis v u ⟨(hWmono v u hv hu).mp (hBG h3), h3⟩
  · intro u v huv hne hs
    rcases (hcol u v huv).mpr hs with h1 | h1
    · cases hu : c u
      · exact Or.inl ((pf u v hu).mpr h1)
      · cases hv : c v
        · exact Or.inr ((pf v u hv).mpr h1.symm)
        · exact absurd (hu.trans hv.symm) hne
    · cases hu : c u
      · cases hv : c v
        · exact absurd (hu.trans hv.symm) hne
        · exact Or.inr ((pt v u hv).mpr h1.symm)
      · exact Or.inl ((pt u v hu).mpr h1)
  · rintro a b d e h1 h2 h3 h4 had hbe ⟨e1, e2, e3⟩
    cases ha : c a
    · have hb' := e1 ▸ ha; have hd := e2 ▸ hb'; have he := e3 ▸ hd
      exact acyclic_no_c4 hB.1 ((hBmono a b ha hb').mp h1) ((hBmono b d hb' hd).mp h2)
        ((hBmono d e hd he).mp h3) ((hBmono e a he ha).mp h4) had hbe
    · have hb' := e1 ▸ ha; have hd := e2 ▸ hb'; have he := e3 ▸ hd
      exact acyclic_no_c4 hW.1 ((hWmono a b ha hb').mp h1) ((hWmono b d hb' hd).mp h2)
        ((hWmono d e hd he).mp h3) ((hWmono e a he ha).mp h4) had hbe
  · have hBdeg : ∀ v, deg B v = 2 ↔ ¬ (deg W v = 2) := by
      intro v
      constructor
      · intro h1 h2; have := hw v h2; omega
      · intro h1; exact (hb v h1).1
    have s1 : ∀ v : {v // deg W v = 2}, sz (mono G c) v.1 = sz (inner W) v := fun v =>
      sz_map (K := mono G c) Subtype.val Subtype.val_injective
        (fun a b => ⟨fun h => ⟨hWG h, ((ct a).mpr a.2).trans ((ct b).mpr b.2).symm⟩,
          fun h => sameW a b h.1 a.2 b.2⟩)
        (fun a u hu => ⟨⟨u, (ct u).mp (hu.2 ▸ (ct a).mpr a.2)⟩, rfl⟩) v
    have s2 : ∀ v : {v // deg B v = 2}, sz (mono G c) v.1 = sz (inner B) v := fun v =>
      sz_map (K := mono G c) Subtype.val Subtype.val_injective
        (fun a b => ⟨fun h => ⟨hBG h, ((cf a).mpr ((hBdeg a).mp a.2)).trans
            ((cf b).mpr ((hBdeg b).mp b.2)).symm⟩,
          fun h => sameB a b h.1 ((hBdeg a).mp a.2) ((hBdeg b).mp b.2)⟩)
        (fun a u hu => ⟨⟨u, (hBdeg u).mpr ((cf u).mp (hu.2 ▸ (cf a).mpr ((hBdeg a).mp a.2)))⟩,
          rfl⟩) v
    have t1 : ∑ v ∈ Finset.univ.filter (fun v => deg W v = 2),
        sgn (c v) * wt (sz (mono G c) v) = ∑ v : {v // deg W v = 2}, wt (sz (inner W) v) := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [s1 v, (ct v.1).mpr v.2]; simp [sgn]
    have t2 : ∑ v ∈ Finset.univ.filter (fun v => ¬ deg W v = 2),
        sgn (c v) * wt (sz (mono G c) v) = -∑ v : {v // deg B v = 2}, wt (sz (inner B) v) := by
      rw [Finset.filter_congr (fun v _ => (hBdeg v).symm), ← Finset.sum_subtype_eq_sum_filter,
        Finset.subtype_univ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [s2 v, (cf v.1).mpr ((hBdeg v.1).mp v.2)]; simp [sgn]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => deg W v = 2), t1, t2,
      sum_inner_iso e, add_neg_cancel]

/-! ### Consequences -/

section Consequences

variable [Fintype V] {G : SimpleGraph V} {x y : V} {c : V → Bool} {pick : V → V → Prop}

/-- every vertex has a neighbour of the other colour -/
theorem VForm.opp (h : VForm G x y c pick) (v : V) : ∃ u, G.Adj v u ∧ c v ≠ c u := by
  by_cases h1 : v = x
  · exact ⟨y, h1 ▸ h.adj_xy, by rw [h1, h.cx, h.cy]; decide⟩
  by_cases h2 : v = y
  · exact ⟨x, h2 ▸ h.adj_xy.symm, by rw [h2, h.cx, h.cy]; decide⟩
  obtain ⟨u, hu⟩ := h.pick_exists v h1 h2
  exact ⟨u, h.pick_adj v u hu, h.pick_ne v u hu⟩

/-- there is no `K_{2,3}` with one side white and the other side black -/
theorem VForm.no_k23 (h : VForm G x y c pick) (p q r s t : V) (hpq : p ≠ q) (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) (h1 : G.Adj p r) (h2 : G.Adj p s) (h3 : G.Adj p t)
    (h4 : G.Adj q r) (h5 : G.Adj q s) (h6 : G.Adj q t) :
    ¬ (c p = c q ∧ c r = c s ∧ c s = c t ∧ c p ≠ c r) := by
  rintro ⟨e1, e2, e3, e4⟩
  have key : ∀ z, G.Adj p z → G.Adj q z → c p ≠ c z → pick p z ∨ pick q z := by
    intro z hp hq hne
    have hne' : c q ≠ c z := e1 ▸ hne
    by_cases hz : z = x ∨ z = y
    · have hz0 : ∀ u, ¬ pick z u := by
        rcases hz with rfl | rfl
        · exact h.pick_x
        · exact h.pick_y
      by_cases hs : s(p, z) = s(x, y)
      · have hs' : s(q, z) ≠ s(x, y) := fun hh => hpq (Sym2.congr_left.mp (hs.trans hh.symm))
        exact Or.inr ((h.pick_cover q z hq hne' hs').resolve_right (hz0 q))
      · exact Or.inl ((h.pick_cover p z hp hne hs).resolve_right (hz0 p))
    · have hs : ∀ w, s(w, z) ≠ s(x, y) := by
        intro w hw
        rcases Sym2.eq_iff.mp hw with ⟨_, h7⟩ | ⟨_, h7⟩
        · exact hz (Or.inr h7)
        · exact hz (Or.inl h7)
      rcases h.pick_cover p z hp hne (hs p) with h7 | h7
      · exact Or.inl h7
      · rcases h.pick_cover q z hq hne' (hs q) with h8 | h8
        · exact Or.inr h8
        · exact absurd (h.pick_unique z p q h7 h8) hpq
  have k1 := key r h1 h4 e4
  have k2 := key s h2 h5 (e2 ▸ e4)
  have k3 := key t h3 h6 (e3 ▸ e2 ▸ e4)
  have u := h.pick_unique
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;>
    first
    | exact hrs (u _ _ _ k1 k2)
    | exact hrt (u _ _ _ k1 k3)
    | exact hst (u _ _ _ k2 k3)

end Consequences

end StrongWormald.Family
