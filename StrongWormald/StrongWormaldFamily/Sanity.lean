import StrongWormald
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-! Sanity test: K_{3,3} (order 6 ≡ 2 mod 4) HAS a Strong Wormald colouring in the sense of
`IsSWColouring`. Vertices a1 a2 a3 = 0 1 2, b1 b2 b3 = 3 4 5; x = a1 = 0, y = b1 = 3.
White: 1-4-0-5-2 (path of length 4), black: 5-1-3-2-4 (path of length 4). -/

open SimpleGraph StrongWormald

namespace StrongWormald.Sanity

def ofList (l : List (Fin 6 × Fin 6)) (u v : Fin 6) : Bool := l.contains (u, v) || l.contains (v, u)

def mk (f : Fin 6 → Fin 6 → Bool) (hs : ∀ u v, f u v = f v u) (hl : ∀ u, f u u = false) :
    SimpleGraph (Fin 6) where
  Adj u v := f u v = true
  symm := ⟨fun u v h => (hs u v) ▸ h⟩
  loopless := ⟨fun u h => by rw [hl u] at h; exact Bool.false_ne_true h⟩

instance (f hs hl) : DecidableRel (mk f hs hl).Adj := fun u v => inferInstanceAs (Decidable (f u v = true))

def kB (u v : Fin 6) : Bool := decide (u.val < 3) != decide (v.val < 3)
def wL : List (Fin 6 × Fin 6) := [(0, 4), (0, 5), (1, 4), (2, 5)]
def bL : List (Fin 6 × Fin 6) := [(3, 1), (3, 2), (1, 5), (2, 4)]

def K33 : SimpleGraph (Fin 6) := mk kB (by decide) (by decide)
def Wg : SimpleGraph (Fin 6) := mk (ofList wL) (by decide) (by decide)
def Bg : SimpleGraph (Fin 6) := mk (ofList bL) (by decide) (by decide)

instance : DecidableRel K33.Adj := fun u v => inferInstanceAs (Decidable (kB u v = true))
instance : DecidableRel Wg.Adj := fun u v => inferInstanceAs (Decidable (ofList wL u v = true))
instance : DecidableRel Bg.Adj := fun u v => inferInstanceAs (Decidable (ofList bL u v = true))

theorem deg_eq (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (v : Fin 6) :
    deg H v = (Finset.univ.filter fun u => H.Adj v u).card := by
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [mem_neighborSet]

/-- sanity of the host graph: every vertex has degree 3 -/
theorem K33_cubic : ∀ v, deg K33 v = 3 := by
  intro v; rw [deg_eq]; revert v; decide

def sW : Fin 6 → Fin 6 := ![2, 0, 4, 5, 1, 3]
def sB : Fin 6 → Fin 6 := ![5, 1, 3, 2, 4, 0]

theorem acyc (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (s : Fin 6 → Fin 6)
    (hinj : ∀ a b, s a = s b → a = b)
    (hadj : ∀ a b, H.Adj a b → (s a).val + 1 = (s b).val ∨ (s b).val + 1 = (s a).val) :
    H.IsAcyclic :=
  IsAcyclic.comap (G' := pathGraph 6) ⟨s, fun {a b} h => pathGraph_adj.mpr (hadj a b h)⟩
    (fun a b h => hinj a b h) (isAcyclic_pathGraph 6)

def phi : Fin 6 → Fin 6 := ![3, 5, 4, 0, 1, 2]
def psi : Fin 6 → Fin 6 := ![3, 4, 5, 0, 2, 1]

def isoWB : Wg ≃g Bg where
  toFun := phi
  invFun := psi
  left_inv := fun x => by revert x; decide
  right_inv := fun x => by revert x; decide
  map_rel_iff' := fun {a b} => by revert a b; decide

/-- an isomorphism of the full graphs gives one of the edge-induced subgraphs -/
def isoSub {V : Type*} {H H' : SimpleGraph V} (e : H ≃g H') : edgeSub H ≃g edgeSub H' where
  toEquiv := e.toEquiv.subtypeEquiv fun a => by
    constructor
    · rintro ⟨u, hu⟩; exact ⟨e u, e.map_adj_iff.mpr hu⟩
    · rintro ⟨u, hu⟩; exact ⟨e.symm u, by rw [← e.map_adj_iff]; simpa using hu⟩
  map_rel_iff' := by
    intro a b
    simp only [edgeSub, comap_adj, Function.Embedding.coe_subtype, Equiv.subtypeEquiv_apply]
    exact e.map_adj_iff

theorem comp_ne_two {V : Type*} [Finite V] {H : SimpleGraph V}
    (h : ∀ v, (∀ u, ¬ H.Adj v u) ∨ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ H.Reachable v a ∧
      H.Reachable v b ∧ H.Reachable v c) (C : H.ConnectedComponent) : C.supp.ncard ≠ 2 := by
  induction C using ConnectedComponent.ind with
  | h v =>
  have hm : ∀ u, u ∈ (H.connectedComponentMk v).supp ↔ H.Reachable v u := fun u => by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rcases h v with hi | ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
  · have : (H.connectedComponentMk v).supp = {v} := by
      ext u
      rw [hm, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | cons hh _ => exact absurd hh (hi _)
      · rintro rfl; rfl
    rw [this, Set.ncard_singleton]; decide
  · have h3 : ({a, b, c} : Set V).ncard = 3 := Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsub : ({a, b, c} : Set V) ⊆ (H.connectedComponentMk v).supp := by
      intro u hu
      rw [hm]
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

theorem rW : ∀ v ∈ ({1, 4, 0, 5, 2} : Finset (Fin 6)), Wg.Reachable 1 v := by
  have h14 : Wg.Reachable 1 4 := Adj.reachable (by decide)
  have h10 : Wg.Reachable 1 0 := h14.trans (Adj.reachable (by decide))
  have h15 : Wg.Reachable 1 5 := h10.trans (Adj.reachable (by decide))
  have h12 : Wg.Reachable 1 2 := h15.trans (Adj.reachable (by decide))
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals assumption

theorem rB : ∀ v ∈ ({5, 1, 3, 2, 4} : Finset (Fin 6)), Bg.Reachable 5 v := by
  have h1 : Bg.Reachable 5 1 := Adj.reachable (by decide)
  have h3 : Bg.Reachable 5 3 := h1.trans (Adj.reachable (by decide))
  have h2 : Bg.Reachable 5 2 := h3.trans (Adj.reachable (by decide))
  have h4 : Bg.Reachable 5 4 := h2.trans (Adj.reachable (by decide))
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals assumption

theorem compW : ∀ C : Wg.ConnectedComponent, C.supp.ncard ≠ 2 := by
  apply comp_ne_two
  intro v
  by_cases hv : v = 3
  · subst hv; exact Or.inl (by decide)
  · have hm : v ∈ ({1, 4, 0, 5, 2} : Finset (Fin 6)) := by revert v; decide
    have r := (rW v hm).symm
    exact Or.inr ⟨1, 4, 0, by decide, by decide, by decide, r,
      r.trans (rW 4 (by decide)), r.trans (rW 0 (by decide))⟩

theorem compB : ∀ C : Bg.ConnectedComponent, C.supp.ncard ≠ 2 := by
  apply comp_ne_two
  intro v
  by_cases hv : v = 0
  · subst hv; exact Or.inl (by decide)
  · have hm : v ∈ ({5, 1, 3, 2, 4} : Finset (Fin 6)) := by revert v; decide
    have r := (rB v hm).symm
    exact Or.inr ⟨5, 1, 3, by decide, by decide, by decide, r,
      r.trans (rB 1 (by decide)), r.trans (rB 3 (by decide))⟩

theorem K33_has_SW : IsSWColouring K33 0 3 Wg Bg := by
  refine ⟨by decide, fun u v h => ?_, fun u v h => ?_, ?_, by decide,
    ⟨acyc Wg sW (by decide) (by decide), fun v => by rw [deg_eq]; revert v; decide⟩,
    ⟨acyc Bg sB (by decide) (by decide), fun v => by rw [deg_eq]; revert v; decide⟩,
    ⟨isoSub isoWB⟩, compW, compB, by decide, by decide⟩
  · revert u v; decide
  · revert u v; decide
  · intro u v h
    rw [Ne, Sym2.eq_iff]
    revert u v; decide

example : Fintype.card (Fin 6) % 4 = 2 := by decide
example : ∃ x y W B, IsSWColouring K33 x y W B := ⟨0, 3, Wg, Bg, K33_has_SW⟩

end StrongWormald.Sanity
