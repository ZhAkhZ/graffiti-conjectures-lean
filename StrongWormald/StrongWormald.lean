import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Abreu–Goedgebeur–Labbate–Mazzuoccolo, Problem 3.12 (arXiv:1705.06928), connected version

"Does every cubic graph of order 2 (mod 4) have a Strong Wormald Colouring?"

Read literally this fails for the disconnected graph 3K3,3, so this file treats connected graphs.

Strong Wormald colouring (Def. 3.8): an edge `xy` is left uncoloured, the remaining edges are coloured
white/black so that both monochromatic subgraphs are isomorphic linear forests whose paths all have
length at least 2, `x` is incident with two white edges and `y` with two black edges.

We disprove it with an explicit connected cubic graph on 34 vertices.
-/

open SimpleGraph

namespace StrongWormald

section General

variable {V : Type*}

/-- degree, defined via `Set.ncard` (no decidability needed) -/
noncomputable def deg (H : SimpleGraph V) (v : V) : ℕ := (H.neighborSet v).ncard

/-- a linear forest: acyclic with maximum degree at most 2 (components are paths) -/
def IsLinearForest (H : SimpleGraph V) : Prop := H.IsAcyclic ∧ ∀ v, deg H v ≤ 2

/-- vertices incident with at least one edge -/
def supp (H : SimpleGraph V) : Set V := {v | ∃ u, H.Adj v u}

/-- the monochromatic subgraph spanned by the edges of `H` (isolated vertices dropped) -/
def edgeSub (H : SimpleGraph V) : SimpleGraph (supp H) := H.induce (supp H)

/-- `(x, y, W, B)` is a Strong Wormald colouring of `G` (Def. 3.8 of the paper):
`xy ∈ E(G)` is uncoloured, every other edge gets exactly one of the colours W (white) / B (black),
both colour classes are linear forests, the edge-induced monochromatic subgraphs are isomorphic,
no monochromatic path has length 1 (i.e. no component of a colour class has exactly 2 vertices),
`x` is incident with two white edges and `y` with two black edges. -/
def IsSWColouring (G : SimpleGraph V) (x y : V) (W B : SimpleGraph V) : Prop :=
  G.Adj x y ∧ W ≤ G ∧ B ≤ G ∧
  (∀ u v, G.Adj u v → ((W.Adj u v ∨ B.Adj u v) ↔ s(u, v) ≠ s(x, y))) ∧
  (∀ u v, ¬ (W.Adj u v ∧ B.Adj u v)) ∧
  IsLinearForest W ∧ IsLinearForest B ∧
  Nonempty (edgeSub W ≃g edgeSub B) ∧
  (∀ C : W.ConnectedComponent, C.supp.ncard ≠ 2) ∧
  (∀ C : B.ConnectedComponent, C.supp.ncard ≠ 2) ∧
  (∀ z, G.Adj x z → z ≠ y → W.Adj x z) ∧
  (∀ z, G.Adj y z → z ≠ x → B.Adj y z)

/-- Problem 3.12 (connected version) as a proposition. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → (∀ v, deg G v = 3) →
    Fintype.card V % 4 = 2 → ∃ x y W B, IsSWColouring G x y W B

/-- vertices that are centres of a monochromatic path of length 2 -/
def P2set (H : SimpleGraph V) : Set V :=
  {v | deg H v = 2 ∧ ∀ u, H.Adj v u → deg H u = 1}

/-- vertices that are inner vertices of a monochromatic path of length 3 -/
def P3set (H : SimpleGraph V) : Set V :=
  {v | ∃ u, H.Adj v u ∧ deg H v = 2 ∧ deg H u = 2 ∧ (∀ z, H.Adj v z → z ≠ u → deg H z = 1) ∧
    (∀ z, H.Adj u z → z ≠ v → deg H z = 1)}

variable {V' : Type*} {H : SimpleGraph V} {H' : SimpleGraph V'}

theorem neighborSet_iso (e : H ≃g H') (v : V) :
    H'.neighborSet (e v) = e '' H.neighborSet v := by
  ext w
  simp only [mem_neighborSet, Set.mem_image]
  constructor
  · intro h
    refine ⟨e.symm w, ?_, by simp⟩
    rw [← e.map_adj_iff]
    simpa using h
  · rintro ⟨u, hu, rfl⟩
    exact e.map_adj_iff.mpr hu

theorem deg_iso (e : H ≃g H') (v : V) : deg H' (e v) = deg H v := by
  unfold deg
  rw [neighborSet_iso e v]
  exact Set.ncard_image_of_injective _ e.injective

theorem P2set_iso (e : H ≃g H') : (P2set H').ncard = (P2set H).ncard := by
  have h : P2set H = e ⁻¹' P2set H' := by
    ext v
    simp only [P2set, Set.mem_ofPred_eq, Set.mem_preimage, deg_iso]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu => ?_⟩
      have := h2 (e.symm u) (by rw [← e.map_adj_iff]; simpa using hu)
      rw [← deg_iso e] at this
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu => ?_⟩
      rw [← deg_iso e]
      exact h2 _ (e.map_adj_iff.mpr hu)
  rw [h, Set.ncard_preimage_of_injective_subset_range e.injective]
  intro x _
  exact ⟨e.symm x, by simp⟩

theorem P3set_iso (e : H ≃g H') : (P3set H').ncard = (P3set H).ncard := by
  have h : P3set H = e ⁻¹' P3set H' := by
    ext v
    simp only [P3set, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨u, hvu, h1, h2, h3, h4⟩
      refine ⟨e u, e.map_adj_iff.mpr hvu, by rw [deg_iso]; exact h1, by rw [deg_iso]; exact h2,
        fun z hz hzu => ?_, fun z hz hzv => ?_⟩
      · have hz' : H.Adj v (e.symm z) := by rw [← e.map_adj_iff]; simpa using hz
        have := h3 (e.symm z) hz' (fun h => hzu (by rw [← h]; simp))
        rw [← deg_iso e] at this
        simpa using this
      · have hz' : H.Adj u (e.symm z) := by rw [← e.map_adj_iff]; simpa using hz
        have := h4 (e.symm z) hz' (fun h => hzv (by rw [← h]; simp))
        rw [← deg_iso e] at this
        simpa using this
    · rintro ⟨u, hvu, h1, h2, h3, h4⟩
      have hu : H.Adj v (e.symm u) := by rw [← e.map_adj_iff]; simpa using hvu
      refine ⟨e.symm u, hu, by rw [← deg_iso e]; exact h1, by rw [← deg_iso e]; simpa using h2,
        fun z hz hzu => ?_, fun z hz hzv => ?_⟩
      · rw [← deg_iso e]
        exact h3 _ (e.map_adj_iff.mpr hz) (fun h => hzu (by rw [← e.symm_apply_apply z, h]))
      · rw [← deg_iso e]
        refine h4 _ ?_ (fun h => hzv (e.injective h))
        have := e.map_adj_iff.mpr hz
        simpa using this
  rw [h, Set.ncard_preimage_of_injective_subset_range e.injective]
  intro x _
  exact ⟨e.symm x, by simp⟩

theorem neighborSet_edgeSub (H : SimpleGraph V) (v : supp H) :
    Subtype.val '' ((edgeSub H).neighborSet v) = H.neighborSet v := by
  ext w
  simp only [Set.mem_image, mem_neighborSet, edgeSub, induce_adj]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact hu
  · intro h
    exact ⟨⟨w, v.1, h.symm⟩, h, rfl⟩

theorem deg_edgeSub (H : SimpleGraph V) (v : supp H) : deg (edgeSub H) v = deg H v := by
  unfold deg
  rw [← neighborSet_edgeSub, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem mem_supp_of_deg (H : SimpleGraph V) {v : V} (h : deg H v ≠ 0) : v ∈ supp H := by
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨u, hu⟩

theorem P2set_edgeSub (H : SimpleGraph V) : (P2set (edgeSub H)).ncard = (P2set H).ncard := by
  have h : P2set (edgeSub H) = Subtype.val ⁻¹' P2set H := by
    ext v
    simp only [P2set, Set.mem_ofPred_eq, Set.mem_preimage, deg_edgeSub]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu => ?_⟩
      exact h2 ⟨u, v.1, hu.symm⟩ hu
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun u hu => h2 u.1 hu⟩
  rw [h, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  intro x hx
  exact ⟨⟨x, mem_supp_of_deg H (by rw [hx.1]; exact Nat.succ_ne_zero 1)⟩, rfl⟩

theorem P3set_edgeSub (H : SimpleGraph V) : (P3set (edgeSub H)).ncard = (P3set H).ncard := by
  have h : P3set (edgeSub H) = Subtype.val ⁻¹' P3set H := by
    ext v
    simp only [P3set, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨u, hvu, h1, h2, h3, h4⟩
      refine ⟨u.1, hvu, by rwa [deg_edgeSub] at h1, by rwa [deg_edgeSub] at h2,
        fun z hz hzu => ?_, fun z hz hzv => ?_⟩
      · have := h3 ⟨z, v.1, hz.symm⟩ hz (fun h => hzu (by rw [← h]))
        rwa [deg_edgeSub] at this
      · have := h4 ⟨z, u.1, hz.symm⟩ hz (fun h => hzv (by rw [← h]))
        rwa [deg_edgeSub] at this
    · rintro ⟨u, hvu, h1, h2, h3, h4⟩
      refine ⟨⟨u, v.1, hvu.symm⟩, hvu, by rw [deg_edgeSub]; exact h1,
        by rw [deg_edgeSub]; exact h2, fun z hz hzu => ?_, fun z hz hzv => ?_⟩
      · rw [deg_edgeSub]
        exact h3 z.1 hz (fun h => hzu (Subtype.ext h))
      · rw [deg_edgeSub]
        exact h4 z.1 hz (fun h => hzv (Subtype.ext h))
  rw [h, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective]
  intro x hx
  obtain ⟨u, _, h1, _⟩ := hx
  exact ⟨⟨x, mem_supp_of_deg H (by rw [h1]; exact Nat.succ_ne_zero 1)⟩, rfl⟩

/-- a colour class without 2-vertex components has no edge whose ends both have degree 1 -/
theorem no_short (H : SimpleGraph V) (h : ∀ C : H.ConnectedComponent, C.supp.ncard ≠ 2)
    {u v : V} (huv : H.Adj u v) (hu : deg H u = 1) (hv : deg H v = 1) : False := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hu
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hv
  have hNu : H.neighborSet u = {v} := by
    have : v ∈ H.neighborSet u := huv
    rw [ha, Set.mem_singleton_iff] at this
    rw [ha, this]
  have hNv : H.neighborSet v = {u} := by
    have : u ∈ H.neighborSet v := huv.symm
    rw [hb, Set.mem_singleton_iff] at this
    rw [hb, this]
  have key : ∀ {a b : V} (p : H.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a' b' c' hadj p ih =>
      intro ha'
      apply ih
      rcases ha' with rfl | rfl
      · have : b' ∈ H.neighborSet a' := hadj
        rw [hNu] at this
        exact Or.inr this
      · have : b' ∈ H.neighborSet a' := hadj
        rw [hNv] at this
        exact Or.inl this
  apply h (H.connectedComponentMk u)
  have hs : (H.connectedComponentMk u).supp = {u, v} := by
    ext w
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨p⟩
      exact key p.reverse (Or.inl rfl)
    · rintro (rfl | rfl)
      · exact Reachable.refl _
      · exact huv.reachable.symm
  rw [hs, Set.ncard_pair huv.ne]

end General


/-! ## The counterexample: centre `0` joined by bridges to three copies of an 11-vertex block -/

section Concrete

/-- first endpoint of edge `i` -/
def ea : Fin 51 → Fin 34 := ![1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 7, 7, 7, 8, 8, 8, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 18, 18, 18, 19, 19, 19, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 29, 29, 29, 30, 30, 30, 0, 0, 0]

/-- second endpoint of edge `i` -/
def eb : Fin 51 → Fin 34 := ![5, 6, 9, 4, 5, 6, 4, 5, 6, 11, 9, 10, 11, 9, 10, 11, 16, 17, 20, 15, 16, 17, 15, 16, 17, 22, 20, 21, 22, 20, 21, 22, 27, 28, 31, 26, 27, 28, 26, 27, 28, 33, 31, 32, 33, 31, 32, 33, 10, 21, 32]

/-- the three neighbours of each vertex -/
def nb : Fin 34 → Fin 3 → Fin 34 :=
  ![![10, 21, 32],
    ![5, 6, 9],
    ![4, 5, 6],
    ![4, 5, 6],
    ![2, 3, 11],
    ![1, 2, 3],
    ![1, 2, 3],
    ![9, 10, 11],
    ![9, 10, 11],
    ![1, 7, 8],
    ![7, 8, 0],
    ![4, 7, 8],
    ![16, 17, 20],
    ![15, 16, 17],
    ![15, 16, 17],
    ![13, 14, 22],
    ![12, 13, 14],
    ![12, 13, 14],
    ![20, 21, 22],
    ![20, 21, 22],
    ![12, 18, 19],
    ![18, 19, 0],
    ![15, 18, 19],
    ![27, 28, 31],
    ![26, 27, 28],
    ![26, 27, 28],
    ![24, 25, 33],
    ![23, 24, 25],
    ![23, 24, 25],
    ![31, 32, 33],
    ![31, 32, 33],
    ![23, 29, 30],
    ![29, 30, 0],
    ![26, 29, 30]]

/-- the three incident edges of each vertex (`ie v j` joins `v` and `nb v j`) -/
def ie : Fin 34 → Fin 3 → Fin 51 :=
  ![![48, 49, 50],
    ![0, 1, 2],
    ![3, 4, 5],
    ![6, 7, 8],
    ![3, 6, 9],
    ![0, 4, 7],
    ![1, 5, 8],
    ![10, 11, 12],
    ![13, 14, 15],
    ![2, 10, 13],
    ![11, 14, 48],
    ![9, 12, 15],
    ![16, 17, 18],
    ![19, 20, 21],
    ![22, 23, 24],
    ![19, 22, 25],
    ![16, 20, 23],
    ![17, 21, 24],
    ![26, 27, 28],
    ![29, 30, 31],
    ![18, 26, 29],
    ![27, 30, 49],
    ![25, 28, 31],
    ![32, 33, 34],
    ![35, 36, 37],
    ![38, 39, 40],
    ![35, 38, 41],
    ![32, 36, 39],
    ![33, 37, 40],
    ![42, 43, 44],
    ![45, 46, 47],
    ![34, 42, 45],
    ![43, 46, 50],
    ![41, 44, 47]]

def adjB (u v : Fin 34) : Bool := nb u 0 == v || nb u 1 == v || nb u 2 == v

theorem adjB_symm : ∀ u v : Fin 34, adjB u v = adjB v u := by decide

theorem adjB_irrefl : ∀ u : Fin 34, adjB u u = false := by decide

/-- The 34-vertex counterexample. -/
def G34 : SimpleGraph (Fin 34) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G34.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

theorem G34_adj (v u : Fin 34) : G34.Adj v u ↔ nb v 0 = u ∨ nb v 1 = u ∨ nb v 2 = u := by
  show adjB v u = true ↔ _
  simp [adjB, or_assoc]

theorem F_e : ∀ v : Fin 34, ∀ j : Fin 3,
    (ea (ie v j) = v ∧ eb (ie v j) = nb v j) ∨ (eb (ie v j) = v ∧ ea (ie v j) = nb v j) := by
  decide

theorem F_d : ∀ v : Fin 34, nb v 0 ≠ nb v 1 ∧ nb v 0 ≠ nb v 2 ∧ nb v 1 ≠ nb v 2 := by decide

theorem F_adj_e : ∀ i : Fin 51, adjB (ea i) (eb i) = true := by decide

theorem G34_connected : G34.Connected := by
  have r0 : G34.Reachable 0 0 := Reachable.refl _
  have r10 : G34.Reachable 0 10 := r0.trans (Adj.reachable (by decide : G34.Adj 0 10))
  have r21 : G34.Reachable 0 21 := r0.trans (Adj.reachable (by decide : G34.Adj 0 21))
  have r32 : G34.Reachable 0 32 := r0.trans (Adj.reachable (by decide : G34.Adj 0 32))
  have r7 : G34.Reachable 0 7 := r10.trans (Adj.reachable (by decide : G34.Adj 10 7))
  have r8 : G34.Reachable 0 8 := r10.trans (Adj.reachable (by decide : G34.Adj 10 8))
  have r18 : G34.Reachable 0 18 := r21.trans (Adj.reachable (by decide : G34.Adj 21 18))
  have r19 : G34.Reachable 0 19 := r21.trans (Adj.reachable (by decide : G34.Adj 21 19))
  have r29 : G34.Reachable 0 29 := r32.trans (Adj.reachable (by decide : G34.Adj 32 29))
  have r30 : G34.Reachable 0 30 := r32.trans (Adj.reachable (by decide : G34.Adj 32 30))
  have r9 : G34.Reachable 0 9 := r7.trans (Adj.reachable (by decide : G34.Adj 7 9))
  have r11 : G34.Reachable 0 11 := r7.trans (Adj.reachable (by decide : G34.Adj 7 11))
  have r20 : G34.Reachable 0 20 := r18.trans (Adj.reachable (by decide : G34.Adj 18 20))
  have r22 : G34.Reachable 0 22 := r18.trans (Adj.reachable (by decide : G34.Adj 18 22))
  have r31 : G34.Reachable 0 31 := r29.trans (Adj.reachable (by decide : G34.Adj 29 31))
  have r33 : G34.Reachable 0 33 := r29.trans (Adj.reachable (by decide : G34.Adj 29 33))
  have r1 : G34.Reachable 0 1 := r9.trans (Adj.reachable (by decide : G34.Adj 9 1))
  have r4 : G34.Reachable 0 4 := r11.trans (Adj.reachable (by decide : G34.Adj 11 4))
  have r12 : G34.Reachable 0 12 := r20.trans (Adj.reachable (by decide : G34.Adj 20 12))
  have r15 : G34.Reachable 0 15 := r22.trans (Adj.reachable (by decide : G34.Adj 22 15))
  have r23 : G34.Reachable 0 23 := r31.trans (Adj.reachable (by decide : G34.Adj 31 23))
  have r26 : G34.Reachable 0 26 := r33.trans (Adj.reachable (by decide : G34.Adj 33 26))
  have r5 : G34.Reachable 0 5 := r1.trans (Adj.reachable (by decide : G34.Adj 1 5))
  have r6 : G34.Reachable 0 6 := r1.trans (Adj.reachable (by decide : G34.Adj 1 6))
  have r2 : G34.Reachable 0 2 := r4.trans (Adj.reachable (by decide : G34.Adj 4 2))
  have r3 : G34.Reachable 0 3 := r4.trans (Adj.reachable (by decide : G34.Adj 4 3))
  have r16 : G34.Reachable 0 16 := r12.trans (Adj.reachable (by decide : G34.Adj 12 16))
  have r17 : G34.Reachable 0 17 := r12.trans (Adj.reachable (by decide : G34.Adj 12 17))
  have r13 : G34.Reachable 0 13 := r15.trans (Adj.reachable (by decide : G34.Adj 15 13))
  have r14 : G34.Reachable 0 14 := r15.trans (Adj.reachable (by decide : G34.Adj 15 14))
  have r27 : G34.Reachable 0 27 := r23.trans (Adj.reachable (by decide : G34.Adj 23 27))
  have r28 : G34.Reachable 0 28 := r23.trans (Adj.reachable (by decide : G34.Adj 23 28))
  have r24 : G34.Reachable 0 24 := r26.trans (Adj.reachable (by decide : G34.Adj 26 24))
  have r25 : G34.Reachable 0 25 := r26.trans (Adj.reachable (by decide : G34.Adj 26 25))
  have hall : ∀ v, G34.Reachable 0 v := by
    intro v
    fin_cases v
    exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33]
  rw [connected_iff]
  exact ⟨fun u v => (hall u).symm.trans (hall v), inferInstance⟩

theorem forall_nb {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) (Q : Fin 34 → Prop) :
    (∀ u, H.Adj v u → Q u) ↔ (H.Adj v (nb v 0) → Q (nb v 0)) ∧ (H.Adj v (nb v 1) → Q (nb v 1)) ∧
      (H.Adj v (nb v 2) → Q (nb v 2)) := by
  constructor
  · intro h
    exact ⟨h _, h _, h _⟩
  · rintro ⟨h0, h1, h2⟩ u hu
    rcases (G34_adj v u).mp (hH hu) with rfl | rfl | rfl
    · exact h0 hu
    · exact h1 hu
    · exact h2 hu

theorem exists_nb {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) (Q : Fin 34 → Prop) :
    (∃ u, H.Adj v u ∧ Q u) ↔ (H.Adj v (nb v 0) ∧ Q (nb v 0)) ∨ (H.Adj v (nb v 1) ∧ Q (nb v 1)) ∨
      (H.Adj v (nb v 2) ∧ Q (nb v 2)) := by
  constructor
  · rintro ⟨u, hu, hq⟩
    rcases (G34_adj v u).mp (hH hu) with rfl | rfl | rfl
    · exact Or.inl ⟨hu, hq⟩
    · exact Or.inr (Or.inl ⟨hu, hq⟩)
    · exact Or.inr (Or.inr ⟨hu, hq⟩)
  · rintro (h | h | h) <;> exact ⟨_, h⟩

open Classical in
/-- the colour bit of edge `i` in the colour class `H` -/
noncomputable def bits (H : SimpleGraph (Fin 34)) (i : Fin 51) : Bool := decide (H.Adj (ea i) (eb i))

theorem adj_nb (H : SimpleGraph (Fin 34)) (v : Fin 34) (j : Fin 3) :
    H.Adj v (nb v j) ↔ bits H (ie v j) = true := by
  unfold bits
  simp only [decide_eq_true_eq]
  rcases F_e v j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact H.adj_comm _ _

theorem deg_bits {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    deg H v = (bits H (ie v 0)).toNat + (bits H (ie v 1)).toNat + (bits H (ie v 2)).toNat := by
  classical
  obtain ⟨d01, d02, d12⟩ := F_d v
  have hs : H.neighborSet v =
      ↑(({nb v 0, nb v 1, nb v 2} : Finset (Fin 34)).filter (fun u => H.Adj v u)) := by
    ext u
    rw [Finset.coe_filter]
    constructor
    · intro h
      have hu : H.Adj v u := h
      refine ⟨?_, hu⟩
      rcases (G34_adj v u).mp (hH hu) with h' | h' | h' <;> simp [← h']
    · rintro ⟨_, h⟩
      exact h
  unfold deg
  rw [hs, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert (by simp [d01, d02]),
    Finset.sum_insert (by simp [d12]), Finset.sum_singleton]
  simp only [adj_nb]
  generalize bits H (ie v 0) = a
  generalize bits H (ie v 1) = b
  generalize bits H (ie v 2) = c
  cases a <;> cases b <;> cases c <;> simp

def ex1 (a b c : Bool) : Bool := (a && !b && !c) || (!a && b && !c) || (!a && !b && c)
def ex2 (a b c : Bool) : Bool := (a && b && !c) || (a && !b && c) || (!a && b && c)
def all3 (a b c : Bool) : Bool := a && b && c

theorem toNat_one (a b c : Bool) : a.toNat + b.toNat + c.toNat = 1 ↔ ex1 a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem toNat_two (a b c : Bool) : a.toNat + b.toNat + c.toNat = 2 ↔ ex2 a b c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem toNat_le_two (a b c : Bool) : a.toNat + b.toNat + c.toNat ≤ 2 ↔ (!all3 a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide

def t1 (w : Fin 51 → Bool) (v : Fin 34) : Bool := ex1 (w (ie v 0)) (w (ie v 1)) (w (ie v 2))
def t2 (w : Fin 51 → Bool) (v : Fin 34) : Bool := ex2 (w (ie v 0)) (w (ie v 1)) (w (ie v 2))
def t3 (w : Fin 51 → Bool) (v : Fin 34) : Bool := all3 (w (ie v 0)) (w (ie v 1)) (w (ie v 2))

theorem deg_one {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    deg H v = 1 ↔ t1 (bits H) v = true := by
  rw [deg_bits hH]; exact toNat_one _ _ _

theorem deg_two {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    deg H v = 2 ↔ t2 (bits H) v = true := by
  rw [deg_bits hH]; exact toNat_two _ _ _

theorem deg_le_two {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    deg H v ≤ 2 ↔ (!t3 (bits H) v) = true := by
  rw [deg_bits hH]; exact toNat_le_two _ _ _

def nbc (w : Fin 51 → Bool) (v : Fin 34) (j : Fin 3) : Bool := !w (ie v j) || t1 w (nb v j)

def p2b (w : Fin 51 → Bool) (v : Fin 34) : Bool := t2 w v && nbc w v 0 && nbc w v 1 && nbc w v 2

def nbok (w : Fin 51 → Bool) (a b : Fin 34) (j : Fin 3) : Bool := decide (nb a j = b) || nbc w a j

def q3b (w : Fin 51 → Bool) (v : Fin 34) (j : Fin 3) : Bool :=
  w (ie v j) && t2 w v && t2 w (nb v j) && nbok w v (nb v j) 0 && nbok w v (nb v j) 1 &&
    nbok w v (nb v j) 2 && nbok w (nb v j) v 0 && nbok w (nb v j) v 1 && nbok w (nb v j) v 2

def q3v (w : Fin 51 → Bool) (v : Fin 34) : Bool := q3b w v 0 || q3b w v 1 || q3b w v 2

theorem nbc_iff {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) (j : Fin 3) :
    nbc (bits H) v j = true ↔ (H.Adj v (nb v j) → deg H (nb v j) = 1) := by
  unfold nbc
  rw [adj_nb, deg_one hH]
  cases bits H (ie v j) <;> simp

theorem mem_P2 {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    v ∈ P2set H ↔ p2b (bits H) v = true := by
  have h := forall_nb hH v (fun u => deg H u = 1)
  show (deg H v = 2 ∧ ∀ u, H.Adj v u → deg H u = 1) ↔ _
  rw [h, deg_two hH, ← nbc_iff hH v 0, ← nbc_iff hH v 1,
    ← nbc_iff hH v 2]
  simp only [p2b, Bool.and_eq_true, and_assoc]

theorem forall_ne_iff {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (a b : Fin 34) :
    (∀ z, H.Adj a z → z ≠ b → deg H z = 1) ↔
      nbok (bits H) a b 0 = true ∧ nbok (bits H) a b 1 = true ∧ nbok (bits H) a b 2 = true := by
  have key : ∀ j, nbok (bits H) a b j = true ↔
      (H.Adj a (nb a j) → nb a j ≠ b → deg H (nb a j) = 1) := by
    intro j
    unfold nbok
    rw [Bool.or_eq_true, decide_eq_true_iff, nbc_iff hH]
    tauto
  rw [key, key, key]
  exact forall_nb hH a (fun z => z ≠ b → deg H z = 1)

theorem q3b_iff {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) (j : Fin 3) :
    q3b (bits H) v j = true ↔ (H.Adj v (nb v j) ∧ (deg H v = 2 ∧ deg H (nb v j) = 2 ∧
      (∀ z, H.Adj v z → z ≠ nb v j → deg H z = 1) ∧
      (∀ z, H.Adj (nb v j) z → z ≠ v → deg H z = 1))) := by
  rw [forall_ne_iff hH, forall_ne_iff hH, adj_nb, deg_two hH, deg_two hH]
  simp only [q3b, Bool.and_eq_true, and_assoc]

theorem mem_P3 {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) (v : Fin 34) :
    v ∈ P3set H ↔ q3v (bits H) v = true := by
  show (∃ u, H.Adj v u ∧ deg H v = 2 ∧ deg H u = 2 ∧ (∀ z, H.Adj v z → z ≠ u → deg H z = 1) ∧
    (∀ z, H.Adj u z → z ≠ v → deg H z = 1)) ↔ _
  have h := exists_nb hH v (fun u => deg H v = 2 ∧ deg H u = 2 ∧
    (∀ z, H.Adj v z → z ≠ u → deg H z = 1) ∧ (∀ z, H.Adj u z → z ≠ v → deg H z = 1))
  rw [h]
  simp only [q3v, Bool.or_eq_true, q3b_iff hH, or_assoc]

/-- number of `v` with `f v`, as an 8-bit vector -/
def bcount (f : Fin 34 → Bool) : BitVec 8 :=
  (List.finRange 34).foldr (fun v acc => (bif f v then 1#8 else 0#8) + acc) 0#8

theorem foldr_count (f : Fin 34 → Bool) (l : List (Fin 34)) :
    l.foldr (fun v acc => (bif f v then 1#8 else 0#8) + acc) 0#8 =
      BitVec.ofNat 8 (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    by_cases h : f a = true
    · rw [List.filter_cons_of_pos h, List.length_cons, h]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [List.filter_cons_of_neg h]
      simp only [Bool.not_eq_true] at h
      rw [h]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem ncard_eq_length (f : Fin 34 → Bool) :
    ({v | f v = true} : Set (Fin 34)).ncard = ((List.finRange 34).filter f).length := by
  have h : ({v | f v = true} : Set (Fin 34)) = ↑(((List.finRange 34).filter f).toFinset) := by
    ext v
    simp [List.mem_filter, List.mem_finRange]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange 34).filter f)]

theorem bcount_eq_ncard (f : Fin 34 → Bool) (S : Set (Fin 34)) (hS : ∀ v, v ∈ S ↔ f v = true) :
    bcount f = BitVec.ofNat 8 S.ncard := by
  have h : S = {v | f v = true} := by
    ext v
    exact hS v
  rw [h, ncard_eq_length]
  exact foldr_count f _

theorem bcount_P2 {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) :
    bcount (p2b (bits H)) = BitVec.ofNat 8 (P2set H).ncard :=
  bcount_eq_ncard _ _ (mem_P2 hH)

theorem bcount_P3 {H : SimpleGraph (Fin 34)} (hH : H ≤ G34) :
    bcount (q3v (bits H)) = BitVec.ofNat 8 (P3set H).ncard :=
  bcount_eq_ncard _ _ (mem_P3 hH)

theorem bcount_single : ∀ x : Fin 34, bcount (fun v => decide (v = x)) = 1#8 := by decide

/-- the uncoloured edge, in terms of indicator functions of `x` and `y` -/
def rem (xb yb : Fin 34 → Bool) (i : Fin 51) : Bool :=
  (xb (ea i) && yb (eb i)) || (xb (eb i) && yb (ea i))

def g1 (w k : Fin 51 → Bool) (xb yb : Fin 34 → Bool) (i : Fin 51) : Bool :=
  !rem xb yb i || (!w i && !k i)
def g2 (w k : Fin 51 → Bool) (xb yb : Fin 34 → Bool) (i : Fin 51) : Bool :=
  rem xb yb i || ((w i && !k i) || (!w i && k i))
def g4x (w : Fin 51 → Bool) (xb yb : Fin 34 → Bool) (v : Fin 34) (j : Fin 3) : Bool :=
  !xb v || rem xb yb (ie v j) || w (ie v j)
def g4y (k : Fin 51 → Bool) (xb yb : Fin 34 → Bool) (v : Fin 34) (j : Fin 3) : Bool :=
  !yb v || rem xb yb (ie v j) || k (ie v j)
def g5 (w : Fin 51 → Bool) (i : Fin 51) : Bool := !w i || !(t1 w (ea i) && t1 w (eb i))

/-! ## Kernel-checked replacement of the SAT core

The 34 vertices split as the centre `0` and three copies `g = 0, 1, 2` of the leaf block `Q`
(vertices `11g+1 .. 11g+11`, root `11g+10`, internal edges `16g .. 16g+15`, bridge `48+g`).
Exactly one copy (`c`) contains `x` or `y`; the other two are "plain".  Every statement about a single copy
is proved by `decide +kernel` on Boolean atoms (copy-independent "atom" lemmas), then instantiated. -/

/-- `v` is a vertex of copy `c` -/
def inV (c : Nat) (v : Fin 34) : Bool := Nat.ble (11 * c + 1) v.val && Nat.ble v.val (11 * c + 11)

/-- `i` is an edge of copy `c` (internal or its bridge) -/
def inE (c : Nat) (i : Fin 51) : Bool :=
  (Nat.ble (16 * c) i.val && Nat.blt i.val (16 * c + 16)) || Nat.beq i.val (48 + c)

/-- the uncoloured edge `xy` lies in copy `c` or is its bridge -/
def cls (c : Nat) (x y : Fin 34) : Bool :=
  adjB x y && (inV c x || Nat.beq x.val 0) && (inV c y || Nat.beq y.val 0)

/-- number of vertices `v ∈ l` with `f v`, as an 8-bit vector -/
def grp (f : Fin 34 → Bool) (l : List (Fin 34)) : BitVec 8 :=
  l.foldr (fun v acc => (bif f v then 1#8 else 0#8) + acc) 0#8

def L0 : List (Fin 34) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def L1 : List (Fin 34) := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
def L2 : List (Fin 34) := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]

theorem foldr_init (f : Fin 34 → Bool) (l : List (Fin 34)) (a : BitVec 8) :
    l.foldr (fun v acc => (bif f v then 1#8 else 0#8) + acc) a =
      l.foldr (fun v acc => (bif f v then 1#8 else 0#8) + acc) 0#8 + a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons]
    rw [ih, BitVec.add_assoc]

theorem finRange_split : List.finRange 34 = 0 :: (L0 ++ (L1 ++ L2)) := by
  decide +kernel

theorem bsplit (f : Fin 34 → Bool) :
    bcount f = (bif f 0 then 1#8 else 0#8) + (grp f L0 + (grp f L1 + grp f L2)) := by
  unfold bcount grp
  rw [finRange_split, List.foldr_cons, List.foldr_append, List.foldr_append, foldr_init f L0,
    foldr_init f L1]

theorem ex12 : ∀ a b c : Bool, ex1 a b c = true → ex2 a b c = false := by decide

theorem t1_t2 {w : Fin 51 → Bool} {v : Fin 34} (h : t1 w v = true) : t2 w v = false :=
  ex12 _ _ _ h

theorem pre1 {w : Fin 51 → Bool} {v : Fin 34} {j : Fin 3} (h : t1 w (nb v j) = true) :
    (w (ie v j) && t2 w v && t2 w (nb v j)) = false := by
  rw [t1_t2 h, Bool.and_false]

theorem pre2 {w : Fin 51 → Bool} {v : Fin 34} {j : Fin 3} (h : t2 w v = false) :
    (w (ie v j) && t2 w v && t2 w (nb v j)) = false := by
  rw [h, Bool.and_false, Bool.false_and]

theorem pre3 {w : Fin 51 → Bool} {v : Fin 34} {j : Fin 3} (h : w (ie v j) = false) :
    (w (ie v j) && t2 w v && t2 w (nb v j)) = false := by
  rw [h, Bool.false_and, Bool.false_and]

theorem q3v_eq_false (w : Fin 51 → Bool) (v : Fin 34)
    (h0 : (w (ie v 0) && t2 w v && t2 w (nb v 0)) = false)
    (h1 : (w (ie v 1) && t2 w v && t2 w (nb v 1)) = false)
    (h2 : (w (ie v 2) && t2 w v && t2 w (nb v 2)) = false) : q3v w v = false := by
  simp only [q3v, q3b, h0, h1, h2, Bool.false_and, Bool.false_or]

theorem bimp {b t : Bool} (h : b = true → t = true) : (!b || t) = true := by
  cases b <;> cases t <;> simp_all

theorem cls_cases : ∀ x y : Fin 34, adjB x y = true →
    cls 0 x y = true ∨ cls 1 x y = true ∨ cls 2 x y = true := by
  decide +kernel

/-- group sum `sP2w` of one copy, in local atoms -/
def sP2w (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2 : Bool) : BitVec 8 :=
  ((bif ((((ex2 a0 a1 a2) && ((!a0) || (ex1 a0 a4 a7))) && ((!a1) || (ex1 a1 a5 a8))) && ((!a2) || (ex1 a2 a10 a13))) then 1#8 else 0#8) + ((bif ((((ex2 a3 a4 a5) && ((!a3) || (ex1 a3 a6 a9))) && ((!a4) || (ex1 a0 a4 a7))) && ((!a5) || (ex1 a1 a5 a8))) then 1#8 else 0#8) + ((bif ((((ex2 a6 a7 a8) && ((!a6) || (ex1 a3 a6 a9))) && ((!a7) || (ex1 a0 a4 a7))) && ((!a8) || (ex1 a1 a5 a8))) then 1#8 else 0#8) + ((bif ((((ex2 a3 a6 a9) && ((!a3) || (ex1 a3 a4 a5))) && ((!a6) || (ex1 a6 a7 a8))) && ((!a9) || (ex1 a9 a12 a15))) then 1#8 else 0#8) + ((bif ((((ex2 a0 a4 a7) && ((!a0) || (ex1 a0 a1 a2))) && ((!a4) || (ex1 a3 a4 a5))) && ((!a7) || (ex1 a6 a7 a8))) then 1#8 else 0#8) + ((bif ((((ex2 a1 a5 a8) && ((!a1) || (ex1 a0 a1 a2))) && ((!a5) || (ex1 a3 a4 a5))) && ((!a8) || (ex1 a6 a7 a8))) then 1#8 else 0#8) + ((bif ((((ex2 a10 a11 a12) && ((!a10) || (ex1 a2 a10 a13))) && ((!a11) || (ex1 a11 a14 a16))) && ((!a12) || (ex1 a9 a12 a15))) then 1#8 else 0#8) + ((bif ((((ex2 a13 a14 a15) && ((!a13) || (ex1 a2 a10 a13))) && ((!a14) || (ex1 a11 a14 a16))) && ((!a15) || (ex1 a9 a12 a15))) then 1#8 else 0#8) + ((bif ((((ex2 a2 a10 a13) && ((!a2) || (ex1 a0 a1 a2))) && ((!a10) || (ex1 a10 a11 a12))) && ((!a13) || (ex1 a13 a14 a15))) then 1#8 else 0#8) + ((bif ((((ex2 a11 a14 a16) && ((!a11) || (ex1 a10 a11 a12))) && ((!a14) || (ex1 a13 a14 a15))) && ((!a16) || ew1)) then 1#8 else 0#8) + ((bif ((((ex2 a9 a12 a15) && ((!a9) || (ex1 a3 a6 a9))) && ((!a12) || (ex1 a10 a11 a12))) && ((!a15) || (ex1 a13 a14 a15))) then 1#8 else 0#8) + 0#8)))))))))))

/-- group sum `sP2k` of one copy, in local atoms -/
def sP2k (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2 : Bool) : BitVec 8 :=
  ((bif ((((ex2 b0 b1 b2) && ((!b0) || (ex1 b0 b4 b7))) && ((!b1) || (ex1 b1 b5 b8))) && ((!b2) || (ex1 b2 b10 b13))) then 1#8 else 0#8) + ((bif ((((ex2 b3 b4 b5) && ((!b3) || (ex1 b3 b6 b9))) && ((!b4) || (ex1 b0 b4 b7))) && ((!b5) || (ex1 b1 b5 b8))) then 1#8 else 0#8) + ((bif ((((ex2 b6 b7 b8) && ((!b6) || (ex1 b3 b6 b9))) && ((!b7) || (ex1 b0 b4 b7))) && ((!b8) || (ex1 b1 b5 b8))) then 1#8 else 0#8) + ((bif ((((ex2 b3 b6 b9) && ((!b3) || (ex1 b3 b4 b5))) && ((!b6) || (ex1 b6 b7 b8))) && ((!b9) || (ex1 b9 b12 b15))) then 1#8 else 0#8) + ((bif ((((ex2 b0 b4 b7) && ((!b0) || (ex1 b0 b1 b2))) && ((!b4) || (ex1 b3 b4 b5))) && ((!b7) || (ex1 b6 b7 b8))) then 1#8 else 0#8) + ((bif ((((ex2 b1 b5 b8) && ((!b1) || (ex1 b0 b1 b2))) && ((!b5) || (ex1 b3 b4 b5))) && ((!b8) || (ex1 b6 b7 b8))) then 1#8 else 0#8) + ((bif ((((ex2 b10 b11 b12) && ((!b10) || (ex1 b2 b10 b13))) && ((!b11) || (ex1 b11 b14 b16))) && ((!b12) || (ex1 b9 b12 b15))) then 1#8 else 0#8) + ((bif ((((ex2 b13 b14 b15) && ((!b13) || (ex1 b2 b10 b13))) && ((!b14) || (ex1 b11 b14 b16))) && ((!b15) || (ex1 b9 b12 b15))) then 1#8 else 0#8) + ((bif ((((ex2 b2 b10 b13) && ((!b2) || (ex1 b0 b1 b2))) && ((!b10) || (ex1 b10 b11 b12))) && ((!b13) || (ex1 b13 b14 b15))) then 1#8 else 0#8) + ((bif ((((ex2 b11 b14 b16) && ((!b11) || (ex1 b10 b11 b12))) && ((!b14) || (ex1 b13 b14 b15))) && ((!b16) || ek1)) then 1#8 else 0#8) + ((bif ((((ex2 b9 b12 b15) && ((!b9) || (ex1 b3 b6 b9))) && ((!b12) || (ex1 b10 b11 b12))) && ((!b15) || (ex1 b13 b14 b15))) then 1#8 else 0#8) + 0#8)))))))))))

/-- group sum `sQ3w` of one copy, in local atoms -/
def sQ3w (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2 : Bool) : BitVec 8 :=
  ((bif ((((((((((a0 && (ex2 a0 a1 a2)) && (ex2 a0 a4 a7)) && (true || ((!a0) || (ex1 a0 a4 a7)))) && (false || ((!a1) || (ex1 a1 a5 a8)))) && (false || ((!a2) || (ex1 a2 a10 a13)))) && (true || ((!a0) || (ex1 a0 a1 a2)))) && (false || ((!a4) || (ex1 a3 a4 a5)))) && (false || ((!a7) || (ex1 a6 a7 a8)))) || ((((((((a1 && (ex2 a0 a1 a2)) && (ex2 a1 a5 a8)) && (false || ((!a0) || (ex1 a0 a4 a7)))) && (true || ((!a1) || (ex1 a1 a5 a8)))) && (false || ((!a2) || (ex1 a2 a10 a13)))) && (true || ((!a1) || (ex1 a0 a1 a2)))) && (false || ((!a5) || (ex1 a3 a4 a5)))) && (false || ((!a8) || (ex1 a6 a7 a8))))) || ((((((((a2 && (ex2 a0 a1 a2)) && (ex2 a2 a10 a13)) && (false || ((!a0) || (ex1 a0 a4 a7)))) && (false || ((!a1) || (ex1 a1 a5 a8)))) && (true || ((!a2) || (ex1 a2 a10 a13)))) && (true || ((!a2) || (ex1 a0 a1 a2)))) && (false || ((!a10) || (ex1 a10 a11 a12)))) && (false || ((!a13) || (ex1 a13 a14 a15))))) then 1#8 else 0#8) + ((bif ((((((((((a3 && (ex2 a3 a4 a5)) && (ex2 a3 a6 a9)) && (true || ((!a3) || (ex1 a3 a6 a9)))) && (false || ((!a4) || (ex1 a0 a4 a7)))) && (false || ((!a5) || (ex1 a1 a5 a8)))) && (true || ((!a3) || (ex1 a3 a4 a5)))) && (false || ((!a6) || (ex1 a6 a7 a8)))) && (false || ((!a9) || (ex1 a9 a12 a15)))) || ((((((((a4 && (ex2 a3 a4 a5)) && (ex2 a0 a4 a7)) && (false || ((!a3) || (ex1 a3 a6 a9)))) && (true || ((!a4) || (ex1 a0 a4 a7)))) && (false || ((!a5) || (ex1 a1 a5 a8)))) && (false || ((!a0) || (ex1 a0 a1 a2)))) && (true || ((!a4) || (ex1 a3 a4 a5)))) && (false || ((!a7) || (ex1 a6 a7 a8))))) || ((((((((a5 && (ex2 a3 a4 a5)) && (ex2 a1 a5 a8)) && (false || ((!a3) || (ex1 a3 a6 a9)))) && (false || ((!a4) || (ex1 a0 a4 a7)))) && (true || ((!a5) || (ex1 a1 a5 a8)))) && (false || ((!a1) || (ex1 a0 a1 a2)))) && (true || ((!a5) || (ex1 a3 a4 a5)))) && (false || ((!a8) || (ex1 a6 a7 a8))))) then 1#8 else 0#8) + ((bif ((((((((((a6 && (ex2 a6 a7 a8)) && (ex2 a3 a6 a9)) && (true || ((!a6) || (ex1 a3 a6 a9)))) && (false || ((!a7) || (ex1 a0 a4 a7)))) && (false || ((!a8) || (ex1 a1 a5 a8)))) && (false || ((!a3) || (ex1 a3 a4 a5)))) && (true || ((!a6) || (ex1 a6 a7 a8)))) && (false || ((!a9) || (ex1 a9 a12 a15)))) || ((((((((a7 && (ex2 a6 a7 a8)) && (ex2 a0 a4 a7)) && (false || ((!a6) || (ex1 a3 a6 a9)))) && (true || ((!a7) || (ex1 a0 a4 a7)))) && (false || ((!a8) || (ex1 a1 a5 a8)))) && (false || ((!a0) || (ex1 a0 a1 a2)))) && (false || ((!a4) || (ex1 a3 a4 a5)))) && (true || ((!a7) || (ex1 a6 a7 a8))))) || ((((((((a8 && (ex2 a6 a7 a8)) && (ex2 a1 a5 a8)) && (false || ((!a6) || (ex1 a3 a6 a9)))) && (false || ((!a7) || (ex1 a0 a4 a7)))) && (true || ((!a8) || (ex1 a1 a5 a8)))) && (false || ((!a1) || (ex1 a0 a1 a2)))) && (false || ((!a5) || (ex1 a3 a4 a5)))) && (true || ((!a8) || (ex1 a6 a7 a8))))) then 1#8 else 0#8) + ((bif ((((((((((a3 && (ex2 a3 a6 a9)) && (ex2 a3 a4 a5)) && (true || ((!a3) || (ex1 a3 a4 a5)))) && (false || ((!a6) || (ex1 a6 a7 a8)))) && (false || ((!a9) || (ex1 a9 a12 a15)))) && (true || ((!a3) || (ex1 a3 a6 a9)))) && (false || ((!a4) || (ex1 a0 a4 a7)))) && (false || ((!a5) || (ex1 a1 a5 a8)))) || ((((((((a6 && (ex2 a3 a6 a9)) && (ex2 a6 a7 a8)) && (false || ((!a3) || (ex1 a3 a4 a5)))) && (true || ((!a6) || (ex1 a6 a7 a8)))) && (false || ((!a9) || (ex1 a9 a12 a15)))) && (true || ((!a6) || (ex1 a3 a6 a9)))) && (false || ((!a7) || (ex1 a0 a4 a7)))) && (false || ((!a8) || (ex1 a1 a5 a8))))) || ((((((((a9 && (ex2 a3 a6 a9)) && (ex2 a9 a12 a15)) && (false || ((!a3) || (ex1 a3 a4 a5)))) && (false || ((!a6) || (ex1 a6 a7 a8)))) && (true || ((!a9) || (ex1 a9 a12 a15)))) && (true || ((!a9) || (ex1 a3 a6 a9)))) && (false || ((!a12) || (ex1 a10 a11 a12)))) && (false || ((!a15) || (ex1 a13 a14 a15))))) then 1#8 else 0#8) + ((bif ((((((((((a0 && (ex2 a0 a4 a7)) && (ex2 a0 a1 a2)) && (true || ((!a0) || (ex1 a0 a1 a2)))) && (false || ((!a4) || (ex1 a3 a4 a5)))) && (false || ((!a7) || (ex1 a6 a7 a8)))) && (true || ((!a0) || (ex1 a0 a4 a7)))) && (false || ((!a1) || (ex1 a1 a5 a8)))) && (false || ((!a2) || (ex1 a2 a10 a13)))) || ((((((((a4 && (ex2 a0 a4 a7)) && (ex2 a3 a4 a5)) && (false || ((!a0) || (ex1 a0 a1 a2)))) && (true || ((!a4) || (ex1 a3 a4 a5)))) && (false || ((!a7) || (ex1 a6 a7 a8)))) && (false || ((!a3) || (ex1 a3 a6 a9)))) && (true || ((!a4) || (ex1 a0 a4 a7)))) && (false || ((!a5) || (ex1 a1 a5 a8))))) || ((((((((a7 && (ex2 a0 a4 a7)) && (ex2 a6 a7 a8)) && (false || ((!a0) || (ex1 a0 a1 a2)))) && (false || ((!a4) || (ex1 a3 a4 a5)))) && (true || ((!a7) || (ex1 a6 a7 a8)))) && (false || ((!a6) || (ex1 a3 a6 a9)))) && (true || ((!a7) || (ex1 a0 a4 a7)))) && (false || ((!a8) || (ex1 a1 a5 a8))))) then 1#8 else 0#8) + ((bif ((((((((((a1 && (ex2 a1 a5 a8)) && (ex2 a0 a1 a2)) && (true || ((!a1) || (ex1 a0 a1 a2)))) && (false || ((!a5) || (ex1 a3 a4 a5)))) && (false || ((!a8) || (ex1 a6 a7 a8)))) && (false || ((!a0) || (ex1 a0 a4 a7)))) && (true || ((!a1) || (ex1 a1 a5 a8)))) && (false || ((!a2) || (ex1 a2 a10 a13)))) || ((((((((a5 && (ex2 a1 a5 a8)) && (ex2 a3 a4 a5)) && (false || ((!a1) || (ex1 a0 a1 a2)))) && (true || ((!a5) || (ex1 a3 a4 a5)))) && (false || ((!a8) || (ex1 a6 a7 a8)))) && (false || ((!a3) || (ex1 a3 a6 a9)))) && (false || ((!a4) || (ex1 a0 a4 a7)))) && (true || ((!a5) || (ex1 a1 a5 a8))))) || ((((((((a8 && (ex2 a1 a5 a8)) && (ex2 a6 a7 a8)) && (false || ((!a1) || (ex1 a0 a1 a2)))) && (false || ((!a5) || (ex1 a3 a4 a5)))) && (true || ((!a8) || (ex1 a6 a7 a8)))) && (false || ((!a6) || (ex1 a3 a6 a9)))) && (false || ((!a7) || (ex1 a0 a4 a7)))) && (true || ((!a8) || (ex1 a1 a5 a8))))) then 1#8 else 0#8) + ((bif ((((((((((a10 && (ex2 a10 a11 a12)) && (ex2 a2 a10 a13)) && (true || ((!a10) || (ex1 a2 a10 a13)))) && (false || ((!a11) || (ex1 a11 a14 a16)))) && (false || ((!a12) || (ex1 a9 a12 a15)))) && (false || ((!a2) || (ex1 a0 a1 a2)))) && (true || ((!a10) || (ex1 a10 a11 a12)))) && (false || ((!a13) || (ex1 a13 a14 a15)))) || ((((((((a11 && (ex2 a10 a11 a12)) && (ex2 a11 a14 a16)) && (false || ((!a10) || (ex1 a2 a10 a13)))) && (true || ((!a11) || (ex1 a11 a14 a16)))) && (false || ((!a12) || (ex1 a9 a12 a15)))) && (true || ((!a11) || (ex1 a10 a11 a12)))) && (false || ((!a14) || (ex1 a13 a14 a15)))) && (false || ((!a16) || ew1)))) || ((((((((a12 && (ex2 a10 a11 a12)) && (ex2 a9 a12 a15)) && (false || ((!a10) || (ex1 a2 a10 a13)))) && (false || ((!a11) || (ex1 a11 a14 a16)))) && (true || ((!a12) || (ex1 a9 a12 a15)))) && (false || ((!a9) || (ex1 a3 a6 a9)))) && (true || ((!a12) || (ex1 a10 a11 a12)))) && (false || ((!a15) || (ex1 a13 a14 a15))))) then 1#8 else 0#8) + ((bif ((((((((((a13 && (ex2 a13 a14 a15)) && (ex2 a2 a10 a13)) && (true || ((!a13) || (ex1 a2 a10 a13)))) && (false || ((!a14) || (ex1 a11 a14 a16)))) && (false || ((!a15) || (ex1 a9 a12 a15)))) && (false || ((!a2) || (ex1 a0 a1 a2)))) && (false || ((!a10) || (ex1 a10 a11 a12)))) && (true || ((!a13) || (ex1 a13 a14 a15)))) || ((((((((a14 && (ex2 a13 a14 a15)) && (ex2 a11 a14 a16)) && (false || ((!a13) || (ex1 a2 a10 a13)))) && (true || ((!a14) || (ex1 a11 a14 a16)))) && (false || ((!a15) || (ex1 a9 a12 a15)))) && (false || ((!a11) || (ex1 a10 a11 a12)))) && (true || ((!a14) || (ex1 a13 a14 a15)))) && (false || ((!a16) || ew1)))) || ((((((((a15 && (ex2 a13 a14 a15)) && (ex2 a9 a12 a15)) && (false || ((!a13) || (ex1 a2 a10 a13)))) && (false || ((!a14) || (ex1 a11 a14 a16)))) && (true || ((!a15) || (ex1 a9 a12 a15)))) && (false || ((!a9) || (ex1 a3 a6 a9)))) && (false || ((!a12) || (ex1 a10 a11 a12)))) && (true || ((!a15) || (ex1 a13 a14 a15))))) then 1#8 else 0#8) + ((bif ((((((((((a2 && (ex2 a2 a10 a13)) && (ex2 a0 a1 a2)) && (true || ((!a2) || (ex1 a0 a1 a2)))) && (false || ((!a10) || (ex1 a10 a11 a12)))) && (false || ((!a13) || (ex1 a13 a14 a15)))) && (false || ((!a0) || (ex1 a0 a4 a7)))) && (false || ((!a1) || (ex1 a1 a5 a8)))) && (true || ((!a2) || (ex1 a2 a10 a13)))) || ((((((((a10 && (ex2 a2 a10 a13)) && (ex2 a10 a11 a12)) && (false || ((!a2) || (ex1 a0 a1 a2)))) && (true || ((!a10) || (ex1 a10 a11 a12)))) && (false || ((!a13) || (ex1 a13 a14 a15)))) && (true || ((!a10) || (ex1 a2 a10 a13)))) && (false || ((!a11) || (ex1 a11 a14 a16)))) && (false || ((!a12) || (ex1 a9 a12 a15))))) || ((((((((a13 && (ex2 a2 a10 a13)) && (ex2 a13 a14 a15)) && (false || ((!a2) || (ex1 a0 a1 a2)))) && (false || ((!a10) || (ex1 a10 a11 a12)))) && (true || ((!a13) || (ex1 a13 a14 a15)))) && (true || ((!a13) || (ex1 a2 a10 a13)))) && (false || ((!a14) || (ex1 a11 a14 a16)))) && (false || ((!a15) || (ex1 a9 a12 a15))))) then 1#8 else 0#8) + ((bif ((((((((((a11 && (ex2 a11 a14 a16)) && (ex2 a10 a11 a12)) && (true || ((!a11) || (ex1 a10 a11 a12)))) && (false || ((!a14) || (ex1 a13 a14 a15)))) && (false || ((!a16) || ew1))) && (false || ((!a10) || (ex1 a2 a10 a13)))) && (true || ((!a11) || (ex1 a11 a14 a16)))) && (false || ((!a12) || (ex1 a9 a12 a15)))) || ((((((((a14 && (ex2 a11 a14 a16)) && (ex2 a13 a14 a15)) && (false || ((!a11) || (ex1 a10 a11 a12)))) && (true || ((!a14) || (ex1 a13 a14 a15)))) && (false || ((!a16) || ew1))) && (false || ((!a13) || (ex1 a2 a10 a13)))) && (true || ((!a14) || (ex1 a11 a14 a16)))) && (false || ((!a15) || (ex1 a9 a12 a15))))) || ((((((((a16 && (ex2 a11 a14 a16)) && ew2) && (false || ((!a11) || (ex1 a10 a11 a12)))) && (false || ((!a14) || (ex1 a13 a14 a15)))) && (true || ((!a16) || ew1))) && nw0) && nw1) && nw2)) then 1#8 else 0#8) + ((bif ((((((((((a9 && (ex2 a9 a12 a15)) && (ex2 a3 a6 a9)) && (true || ((!a9) || (ex1 a3 a6 a9)))) && (false || ((!a12) || (ex1 a10 a11 a12)))) && (false || ((!a15) || (ex1 a13 a14 a15)))) && (false || ((!a3) || (ex1 a3 a4 a5)))) && (false || ((!a6) || (ex1 a6 a7 a8)))) && (true || ((!a9) || (ex1 a9 a12 a15)))) || ((((((((a12 && (ex2 a9 a12 a15)) && (ex2 a10 a11 a12)) && (false || ((!a9) || (ex1 a3 a6 a9)))) && (true || ((!a12) || (ex1 a10 a11 a12)))) && (false || ((!a15) || (ex1 a13 a14 a15)))) && (false || ((!a10) || (ex1 a2 a10 a13)))) && (false || ((!a11) || (ex1 a11 a14 a16)))) && (true || ((!a12) || (ex1 a9 a12 a15))))) || ((((((((a15 && (ex2 a9 a12 a15)) && (ex2 a13 a14 a15)) && (false || ((!a9) || (ex1 a3 a6 a9)))) && (false || ((!a12) || (ex1 a10 a11 a12)))) && (true || ((!a15) || (ex1 a13 a14 a15)))) && (false || ((!a13) || (ex1 a2 a10 a13)))) && (false || ((!a14) || (ex1 a11 a14 a16)))) && (true || ((!a15) || (ex1 a9 a12 a15))))) then 1#8 else 0#8) + 0#8)))))))))))

/-- group sum `sQ3k` of one copy, in local atoms -/
def sQ3k (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2 : Bool) : BitVec 8 :=
  ((bif ((((((((((b0 && (ex2 b0 b1 b2)) && (ex2 b0 b4 b7)) && (true || ((!b0) || (ex1 b0 b4 b7)))) && (false || ((!b1) || (ex1 b1 b5 b8)))) && (false || ((!b2) || (ex1 b2 b10 b13)))) && (true || ((!b0) || (ex1 b0 b1 b2)))) && (false || ((!b4) || (ex1 b3 b4 b5)))) && (false || ((!b7) || (ex1 b6 b7 b8)))) || ((((((((b1 && (ex2 b0 b1 b2)) && (ex2 b1 b5 b8)) && (false || ((!b0) || (ex1 b0 b4 b7)))) && (true || ((!b1) || (ex1 b1 b5 b8)))) && (false || ((!b2) || (ex1 b2 b10 b13)))) && (true || ((!b1) || (ex1 b0 b1 b2)))) && (false || ((!b5) || (ex1 b3 b4 b5)))) && (false || ((!b8) || (ex1 b6 b7 b8))))) || ((((((((b2 && (ex2 b0 b1 b2)) && (ex2 b2 b10 b13)) && (false || ((!b0) || (ex1 b0 b4 b7)))) && (false || ((!b1) || (ex1 b1 b5 b8)))) && (true || ((!b2) || (ex1 b2 b10 b13)))) && (true || ((!b2) || (ex1 b0 b1 b2)))) && (false || ((!b10) || (ex1 b10 b11 b12)))) && (false || ((!b13) || (ex1 b13 b14 b15))))) then 1#8 else 0#8) + ((bif ((((((((((b3 && (ex2 b3 b4 b5)) && (ex2 b3 b6 b9)) && (true || ((!b3) || (ex1 b3 b6 b9)))) && (false || ((!b4) || (ex1 b0 b4 b7)))) && (false || ((!b5) || (ex1 b1 b5 b8)))) && (true || ((!b3) || (ex1 b3 b4 b5)))) && (false || ((!b6) || (ex1 b6 b7 b8)))) && (false || ((!b9) || (ex1 b9 b12 b15)))) || ((((((((b4 && (ex2 b3 b4 b5)) && (ex2 b0 b4 b7)) && (false || ((!b3) || (ex1 b3 b6 b9)))) && (true || ((!b4) || (ex1 b0 b4 b7)))) && (false || ((!b5) || (ex1 b1 b5 b8)))) && (false || ((!b0) || (ex1 b0 b1 b2)))) && (true || ((!b4) || (ex1 b3 b4 b5)))) && (false || ((!b7) || (ex1 b6 b7 b8))))) || ((((((((b5 && (ex2 b3 b4 b5)) && (ex2 b1 b5 b8)) && (false || ((!b3) || (ex1 b3 b6 b9)))) && (false || ((!b4) || (ex1 b0 b4 b7)))) && (true || ((!b5) || (ex1 b1 b5 b8)))) && (false || ((!b1) || (ex1 b0 b1 b2)))) && (true || ((!b5) || (ex1 b3 b4 b5)))) && (false || ((!b8) || (ex1 b6 b7 b8))))) then 1#8 else 0#8) + ((bif ((((((((((b6 && (ex2 b6 b7 b8)) && (ex2 b3 b6 b9)) && (true || ((!b6) || (ex1 b3 b6 b9)))) && (false || ((!b7) || (ex1 b0 b4 b7)))) && (false || ((!b8) || (ex1 b1 b5 b8)))) && (false || ((!b3) || (ex1 b3 b4 b5)))) && (true || ((!b6) || (ex1 b6 b7 b8)))) && (false || ((!b9) || (ex1 b9 b12 b15)))) || ((((((((b7 && (ex2 b6 b7 b8)) && (ex2 b0 b4 b7)) && (false || ((!b6) || (ex1 b3 b6 b9)))) && (true || ((!b7) || (ex1 b0 b4 b7)))) && (false || ((!b8) || (ex1 b1 b5 b8)))) && (false || ((!b0) || (ex1 b0 b1 b2)))) && (false || ((!b4) || (ex1 b3 b4 b5)))) && (true || ((!b7) || (ex1 b6 b7 b8))))) || ((((((((b8 && (ex2 b6 b7 b8)) && (ex2 b1 b5 b8)) && (false || ((!b6) || (ex1 b3 b6 b9)))) && (false || ((!b7) || (ex1 b0 b4 b7)))) && (true || ((!b8) || (ex1 b1 b5 b8)))) && (false || ((!b1) || (ex1 b0 b1 b2)))) && (false || ((!b5) || (ex1 b3 b4 b5)))) && (true || ((!b8) || (ex1 b6 b7 b8))))) then 1#8 else 0#8) + ((bif ((((((((((b3 && (ex2 b3 b6 b9)) && (ex2 b3 b4 b5)) && (true || ((!b3) || (ex1 b3 b4 b5)))) && (false || ((!b6) || (ex1 b6 b7 b8)))) && (false || ((!b9) || (ex1 b9 b12 b15)))) && (true || ((!b3) || (ex1 b3 b6 b9)))) && (false || ((!b4) || (ex1 b0 b4 b7)))) && (false || ((!b5) || (ex1 b1 b5 b8)))) || ((((((((b6 && (ex2 b3 b6 b9)) && (ex2 b6 b7 b8)) && (false || ((!b3) || (ex1 b3 b4 b5)))) && (true || ((!b6) || (ex1 b6 b7 b8)))) && (false || ((!b9) || (ex1 b9 b12 b15)))) && (true || ((!b6) || (ex1 b3 b6 b9)))) && (false || ((!b7) || (ex1 b0 b4 b7)))) && (false || ((!b8) || (ex1 b1 b5 b8))))) || ((((((((b9 && (ex2 b3 b6 b9)) && (ex2 b9 b12 b15)) && (false || ((!b3) || (ex1 b3 b4 b5)))) && (false || ((!b6) || (ex1 b6 b7 b8)))) && (true || ((!b9) || (ex1 b9 b12 b15)))) && (true || ((!b9) || (ex1 b3 b6 b9)))) && (false || ((!b12) || (ex1 b10 b11 b12)))) && (false || ((!b15) || (ex1 b13 b14 b15))))) then 1#8 else 0#8) + ((bif ((((((((((b0 && (ex2 b0 b4 b7)) && (ex2 b0 b1 b2)) && (true || ((!b0) || (ex1 b0 b1 b2)))) && (false || ((!b4) || (ex1 b3 b4 b5)))) && (false || ((!b7) || (ex1 b6 b7 b8)))) && (true || ((!b0) || (ex1 b0 b4 b7)))) && (false || ((!b1) || (ex1 b1 b5 b8)))) && (false || ((!b2) || (ex1 b2 b10 b13)))) || ((((((((b4 && (ex2 b0 b4 b7)) && (ex2 b3 b4 b5)) && (false || ((!b0) || (ex1 b0 b1 b2)))) && (true || ((!b4) || (ex1 b3 b4 b5)))) && (false || ((!b7) || (ex1 b6 b7 b8)))) && (false || ((!b3) || (ex1 b3 b6 b9)))) && (true || ((!b4) || (ex1 b0 b4 b7)))) && (false || ((!b5) || (ex1 b1 b5 b8))))) || ((((((((b7 && (ex2 b0 b4 b7)) && (ex2 b6 b7 b8)) && (false || ((!b0) || (ex1 b0 b1 b2)))) && (false || ((!b4) || (ex1 b3 b4 b5)))) && (true || ((!b7) || (ex1 b6 b7 b8)))) && (false || ((!b6) || (ex1 b3 b6 b9)))) && (true || ((!b7) || (ex1 b0 b4 b7)))) && (false || ((!b8) || (ex1 b1 b5 b8))))) then 1#8 else 0#8) + ((bif ((((((((((b1 && (ex2 b1 b5 b8)) && (ex2 b0 b1 b2)) && (true || ((!b1) || (ex1 b0 b1 b2)))) && (false || ((!b5) || (ex1 b3 b4 b5)))) && (false || ((!b8) || (ex1 b6 b7 b8)))) && (false || ((!b0) || (ex1 b0 b4 b7)))) && (true || ((!b1) || (ex1 b1 b5 b8)))) && (false || ((!b2) || (ex1 b2 b10 b13)))) || ((((((((b5 && (ex2 b1 b5 b8)) && (ex2 b3 b4 b5)) && (false || ((!b1) || (ex1 b0 b1 b2)))) && (true || ((!b5) || (ex1 b3 b4 b5)))) && (false || ((!b8) || (ex1 b6 b7 b8)))) && (false || ((!b3) || (ex1 b3 b6 b9)))) && (false || ((!b4) || (ex1 b0 b4 b7)))) && (true || ((!b5) || (ex1 b1 b5 b8))))) || ((((((((b8 && (ex2 b1 b5 b8)) && (ex2 b6 b7 b8)) && (false || ((!b1) || (ex1 b0 b1 b2)))) && (false || ((!b5) || (ex1 b3 b4 b5)))) && (true || ((!b8) || (ex1 b6 b7 b8)))) && (false || ((!b6) || (ex1 b3 b6 b9)))) && (false || ((!b7) || (ex1 b0 b4 b7)))) && (true || ((!b8) || (ex1 b1 b5 b8))))) then 1#8 else 0#8) + ((bif ((((((((((b10 && (ex2 b10 b11 b12)) && (ex2 b2 b10 b13)) && (true || ((!b10) || (ex1 b2 b10 b13)))) && (false || ((!b11) || (ex1 b11 b14 b16)))) && (false || ((!b12) || (ex1 b9 b12 b15)))) && (false || ((!b2) || (ex1 b0 b1 b2)))) && (true || ((!b10) || (ex1 b10 b11 b12)))) && (false || ((!b13) || (ex1 b13 b14 b15)))) || ((((((((b11 && (ex2 b10 b11 b12)) && (ex2 b11 b14 b16)) && (false || ((!b10) || (ex1 b2 b10 b13)))) && (true || ((!b11) || (ex1 b11 b14 b16)))) && (false || ((!b12) || (ex1 b9 b12 b15)))) && (true || ((!b11) || (ex1 b10 b11 b12)))) && (false || ((!b14) || (ex1 b13 b14 b15)))) && (false || ((!b16) || ek1)))) || ((((((((b12 && (ex2 b10 b11 b12)) && (ex2 b9 b12 b15)) && (false || ((!b10) || (ex1 b2 b10 b13)))) && (false || ((!b11) || (ex1 b11 b14 b16)))) && (true || ((!b12) || (ex1 b9 b12 b15)))) && (false || ((!b9) || (ex1 b3 b6 b9)))) && (true || ((!b12) || (ex1 b10 b11 b12)))) && (false || ((!b15) || (ex1 b13 b14 b15))))) then 1#8 else 0#8) + ((bif ((((((((((b13 && (ex2 b13 b14 b15)) && (ex2 b2 b10 b13)) && (true || ((!b13) || (ex1 b2 b10 b13)))) && (false || ((!b14) || (ex1 b11 b14 b16)))) && (false || ((!b15) || (ex1 b9 b12 b15)))) && (false || ((!b2) || (ex1 b0 b1 b2)))) && (false || ((!b10) || (ex1 b10 b11 b12)))) && (true || ((!b13) || (ex1 b13 b14 b15)))) || ((((((((b14 && (ex2 b13 b14 b15)) && (ex2 b11 b14 b16)) && (false || ((!b13) || (ex1 b2 b10 b13)))) && (true || ((!b14) || (ex1 b11 b14 b16)))) && (false || ((!b15) || (ex1 b9 b12 b15)))) && (false || ((!b11) || (ex1 b10 b11 b12)))) && (true || ((!b14) || (ex1 b13 b14 b15)))) && (false || ((!b16) || ek1)))) || ((((((((b15 && (ex2 b13 b14 b15)) && (ex2 b9 b12 b15)) && (false || ((!b13) || (ex1 b2 b10 b13)))) && (false || ((!b14) || (ex1 b11 b14 b16)))) && (true || ((!b15) || (ex1 b9 b12 b15)))) && (false || ((!b9) || (ex1 b3 b6 b9)))) && (false || ((!b12) || (ex1 b10 b11 b12)))) && (true || ((!b15) || (ex1 b13 b14 b15))))) then 1#8 else 0#8) + ((bif ((((((((((b2 && (ex2 b2 b10 b13)) && (ex2 b0 b1 b2)) && (true || ((!b2) || (ex1 b0 b1 b2)))) && (false || ((!b10) || (ex1 b10 b11 b12)))) && (false || ((!b13) || (ex1 b13 b14 b15)))) && (false || ((!b0) || (ex1 b0 b4 b7)))) && (false || ((!b1) || (ex1 b1 b5 b8)))) && (true || ((!b2) || (ex1 b2 b10 b13)))) || ((((((((b10 && (ex2 b2 b10 b13)) && (ex2 b10 b11 b12)) && (false || ((!b2) || (ex1 b0 b1 b2)))) && (true || ((!b10) || (ex1 b10 b11 b12)))) && (false || ((!b13) || (ex1 b13 b14 b15)))) && (true || ((!b10) || (ex1 b2 b10 b13)))) && (false || ((!b11) || (ex1 b11 b14 b16)))) && (false || ((!b12) || (ex1 b9 b12 b15))))) || ((((((((b13 && (ex2 b2 b10 b13)) && (ex2 b13 b14 b15)) && (false || ((!b2) || (ex1 b0 b1 b2)))) && (false || ((!b10) || (ex1 b10 b11 b12)))) && (true || ((!b13) || (ex1 b13 b14 b15)))) && (true || ((!b13) || (ex1 b2 b10 b13)))) && (false || ((!b14) || (ex1 b11 b14 b16)))) && (false || ((!b15) || (ex1 b9 b12 b15))))) then 1#8 else 0#8) + ((bif ((((((((((b11 && (ex2 b11 b14 b16)) && (ex2 b10 b11 b12)) && (true || ((!b11) || (ex1 b10 b11 b12)))) && (false || ((!b14) || (ex1 b13 b14 b15)))) && (false || ((!b16) || ek1))) && (false || ((!b10) || (ex1 b2 b10 b13)))) && (true || ((!b11) || (ex1 b11 b14 b16)))) && (false || ((!b12) || (ex1 b9 b12 b15)))) || ((((((((b14 && (ex2 b11 b14 b16)) && (ex2 b13 b14 b15)) && (false || ((!b11) || (ex1 b10 b11 b12)))) && (true || ((!b14) || (ex1 b13 b14 b15)))) && (false || ((!b16) || ek1))) && (false || ((!b13) || (ex1 b2 b10 b13)))) && (true || ((!b14) || (ex1 b11 b14 b16)))) && (false || ((!b15) || (ex1 b9 b12 b15))))) || ((((((((b16 && (ex2 b11 b14 b16)) && ek2) && (false || ((!b11) || (ex1 b10 b11 b12)))) && (false || ((!b14) || (ex1 b13 b14 b15)))) && (true || ((!b16) || ek1))) && nk0) && nk1) && nk2)) then 1#8 else 0#8) + ((bif ((((((((((b9 && (ex2 b9 b12 b15)) && (ex2 b3 b6 b9)) && (true || ((!b9) || (ex1 b3 b6 b9)))) && (false || ((!b12) || (ex1 b10 b11 b12)))) && (false || ((!b15) || (ex1 b13 b14 b15)))) && (false || ((!b3) || (ex1 b3 b4 b5)))) && (false || ((!b6) || (ex1 b6 b7 b8)))) && (true || ((!b9) || (ex1 b9 b12 b15)))) || ((((((((b12 && (ex2 b9 b12 b15)) && (ex2 b10 b11 b12)) && (false || ((!b9) || (ex1 b3 b6 b9)))) && (true || ((!b12) || (ex1 b10 b11 b12)))) && (false || ((!b15) || (ex1 b13 b14 b15)))) && (false || ((!b10) || (ex1 b2 b10 b13)))) && (false || ((!b11) || (ex1 b11 b14 b16)))) && (true || ((!b12) || (ex1 b9 b12 b15))))) || ((((((((b15 && (ex2 b9 b12 b15)) && (ex2 b13 b14 b15)) && (false || ((!b9) || (ex1 b3 b6 b9)))) && (false || ((!b12) || (ex1 b10 b11 b12)))) && (true || ((!b15) || (ex1 b13 b14 b15)))) && (false || ((!b13) || (ex1 b2 b10 b13)))) && (false || ((!b14) || (ex1 b11 b14 b16)))) && (true || ((!b15) || (ex1 b9 b12 b15))))) then 1#8 else 0#8) + 0#8)))))))))))

abbrev profPW (a b c d : BitVec 8) : Prop :=
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 4#8) ∨
    (a = 2#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 0#8)

abbrev profNW (a b c d : BitVec 8) : Prop :=
    (a = 0#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 0#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 2#8) ∨
    (a = 0#8 ∧ b = 0#8 ∧ c = 5#8 ∧ d = 0#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 4#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 0#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 0#8) ∨
    (a = 0#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 0#8 ∧ d = 0#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 1#8 ∧ d = 0#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 4#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 0#8)

abbrev profPK (a b c d : BitVec 8) : Prop :=
    (a = 0#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 4#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 0#8)

abbrev profNK (a b c d : BitVec 8) : Prop :=
    (a = 0#8 ∧ b = 0#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 0#8 ∧ b = 0#8 ∧ c = 0#8 ∧ d = 5#8) ∨
    (a = 0#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 2#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 0#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 1#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 0#8 ∧ b = 1#8 ∧ c = 0#8 ∧ d = 4#8) ∨
    (a = 0#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 0#8 ∧ d = 2#8) ∨
    (a = 1#8 ∧ b = 0#8 ∧ c = 4#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 0#8 ∧ c = 0#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 0#8 ∧ c = 2#8 ∧ d = 0#8) ∨
    (a = 2#8 ∧ b = 2#8 ∧ c = 0#8 ∧ d = 0#8)

theorem remF0 : ∀ x y : Fin 34, cls 0 x y = true → ∀ i : Fin 51, inE 0 i = false →
    rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem pairs0 : ∀ x y : Fin 34, cls 0 x y = true →
    (x = 0 ∧ y = 10) ∨ (x = 1 ∧ y = 5) ∨ (x = 1 ∧ y = 6) ∨ (x = 1 ∧ y = 9) ∨ (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 5) ∨ (x = 2 ∧ y = 6) ∨ (x = 3 ∧ y = 4) ∨ (x = 3 ∧ y = 5) ∨ (x = 3 ∧ y = 6) ∨ (x = 4 ∧ y = 2) ∨ (x = 4 ∧ y = 3) ∨ (x = 4 ∧ y = 11) ∨ (x = 5 ∧ y = 1) ∨ (x = 5 ∧ y = 2) ∨ (x = 5 ∧ y = 3) ∨ (x = 6 ∧ y = 1) ∨ (x = 6 ∧ y = 2) ∨ (x = 6 ∧ y = 3) ∨ (x = 7 ∧ y = 9) ∨ (x = 7 ∧ y = 10) ∨ (x = 7 ∧ y = 11) ∨ (x = 8 ∧ y = 9) ∨ (x = 8 ∧ y = 10) ∨ (x = 8 ∧ y = 11) ∨ (x = 9 ∧ y = 1) ∨ (x = 9 ∧ y = 7) ∨ (x = 9 ∧ y = 8) ∨ (x = 10 ∧ y = 0) ∨ (x = 10 ∧ y = 7) ∨ (x = 10 ∧ y = 8) ∨ (x = 11 ∧ y = 4) ∨ (x = 11 ∧ y = 7) ∨ (x = 11 ∧ y = 8) := by
  decide +kernel

theorem disj10 : ∀ i : Fin 51, inE 1 i = true → inE 0 i = false := by
  decide +kernel

theorem disj20 : ∀ i : Fin 51, inE 2 i = true → inE 0 i = false := by
  decide +kernel

theorem remF1 : ∀ x y : Fin 34, cls 1 x y = true → ∀ i : Fin 51, inE 1 i = false →
    rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem pairs1 : ∀ x y : Fin 34, cls 1 x y = true →
    (x = 0 ∧ y = 21) ∨ (x = 12 ∧ y = 16) ∨ (x = 12 ∧ y = 17) ∨ (x = 12 ∧ y = 20) ∨ (x = 13 ∧ y = 15) ∨ (x = 13 ∧ y = 16) ∨ (x = 13 ∧ y = 17) ∨ (x = 14 ∧ y = 15) ∨ (x = 14 ∧ y = 16) ∨ (x = 14 ∧ y = 17) ∨ (x = 15 ∧ y = 13) ∨ (x = 15 ∧ y = 14) ∨ (x = 15 ∧ y = 22) ∨ (x = 16 ∧ y = 12) ∨ (x = 16 ∧ y = 13) ∨ (x = 16 ∧ y = 14) ∨ (x = 17 ∧ y = 12) ∨ (x = 17 ∧ y = 13) ∨ (x = 17 ∧ y = 14) ∨ (x = 18 ∧ y = 20) ∨ (x = 18 ∧ y = 21) ∨ (x = 18 ∧ y = 22) ∨ (x = 19 ∧ y = 20) ∨ (x = 19 ∧ y = 21) ∨ (x = 19 ∧ y = 22) ∨ (x = 20 ∧ y = 12) ∨ (x = 20 ∧ y = 18) ∨ (x = 20 ∧ y = 19) ∨ (x = 21 ∧ y = 0) ∨ (x = 21 ∧ y = 18) ∨ (x = 21 ∧ y = 19) ∨ (x = 22 ∧ y = 15) ∨ (x = 22 ∧ y = 18) ∨ (x = 22 ∧ y = 19) := by
  decide +kernel

theorem disj01 : ∀ i : Fin 51, inE 0 i = true → inE 1 i = false := by
  decide +kernel

theorem disj21 : ∀ i : Fin 51, inE 2 i = true → inE 1 i = false := by
  decide +kernel

theorem remF2 : ∀ x y : Fin 34, cls 2 x y = true → ∀ i : Fin 51, inE 2 i = false →
    rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem pairs2 : ∀ x y : Fin 34, cls 2 x y = true →
    (x = 0 ∧ y = 32) ∨ (x = 23 ∧ y = 27) ∨ (x = 23 ∧ y = 28) ∨ (x = 23 ∧ y = 31) ∨ (x = 24 ∧ y = 26) ∨ (x = 24 ∧ y = 27) ∨ (x = 24 ∧ y = 28) ∨ (x = 25 ∧ y = 26) ∨ (x = 25 ∧ y = 27) ∨ (x = 25 ∧ y = 28) ∨ (x = 26 ∧ y = 24) ∨ (x = 26 ∧ y = 25) ∨ (x = 26 ∧ y = 33) ∨ (x = 27 ∧ y = 23) ∨ (x = 27 ∧ y = 24) ∨ (x = 27 ∧ y = 25) ∨ (x = 28 ∧ y = 23) ∨ (x = 28 ∧ y = 24) ∨ (x = 28 ∧ y = 25) ∨ (x = 29 ∧ y = 31) ∨ (x = 29 ∧ y = 32) ∨ (x = 29 ∧ y = 33) ∨ (x = 30 ∧ y = 31) ∨ (x = 30 ∧ y = 32) ∨ (x = 30 ∧ y = 33) ∨ (x = 31 ∧ y = 23) ∨ (x = 31 ∧ y = 29) ∨ (x = 31 ∧ y = 30) ∨ (x = 32 ∧ y = 0) ∨ (x = 32 ∧ y = 29) ∨ (x = 32 ∧ y = 30) ∨ (x = 33 ∧ y = 26) ∨ (x = 33 ∧ y = 29) ∨ (x = 33 ∧ y = 30) := by
  decide +kernel

theorem disj02 : ∀ i : Fin 51, inE 0 i = true → inE 2 i = false := by
  decide +kernel

theorem disj12 : ∀ i : Fin 51, inE 1 i = true → inE 2 i = false := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem sP2w_0 (w k : Fin 51 → Bool) :
    grp (p2b w) L0 = sP2w (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 48) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9) (k 10) (k 11) (k 12) (k 13) (k 14) (k 15) (k 48) (t1 w 0) (t2 w 0) (nbok w 0 10 0) (nbok w 0 10 1) (nbok w 0 10 2) (t1 k 0) (t2 k 0) (nbok k 0 10 0) (nbok k 0 10 1) (nbok k 0 10 2) := rfl

set_option maxHeartbeats 0 in
theorem sP2k_0 (w k : Fin 51 → Bool) :
    grp (p2b k) L0 = sP2k (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 48) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9) (k 10) (k 11) (k 12) (k 13) (k 14) (k 15) (k 48) (t1 w 0) (t2 w 0) (nbok w 0 10 0) (nbok w 0 10 1) (nbok w 0 10 2) (t1 k 0) (t2 k 0) (nbok k 0 10 0) (nbok k 0 10 1) (nbok k 0 10 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3w_0 (w k : Fin 51 → Bool) :
    grp (q3v w) L0 = sQ3w (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 48) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9) (k 10) (k 11) (k 12) (k 13) (k 14) (k 15) (k 48) (t1 w 0) (t2 w 0) (nbok w 0 10 0) (nbok w 0 10 1) (nbok w 0 10 2) (t1 k 0) (t2 k 0) (nbok k 0 10 0) (nbok k 0 10 1) (nbok k 0 10 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3k_0 (w k : Fin 51 → Bool) :
    grp (q3v k) L0 = sQ3k (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 48) (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9) (k 10) (k 11) (k 12) (k 13) (k 14) (k 15) (k 48) (t1 w 0) (t2 w 0) (nbok w 0 10 0) (nbok w 0 10 1) (nbok w 0 10 2) (t1 k 0) (t2 k 0) (nbok k 0 10 0) (nbok k 0 10 1) (nbok k 0 10 2) := rfl

set_option maxHeartbeats 0 in
theorem sP2w_1 (w k : Fin 51 → Bool) :
    grp (p2b w) L1 = sP2w (w 16) (w 17) (w 18) (w 19) (w 20) (w 21) (w 22) (w 23) (w 24) (w 25) (w 26) (w 27) (w 28) (w 29) (w 30) (w 31) (w 49) (k 16) (k 17) (k 18) (k 19) (k 20) (k 21) (k 22) (k 23) (k 24) (k 25) (k 26) (k 27) (k 28) (k 29) (k 30) (k 31) (k 49) (t1 w 0) (t2 w 0) (nbok w 0 21 0) (nbok w 0 21 1) (nbok w 0 21 2) (t1 k 0) (t2 k 0) (nbok k 0 21 0) (nbok k 0 21 1) (nbok k 0 21 2) := rfl

set_option maxHeartbeats 0 in
theorem sP2k_1 (w k : Fin 51 → Bool) :
    grp (p2b k) L1 = sP2k (w 16) (w 17) (w 18) (w 19) (w 20) (w 21) (w 22) (w 23) (w 24) (w 25) (w 26) (w 27) (w 28) (w 29) (w 30) (w 31) (w 49) (k 16) (k 17) (k 18) (k 19) (k 20) (k 21) (k 22) (k 23) (k 24) (k 25) (k 26) (k 27) (k 28) (k 29) (k 30) (k 31) (k 49) (t1 w 0) (t2 w 0) (nbok w 0 21 0) (nbok w 0 21 1) (nbok w 0 21 2) (t1 k 0) (t2 k 0) (nbok k 0 21 0) (nbok k 0 21 1) (nbok k 0 21 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3w_1 (w k : Fin 51 → Bool) :
    grp (q3v w) L1 = sQ3w (w 16) (w 17) (w 18) (w 19) (w 20) (w 21) (w 22) (w 23) (w 24) (w 25) (w 26) (w 27) (w 28) (w 29) (w 30) (w 31) (w 49) (k 16) (k 17) (k 18) (k 19) (k 20) (k 21) (k 22) (k 23) (k 24) (k 25) (k 26) (k 27) (k 28) (k 29) (k 30) (k 31) (k 49) (t1 w 0) (t2 w 0) (nbok w 0 21 0) (nbok w 0 21 1) (nbok w 0 21 2) (t1 k 0) (t2 k 0) (nbok k 0 21 0) (nbok k 0 21 1) (nbok k 0 21 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3k_1 (w k : Fin 51 → Bool) :
    grp (q3v k) L1 = sQ3k (w 16) (w 17) (w 18) (w 19) (w 20) (w 21) (w 22) (w 23) (w 24) (w 25) (w 26) (w 27) (w 28) (w 29) (w 30) (w 31) (w 49) (k 16) (k 17) (k 18) (k 19) (k 20) (k 21) (k 22) (k 23) (k 24) (k 25) (k 26) (k 27) (k 28) (k 29) (k 30) (k 31) (k 49) (t1 w 0) (t2 w 0) (nbok w 0 21 0) (nbok w 0 21 1) (nbok w 0 21 2) (t1 k 0) (t2 k 0) (nbok k 0 21 0) (nbok k 0 21 1) (nbok k 0 21 2) := rfl

set_option maxHeartbeats 0 in
theorem sP2w_2 (w k : Fin 51 → Bool) :
    grp (p2b w) L2 = sP2w (w 32) (w 33) (w 34) (w 35) (w 36) (w 37) (w 38) (w 39) (w 40) (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 50) (k 32) (k 33) (k 34) (k 35) (k 36) (k 37) (k 38) (k 39) (k 40) (k 41) (k 42) (k 43) (k 44) (k 45) (k 46) (k 47) (k 50) (t1 w 0) (t2 w 0) (nbok w 0 32 0) (nbok w 0 32 1) (nbok w 0 32 2) (t1 k 0) (t2 k 0) (nbok k 0 32 0) (nbok k 0 32 1) (nbok k 0 32 2) := rfl

set_option maxHeartbeats 0 in
theorem sP2k_2 (w k : Fin 51 → Bool) :
    grp (p2b k) L2 = sP2k (w 32) (w 33) (w 34) (w 35) (w 36) (w 37) (w 38) (w 39) (w 40) (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 50) (k 32) (k 33) (k 34) (k 35) (k 36) (k 37) (k 38) (k 39) (k 40) (k 41) (k 42) (k 43) (k 44) (k 45) (k 46) (k 47) (k 50) (t1 w 0) (t2 w 0) (nbok w 0 32 0) (nbok w 0 32 1) (nbok w 0 32 2) (t1 k 0) (t2 k 0) (nbok k 0 32 0) (nbok k 0 32 1) (nbok k 0 32 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3w_2 (w k : Fin 51 → Bool) :
    grp (q3v w) L2 = sQ3w (w 32) (w 33) (w 34) (w 35) (w 36) (w 37) (w 38) (w 39) (w 40) (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 50) (k 32) (k 33) (k 34) (k 35) (k 36) (k 37) (k 38) (k 39) (k 40) (k 41) (k 42) (k 43) (k 44) (k 45) (k 46) (k 47) (k 50) (t1 w 0) (t2 w 0) (nbok w 0 32 0) (nbok w 0 32 1) (nbok w 0 32 2) (t1 k 0) (t2 k 0) (nbok k 0 32 0) (nbok k 0 32 1) (nbok k 0 32 2) := rfl

set_option maxHeartbeats 0 in
theorem sQ3k_2 (w k : Fin 51 → Bool) :
    grp (q3v k) L2 = sQ3k (w 32) (w 33) (w 34) (w 35) (w 36) (w 37) (w 38) (w 39) (w 40) (w 41) (w 42) (w 43) (w 44) (w 45) (w 46) (w 47) (w 50) (k 32) (k 33) (k 34) (k 35) (k 36) (k 37) (k 38) (k 39) (k 40) (k 41) (k 42) (k 43) (k 44) (k 45) (k 46) (k 47) (k 50) (t1 w 0) (t2 w 0) (nbok w 0 32 0) (nbok w 0 32 1) (nbok w 0 32 2) (t1 k 0) (t2 k 0) (nbok k 0 32 0) (nbok k 0 32 1) (nbok k 0 32 2) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem plainAtomw :
    ∀ (a16 b16 : Bool),
    ((a16 && (!b16)) || ((!a16) && b16)) = true →
    a16 = true →
    ∀ (a0 b0 : Bool),
    ((a0 && (!b0)) || ((!a0) && b0)) = true →
    ∀ (a1 b1 : Bool),
    ((a1 && (!b1)) || ((!a1) && b1)) = true →
    ∀ (a2 b2 : Bool),
    ((a2 && (!b2)) || ((!a2) && b2)) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    ((a4 && (!b4)) || ((!a4) && b4)) = true →
    ∀ (a7 b7 : Bool),
    ((a7 && (!b7)) || ((!a7) && b7)) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    ((a5 && (!b5)) || ((!a5) && b5)) = true →
    ∀ (a8 b8 : Bool),
    ((a8 && (!b8)) || ((!a8) && b8)) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    ((a3 && (!b3)) || ((!a3) && b3)) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    ((a6 && (!b6)) || ((!a6) && b6)) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    ((a9 && (!b9)) || ((!a9) && b9)) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    ((a10 && (!b10)) || ((!a10) && b10)) = true →
    ∀ (a13 b13 : Bool),
    ((a13 && (!b13)) || ((!a13) && b13)) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    ((a12 && (!b12)) || ((!a12) && b12)) = true →
    ∀ (a15 b15 : Bool),
    ((a15 && (!b15)) || ((!a15) && b15)) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    ((a11 && (!b11)) || ((!a11) && b11)) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    ((a14 && (!b14)) || ((!a14) && b14)) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ((ex1 a11 a14 a16) = true ∧
    ∀ (ew1 : Bool),
      ew1 = false →
      ∀ (ew2 : Bool),
      ew2 = true →
      ∀ (nw0 : Bool),
      nw0 = true →
      ∀ (nw1 : Bool),
      nw1 = true →
      ∀ (nw2 : Bool),
      nw2 = true →
      ∀ (ek1 : Bool),
      ∀ (ek2 : Bool),
      ek2 = false →
      ∀ (nk0 : Bool),
      ∀ (nk1 : Bool),
      ∀ (nk2 : Bool),
      profPW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2)) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem plainw0 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 0 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : w 48 = true) :
    t1 w 10 = true ∧ (t1 w 0 = false → t2 w 0 = true → nbok w 0 10 0 = true →
      nbok w 0 10 1 = true → nbok w 0 10 2 = true → t2 k 0 = false →
      profPW (grp (p2b w) L0) (grp (p2b k) L0) (grp (q3v w) L0) (grp (q3v k) L0)) := by
  have H := plainAtomw (w 48) (k 48) (hx 48 rfl) hb (w 0) (k 0) (hx 0 rfl) (w 1) (k 1) (hx 1 rfl) (w 2) (k 2) (hx 2 rfl) (h3w 1) (h3k 1) (w 4) (k 4) (hx 4 rfl) (w 7) (k 7) (hx 7 rfl) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (hx 5 rfl) (w 8) (k 8) (hx 8 rfl) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (hx 3 rfl) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (hx 6 rfl) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (hx 9 rfl) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (hx 10 rfl) (w 13) (k 13) (hx 13 rfl) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (hx 12 rfl) (w 15) (k 15) (hx 15 rfl) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (hx 11 rfl) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (hx 14 rfl) (h3w 8) (h3k 8) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 13) (h5k 13) (h5w 14) (h5k 14) (h5w 15) (h5k 15)
  rw [sP2w_0 w k, sP2k_0 w k, sQ3w_0 w k, sQ3k_0 w k]
  exact ⟨H.1, fun hew1 hew2 hnw0 hnw1 hnw2 hek2 => H.2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) (t2 k 0) hek2 (nbok k 0 10 0) (nbok k 0 10 1) (nbok k 0 10 2)⟩

set_option maxHeartbeats 0 in
theorem plainw1 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 1 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : w 49 = true) :
    t1 w 21 = true ∧ (t1 w 0 = false → t2 w 0 = true → nbok w 0 21 0 = true →
      nbok w 0 21 1 = true → nbok w 0 21 2 = true → t2 k 0 = false →
      profPW (grp (p2b w) L1) (grp (p2b k) L1) (grp (q3v w) L1) (grp (q3v k) L1)) := by
  have H := plainAtomw (w 49) (k 49) (hx 49 rfl) hb (w 16) (k 16) (hx 16 rfl) (w 17) (k 17) (hx 17 rfl) (w 18) (k 18) (hx 18 rfl) (h3w 12) (h3k 12) (w 20) (k 20) (hx 20 rfl) (w 23) (k 23) (hx 23 rfl) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (hx 21 rfl) (w 24) (k 24) (hx 24 rfl) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (hx 19 rfl) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (hx 22 rfl) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (hx 25 rfl) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (hx 26 rfl) (w 29) (k 29) (hx 29 rfl) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (hx 28 rfl) (w 31) (k 31) (hx 31 rfl) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (hx 27 rfl) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (hx 30 rfl) (h3w 19) (h3k 19) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 29) (h5k 29) (h5w 30) (h5k 30) (h5w 31) (h5k 31)
  rw [sP2w_1 w k, sP2k_1 w k, sQ3w_1 w k, sQ3k_1 w k]
  exact ⟨H.1, fun hew1 hew2 hnw0 hnw1 hnw2 hek2 => H.2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) (t2 k 0) hek2 (nbok k 0 21 0) (nbok k 0 21 1) (nbok k 0 21 2)⟩

set_option maxHeartbeats 0 in
theorem plainw2 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 2 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : w 50 = true) :
    t1 w 32 = true ∧ (t1 w 0 = false → t2 w 0 = true → nbok w 0 32 0 = true →
      nbok w 0 32 1 = true → nbok w 0 32 2 = true → t2 k 0 = false →
      profPW (grp (p2b w) L2) (grp (p2b k) L2) (grp (q3v w) L2) (grp (q3v k) L2)) := by
  have H := plainAtomw (w 50) (k 50) (hx 50 rfl) hb (w 32) (k 32) (hx 32 rfl) (w 33) (k 33) (hx 33 rfl) (w 34) (k 34) (hx 34 rfl) (h3w 23) (h3k 23) (w 36) (k 36) (hx 36 rfl) (w 39) (k 39) (hx 39 rfl) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (hx 37 rfl) (w 40) (k 40) (hx 40 rfl) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (hx 35 rfl) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (hx 38 rfl) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (hx 41 rfl) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (hx 42 rfl) (w 45) (k 45) (hx 45 rfl) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (hx 44 rfl) (w 47) (k 47) (hx 47 rfl) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (hx 43 rfl) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (hx 46 rfl) (h3w 30) (h3k 30) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 45) (h5k 45) (h5w 46) (h5k 46) (h5w 47) (h5k 47)
  rw [sP2w_2 w k, sP2k_2 w k, sQ3w_2 w k, sQ3k_2 w k]
  exact ⟨H.1, fun hew1 hew2 hnw0 hnw1 hnw2 hek2 => H.2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) (t2 k 0) hek2 (nbok k 0 32 0) (nbok k 0 32 1) (nbok k 0 32 2)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem plainAtomk :
    ∀ (a16 b16 : Bool),
    ((a16 && (!b16)) || ((!a16) && b16)) = true →
    b16 = true →
    ∀ (a0 b0 : Bool),
    ((a0 && (!b0)) || ((!a0) && b0)) = true →
    ∀ (a1 b1 : Bool),
    ((a1 && (!b1)) || ((!a1) && b1)) = true →
    ∀ (a2 b2 : Bool),
    ((a2 && (!b2)) || ((!a2) && b2)) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    ((a4 && (!b4)) || ((!a4) && b4)) = true →
    ∀ (a7 b7 : Bool),
    ((a7 && (!b7)) || ((!a7) && b7)) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    ((a5 && (!b5)) || ((!a5) && b5)) = true →
    ∀ (a8 b8 : Bool),
    ((a8 && (!b8)) || ((!a8) && b8)) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    ((a3 && (!b3)) || ((!a3) && b3)) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    ((a6 && (!b6)) || ((!a6) && b6)) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    ((a9 && (!b9)) || ((!a9) && b9)) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    ((a10 && (!b10)) || ((!a10) && b10)) = true →
    ∀ (a13 b13 : Bool),
    ((a13 && (!b13)) || ((!a13) && b13)) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    ((a12 && (!b12)) || ((!a12) && b12)) = true →
    ∀ (a15 b15 : Bool),
    ((a15 && (!b15)) || ((!a15) && b15)) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    ((a11 && (!b11)) || ((!a11) && b11)) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    ((a14 && (!b14)) || ((!a14) && b14)) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ((ex1 b11 b14 b16) = true ∧
    ∀ (ek1 : Bool),
      ek1 = false →
      ∀ (ek2 : Bool),
      ek2 = true →
      ∀ (nk0 : Bool),
      nk0 = true →
      ∀ (nk1 : Bool),
      nk1 = true →
      ∀ (nk2 : Bool),
      nk2 = true →
      ∀ (ew1 : Bool),
      ∀ (ew2 : Bool),
      ew2 = false →
      ∀ (nw0 : Bool),
      ∀ (nw1 : Bool),
      ∀ (nw2 : Bool),
      profPK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2)) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem plaink0 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 0 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : k 48 = true) :
    t1 k 10 = true ∧ (t1 k 0 = false → t2 k 0 = true → nbok k 0 10 0 = true →
      nbok k 0 10 1 = true → nbok k 0 10 2 = true → t2 w 0 = false →
      profPK (grp (p2b w) L0) (grp (p2b k) L0) (grp (q3v w) L0) (grp (q3v k) L0)) := by
  have H := plainAtomk (w 48) (k 48) (hx 48 rfl) hb (w 0) (k 0) (hx 0 rfl) (w 1) (k 1) (hx 1 rfl) (w 2) (k 2) (hx 2 rfl) (h3w 1) (h3k 1) (w 4) (k 4) (hx 4 rfl) (w 7) (k 7) (hx 7 rfl) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (hx 5 rfl) (w 8) (k 8) (hx 8 rfl) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (hx 3 rfl) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (hx 6 rfl) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (hx 9 rfl) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (hx 10 rfl) (w 13) (k 13) (hx 13 rfl) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (hx 12 rfl) (w 15) (k 15) (hx 15 rfl) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (hx 11 rfl) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (hx 14 rfl) (h3w 8) (h3k 8) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 13) (h5k 13) (h5w 14) (h5k 14) (h5w 15) (h5k 15)
  rw [sP2w_0 w k, sP2k_0 w k, sQ3w_0 w k, sQ3k_0 w k]
  exact ⟨H.1, fun hek1 hek2 hnk0 hnk1 hnk2 hew2 => H.2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) (t2 w 0) hew2 (nbok w 0 10 0) (nbok w 0 10 1) (nbok w 0 10 2)⟩

set_option maxHeartbeats 0 in
theorem plaink1 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 1 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : k 49 = true) :
    t1 k 21 = true ∧ (t1 k 0 = false → t2 k 0 = true → nbok k 0 21 0 = true →
      nbok k 0 21 1 = true → nbok k 0 21 2 = true → t2 w 0 = false →
      profPK (grp (p2b w) L1) (grp (p2b k) L1) (grp (q3v w) L1) (grp (q3v k) L1)) := by
  have H := plainAtomk (w 49) (k 49) (hx 49 rfl) hb (w 16) (k 16) (hx 16 rfl) (w 17) (k 17) (hx 17 rfl) (w 18) (k 18) (hx 18 rfl) (h3w 12) (h3k 12) (w 20) (k 20) (hx 20 rfl) (w 23) (k 23) (hx 23 rfl) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (hx 21 rfl) (w 24) (k 24) (hx 24 rfl) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (hx 19 rfl) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (hx 22 rfl) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (hx 25 rfl) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (hx 26 rfl) (w 29) (k 29) (hx 29 rfl) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (hx 28 rfl) (w 31) (k 31) (hx 31 rfl) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (hx 27 rfl) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (hx 30 rfl) (h3w 19) (h3k 19) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 29) (h5k 29) (h5w 30) (h5k 30) (h5w 31) (h5k 31)
  rw [sP2w_1 w k, sP2k_1 w k, sQ3w_1 w k, sQ3k_1 w k]
  exact ⟨H.1, fun hek1 hek2 hnk0 hnk1 hnk2 hew2 => H.2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) (t2 w 0) hew2 (nbok w 0 21 0) (nbok w 0 21 1) (nbok w 0 21 2)⟩

set_option maxHeartbeats 0 in
theorem plaink2 (w k : Fin 51 → Bool)
    (hx : ∀ i, inE 2 i = true → ((w i && !k i) || (!w i && k i)) = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true) (hb : k 50 = true) :
    t1 k 32 = true ∧ (t1 k 0 = false → t2 k 0 = true → nbok k 0 32 0 = true →
      nbok k 0 32 1 = true → nbok k 0 32 2 = true → t2 w 0 = false →
      profPK (grp (p2b w) L2) (grp (p2b k) L2) (grp (q3v w) L2) (grp (q3v k) L2)) := by
  have H := plainAtomk (w 50) (k 50) (hx 50 rfl) hb (w 32) (k 32) (hx 32 rfl) (w 33) (k 33) (hx 33 rfl) (w 34) (k 34) (hx 34 rfl) (h3w 23) (h3k 23) (w 36) (k 36) (hx 36 rfl) (w 39) (k 39) (hx 39 rfl) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (hx 37 rfl) (w 40) (k 40) (hx 40 rfl) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (hx 35 rfl) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (hx 38 rfl) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (hx 41 rfl) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (hx 42 rfl) (w 45) (k 45) (hx 45 rfl) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (hx 44 rfl) (w 47) (k 47) (hx 47 rfl) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (hx 43 rfl) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (hx 46 rfl) (h3w 30) (h3k 30) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 45) (h5k 45) (h5w 46) (h5k 46) (h5w 47) (h5k 47)
  rw [sP2w_2 w k, sP2k_2 w k, sQ3w_2 w k, sQ3k_2 w k]
  exact ⟨H.1, fun hek1 hek2 hnk0 hnk1 hnk2 hew2 => H.2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) (t2 w 0) hew2 (nbok w 0 32 0) (nbok w 0 32 1) (nbok w 0 32 2)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw0 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && false) || ((!ek1) && true)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((!a16) && (!b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b11) = true →
    (false || b14) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw1 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((!a0) && (!b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a1) = true →
    (false || a2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b4) = true →
    (false || b7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw2 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((!a1) && (!b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a0) = true →
    (false || a2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b5) = true →
    (false || b8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw3 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((!a2) && (!b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a0) = true →
    (false || a1) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b10) = true →
    (false || b13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw4 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((!a3) && (!b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a4) = true →
    (false || a5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b6) = true →
    (false || b9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw5 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((!a4) && (!b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b0) = true →
    (false || b7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a3) = true →
    (false || a5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw6 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((!a5) && (!b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b1) = true →
    (false || b8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a3) = true →
    (false || a4) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw7 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((!a6) && (!b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a7) = true →
    (false || a8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b3) = true →
    (false || b9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw8 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((!a7) && (!b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b0) = true →
    (false || b4) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a6) = true →
    (false || a8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw9 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((!a8) && (!b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b1) = true →
    (false || b5) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a6) = true →
    (false || a7) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw10 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((!a3) && (!b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b4) = true →
    (false || b5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a6) = true →
    (false || a9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw11 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((!a6) && (!b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b7) = true →
    (false || b8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a3) = true →
    (false || a9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw12 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((!a9) && (!b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a3) = true →
    (false || a6) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b12) = true →
    (false || b15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw13 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((!a0) && (!b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b1) = true →
    (false || b2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a4) = true →
    (false || a7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw14 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((!a4) && (!b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a0) = true →
    (false || a7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b3) = true →
    (false || b5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw15 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((!a7) && (!b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a0) = true →
    (false || a4) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b6) = true →
    (false || b8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw16 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((!a1) && (!b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b0) = true →
    (false || b2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a5) = true →
    (false || a8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw17 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((!a5) && (!b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a1) = true →
    (false || a8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b3) = true →
    (false || b4) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw18 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((!a8) && (!b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a1) = true →
    (false || a5) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b6) = true →
    (false || b7) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw19 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((!a10) && (!b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b2) = true →
    (false || b13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a11) = true →
    (false || a12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw20 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((!a11) && (!b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a10) = true →
    (false || a12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b14) = true →
    (false || b16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw21 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((!a12) && (!b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b9) = true →
    (false || b15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a10) = true →
    (false || a11) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw22 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((!a13) && (!b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b2) = true →
    (false || b10) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a14) = true →
    (false || a15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw23 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((!a14) && (!b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a13) = true →
    (false || a15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b11) = true →
    (false || b16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw24 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((!a15) && (!b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b9) = true →
    (false || b12) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a13) = true →
    (false || a14) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw25 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((!a2) && (!b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b0) = true →
    (false || b1) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a10) = true →
    (false || a13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw26 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((!a10) && (!b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a2) = true →
    (false || a13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b11) = true →
    (false || b12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw27 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((!a13) && (!b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a2) = true →
    (false || a10) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b14) = true →
    (false || b15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw28 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && false) || ((!ek1) && true)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((!a16) && (!b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a11) = true →
    (false || a14) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw29 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((!a11) && (!b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b10) = true →
    (false || b12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a14) = true →
    (false || a16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw30 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((!a14) && (!b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b13) = true →
    (false || b15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a11) = true →
    (false || a16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw31 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((!a9) && (!b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b3) = true →
    (false || b6) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a12) = true →
    (false || a15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw32 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((!a12) && (!b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a9) = true →
    (false || a15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b10) = true →
    (false || b11) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomw33 :
    ∀ (ew1 : Bool),
    ew1 = false →
    ∀ (ew2 : Bool),
    ew2 = true →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (ek1 : Bool),
    ((ek1 && true) || ((!ek1) && false)) = true →
    ∀ (ek2 : Bool),
    ek2 = false →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((!a15) && (!b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a9) = true →
    (false || a12) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b13) = true →
    (false || b14) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNW (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem npw0 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 0 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hew1 : t1 w 0 = false) (hew2 : t2 w 0 = true) (hnw0 : nbok w 0 10 0 = true)
    (hnw1 : nbok w 0 10 1 = true) (hnw2 : nbok w 0 10 2 = true)
    (hek1 : (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hek2 : t2 k 0 = false) (hnk0 : nbok k 0 10 0 = true)
    (hnk1 : nbok k 0 10 1 = true) (hnk2 : nbok k 0 10 2 = true) :
    profNW (grp (p2b w) L0) (grp (p2b k) L0) (grp (q3v w) L0) (grp (q3v k) L0) := by
  rw [sP2w_0 w k, sP2k_0 w k, sQ3w_0 w k, sQ3k_0 w k]
  rcases pairs0 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomw0 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h1 48) (h3w 10) (h3k 10) (h4y 10 0) (h4y 10 1) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw1 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h1 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4x 1 1) (h4x 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4y 5 1) (h4y 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h1 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4x 1 0) (h4x 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4y 6 1) (h4y 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw3 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h1 2) (h3w 1) (h3k 1) (h4x 1 0) (h4x 1 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4y 9 1) (h4y 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw4 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h1 3) (h3w 2) (h3k 2) (h4x 2 1) (h4x 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4y 4 1) (h4y 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw5 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h1 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4y 5 0) (h4y 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4x 2 0) (h4x 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw6 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h1 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4y 6 0) (h4y 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4x 2 0) (h4x 2 1) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw7 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h1 6) (h3w 3) (h3k 3) (h4x 3 1) (h4x 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4y 4 0) (h4y 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw8 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h1 7) (h3w 5) (h3k 5) (h4y 5 0) (h4y 5 1) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4x 3 0) (h4x 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw9 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h1 8) (h3w 6) (h3k 6) (h4y 6 0) (h4y 6 1) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4x 3 0) (h4x 3 1) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw10 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h1 3) (h3w 2) (h3k 2) (h4y 2 1) (h4y 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4x 4 1) (h4x 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw11 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h1 6) (h3w 3) (h3k 3) (h4y 3 1) (h4y 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4x 4 0) (h4x 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw12 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h1 9) (h3w 4) (h3k 4) (h4x 4 0) (h4x 4 1) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4y 11 1) (h4y 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw13 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h1 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4y 1 1) (h4y 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4x 5 1) (h4x 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw14 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h1 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4x 5 0) (h4x 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4y 2 0) (h4y 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw15 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h1 7) (h3w 5) (h3k 5) (h4x 5 0) (h4x 5 1) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4y 3 0) (h4y 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw16 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h1 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4y 1 0) (h4y 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4x 6 1) (h4x 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw17 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h1 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4x 6 0) (h4x 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4y 2 0) (h4y 2 1) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw18 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h1 8) (h3w 6) (h3k 6) (h4x 6 0) (h4x 6 1) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4y 3 0) (h4y 3 1) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw19 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h1 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4y 9 0) (h4y 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4x 7 1) (h4x 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw20 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h1 11) (h3w 7) (h3k 7) (h4x 7 0) (h4x 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4y 10 1) (h4y 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw21 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h1 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4y 11 0) (h4y 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4x 7 0) (h4x 7 1) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw22 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h1 13) (h3w 9) (h3k 9) (h4y 9 0) (h4y 9 1) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4x 8 1) (h4x 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw23 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h1 14) (h3w 8) (h3k 8) (h4x 8 0) (h4x 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4y 10 0) (h4y 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw24 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h1 15) (h3w 11) (h3k 11) (h4y 11 0) (h4y 11 1) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4x 8 0) (h4x 8 1) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw25 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h1 2) (h3w 1) (h3k 1) (h4y 1 0) (h4y 1 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4x 9 1) (h4x 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw26 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h1 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4x 9 0) (h4x 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4y 7 1) (h4y 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw27 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h1 13) (h3w 9) (h3k 9) (h4x 9 0) (h4x 9 1) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4y 8 1) (h4y 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw28 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h1 48) (h3w 10) (h3k 10) (h4x 10 0) (h4x 10 1) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw29 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h1 11) (h3w 7) (h3k 7) (h4y 7 0) (h4y 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4x 10 1) (h4x 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw30 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h1 14) (h3w 8) (h3k 8) (h4y 8 0) (h4y 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4x 10 0) (h4x 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw31 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h1 9) (h3w 4) (h3k 4) (h4y 4 0) (h4y 4 1) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4x 11 1) (h4x 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw32 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h1 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4x 11 0) (h4x 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4y 7 0) (h4y 7 1) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomw33 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h1 15) (h3w 11) (h3k 11) (h4x 11 0) (h4x 11 1) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4y 8 0) (h4y 8 1) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)

set_option maxHeartbeats 0 in
theorem npw1 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 1 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hew1 : t1 w 0 = false) (hew2 : t2 w 0 = true) (hnw0 : nbok w 0 21 0 = true)
    (hnw1 : nbok w 0 21 1 = true) (hnw2 : nbok w 0 21 2 = true)
    (hek1 : (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hek2 : t2 k 0 = false) (hnk0 : nbok k 0 21 0 = true)
    (hnk1 : nbok k 0 21 1 = true) (hnk2 : nbok k 0 21 2 = true) :
    profNW (grp (p2b w) L1) (grp (p2b k) L1) (grp (q3v w) L1) (grp (q3v k) L1) := by
  rw [sP2w_1 w k, sP2k_1 w k, sQ3w_1 w k, sQ3k_1 w k]
  rcases pairs1 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomw0 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h1 49) (h3w 21) (h3k 21) (h4y 21 0) (h4y 21 1) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw1 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h1 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4x 12 1) (h4x 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4y 16 1) (h4y 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h1 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4x 12 0) (h4x 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4y 17 1) (h4y 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw3 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h1 18) (h3w 12) (h3k 12) (h4x 12 0) (h4x 12 1) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4y 20 1) (h4y 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw4 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h1 19) (h3w 13) (h3k 13) (h4x 13 1) (h4x 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4y 15 1) (h4y 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw5 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h1 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4y 16 0) (h4y 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4x 13 0) (h4x 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw6 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h1 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4y 17 0) (h4y 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4x 13 0) (h4x 13 1) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw7 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h1 22) (h3w 14) (h3k 14) (h4x 14 1) (h4x 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4y 15 0) (h4y 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw8 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h1 23) (h3w 16) (h3k 16) (h4y 16 0) (h4y 16 1) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4x 14 0) (h4x 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw9 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h1 24) (h3w 17) (h3k 17) (h4y 17 0) (h4y 17 1) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4x 14 0) (h4x 14 1) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw10 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h1 19) (h3w 13) (h3k 13) (h4y 13 1) (h4y 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4x 15 1) (h4x 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw11 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h1 22) (h3w 14) (h3k 14) (h4y 14 1) (h4y 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4x 15 0) (h4x 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw12 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h1 25) (h3w 15) (h3k 15) (h4x 15 0) (h4x 15 1) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4y 22 1) (h4y 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw13 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h1 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4y 12 1) (h4y 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4x 16 1) (h4x 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw14 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h1 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4x 16 0) (h4x 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4y 13 0) (h4y 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw15 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h1 23) (h3w 16) (h3k 16) (h4x 16 0) (h4x 16 1) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4y 14 0) (h4y 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw16 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h1 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4y 12 0) (h4y 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4x 17 1) (h4x 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw17 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h1 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4x 17 0) (h4x 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4y 13 0) (h4y 13 1) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw18 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h1 24) (h3w 17) (h3k 17) (h4x 17 0) (h4x 17 1) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4y 14 0) (h4y 14 1) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw19 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h1 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4y 20 0) (h4y 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4x 18 1) (h4x 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw20 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h1 27) (h3w 18) (h3k 18) (h4x 18 0) (h4x 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4y 21 1) (h4y 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw21 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h1 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4y 22 0) (h4y 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4x 18 0) (h4x 18 1) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw22 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h1 29) (h3w 20) (h3k 20) (h4y 20 0) (h4y 20 1) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4x 19 1) (h4x 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw23 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h1 30) (h3w 19) (h3k 19) (h4x 19 0) (h4x 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4y 21 0) (h4y 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw24 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h1 31) (h3w 22) (h3k 22) (h4y 22 0) (h4y 22 1) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4x 19 0) (h4x 19 1) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw25 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h1 18) (h3w 12) (h3k 12) (h4y 12 0) (h4y 12 1) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4x 20 1) (h4x 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw26 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h1 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4x 20 0) (h4x 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4y 18 1) (h4y 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw27 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h1 29) (h3w 20) (h3k 20) (h4x 20 0) (h4x 20 1) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4y 19 1) (h4y 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw28 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h1 49) (h3w 21) (h3k 21) (h4x 21 0) (h4x 21 1) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw29 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h1 27) (h3w 18) (h3k 18) (h4y 18 0) (h4y 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4x 21 1) (h4x 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw30 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h1 30) (h3w 19) (h3k 19) (h4y 19 0) (h4y 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4x 21 0) (h4x 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw31 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h1 25) (h3w 15) (h3k 15) (h4y 15 0) (h4y 15 1) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4x 22 1) (h4x 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw32 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h1 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4x 22 0) (h4x 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4y 18 0) (h4y 18 1) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomw33 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h1 31) (h3w 22) (h3k 22) (h4x 22 0) (h4x 22 1) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4y 19 0) (h4y 19 1) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)

set_option maxHeartbeats 0 in
theorem npw2 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 2 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hew1 : t1 w 0 = false) (hew2 : t2 w 0 = true) (hnw0 : nbok w 0 32 0 = true)
    (hnw1 : nbok w 0 32 1 = true) (hnw2 : nbok w 0 32 2 = true)
    (hek1 : (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hek2 : t2 k 0 = false) (hnk0 : nbok k 0 32 0 = true)
    (hnk1 : nbok k 0 32 1 = true) (hnk2 : nbok k 0 32 2 = true) :
    profNW (grp (p2b w) L2) (grp (p2b k) L2) (grp (q3v w) L2) (grp (q3v k) L2) := by
  rw [sP2w_2 w k, sP2k_2 w k, sQ3w_2 w k, sQ3k_2 w k]
  rcases pairs2 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomw0 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h1 50) (h3w 32) (h3k 32) (h4y 32 0) (h4y 32 1) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw1 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h1 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4x 23 1) (h4x 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4y 27 1) (h4y 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h1 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4x 23 0) (h4x 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4y 28 1) (h4y 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw3 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h1 34) (h3w 23) (h3k 23) (h4x 23 0) (h4x 23 1) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4y 31 1) (h4y 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw4 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h1 35) (h3w 24) (h3k 24) (h4x 24 1) (h4x 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4y 26 1) (h4y 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw5 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h1 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4y 27 0) (h4y 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4x 24 0) (h4x 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw6 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h1 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4y 28 0) (h4y 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4x 24 0) (h4x 24 1) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw7 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h1 38) (h3w 25) (h3k 25) (h4x 25 1) (h4x 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4y 26 0) (h4y 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw8 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h1 39) (h3w 27) (h3k 27) (h4y 27 0) (h4y 27 1) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4x 25 0) (h4x 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw9 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h1 40) (h3w 28) (h3k 28) (h4y 28 0) (h4y 28 1) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4x 25 0) (h4x 25 1) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw10 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h1 35) (h3w 24) (h3k 24) (h4y 24 1) (h4y 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4x 26 1) (h4x 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw11 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h1 38) (h3w 25) (h3k 25) (h4y 25 1) (h4y 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4x 26 0) (h4x 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw12 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h1 41) (h3w 26) (h3k 26) (h4x 26 0) (h4x 26 1) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4y 33 1) (h4y 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw13 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h1 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4y 23 1) (h4y 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4x 27 1) (h4x 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw14 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h1 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4x 27 0) (h4x 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4y 24 0) (h4y 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw15 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h1 39) (h3w 27) (h3k 27) (h4x 27 0) (h4x 27 1) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4y 25 0) (h4y 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw16 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h1 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4y 23 0) (h4y 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4x 28 1) (h4x 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw17 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h1 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4x 28 0) (h4x 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4y 24 0) (h4y 24 1) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw18 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h1 40) (h3w 28) (h3k 28) (h4x 28 0) (h4x 28 1) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4y 25 0) (h4y 25 1) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw19 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h1 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4y 31 0) (h4y 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4x 29 1) (h4x 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw20 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h1 43) (h3w 29) (h3k 29) (h4x 29 0) (h4x 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4y 32 1) (h4y 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw21 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h1 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4y 33 0) (h4y 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4x 29 0) (h4x 29 1) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw22 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h1 45) (h3w 31) (h3k 31) (h4y 31 0) (h4y 31 1) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4x 30 1) (h4x 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw23 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h1 46) (h3w 30) (h3k 30) (h4x 30 0) (h4x 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4y 32 0) (h4y 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw24 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h1 47) (h3w 33) (h3k 33) (h4y 33 0) (h4y 33 1) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4x 30 0) (h4x 30 1) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw25 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h1 34) (h3w 23) (h3k 23) (h4y 23 0) (h4y 23 1) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4x 31 1) (h4x 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw26 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h1 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4x 31 0) (h4x 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4y 29 1) (h4y 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw27 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h1 45) (h3w 31) (h3k 31) (h4x 31 0) (h4x 31 1) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4y 30 1) (h4y 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw28 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h1 50) (h3w 32) (h3k 32) (h4x 32 0) (h4x 32 1) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw29 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h1 43) (h3w 29) (h3k 29) (h4y 29 0) (h4y 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4x 32 1) (h4x 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw30 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h1 46) (h3w 30) (h3k 30) (h4y 30 0) (h4y 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4x 32 0) (h4x 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw31 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h1 41) (h3w 26) (h3k 26) (h4y 26 0) (h4y 26 1) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4x 33 1) (h4x 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw32 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h1 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4x 33 0) (h4x 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4y 29 0) (h4y 29 1) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomw33 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h1 47) (h3w 33) (h3k 33) (h4x 33 0) (h4x 33 1) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4y 30 0) (h4y 30 1) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk0 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && false) || ((!ew1) && true)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((!a16) && (!b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b11) = true →
    (false || b14) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk1 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((!a0) && (!b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a1) = true →
    (false || a2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b4) = true →
    (false || b7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk2 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((!a1) && (!b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a0) = true →
    (false || a2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b5) = true →
    (false || b8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk3 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((!a2) && (!b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || a0) = true →
    (false || a1) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b10) = true →
    (false || b13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk4 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((!a3) && (!b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a4) = true →
    (false || a5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b6) = true →
    (false || b9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk5 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((!a4) && (!b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b0) = true →
    (false || b7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a3) = true →
    (false || a5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk6 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((!a5) && (!b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b1) = true →
    (false || b8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || a3) = true →
    (false || a4) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk7 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((!a6) && (!b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a7) = true →
    (false || a8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b3) = true →
    (false || b9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk8 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((!a7) && (!b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || b0) = true →
    (false || b4) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a6) = true →
    (false || a8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk9 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((!a8) && (!b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || b1) = true →
    (false || b5) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || a6) = true →
    (false || a7) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk10 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((!a3) && (!b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b4) = true →
    (false || b5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a6) = true →
    (false || a9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk11 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((!a6) && (!b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b7) = true →
    (false || b8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a3) = true →
    (false || a9) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk12 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((!a9) && (!b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || a3) = true →
    (false || a6) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b12) = true →
    (false || b15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk13 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((!a0) && (!b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b1) = true →
    (false || b2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a4) = true →
    (false || a7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk14 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((!a4) && (!b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a0) = true →
    (false || a7) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b3) = true →
    (false || b5) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk15 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((!a7) && (!b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    (false || a0) = true →
    (false || a4) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b6) = true →
    (false || b8) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk16 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((!a1) && (!b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b0) = true →
    (false || b2) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a5) = true →
    (false || a8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk17 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((!a5) && (!b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a1) = true →
    (false || a8) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    (false || b3) = true →
    (false || b4) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk18 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((!a8) && (!b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    (false || a1) = true →
    (false || a5) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    (false || b6) = true →
    (false || b7) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk19 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((!a10) && (!b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b2) = true →
    (false || b13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a11) = true →
    (false || a12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk20 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((!a11) && (!b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a10) = true →
    (false || a12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b14) = true →
    (false || b16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk21 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((!a12) && (!b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b9) = true →
    (false || b15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || a10) = true →
    (false || a11) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk22 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((!a13) && (!b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || b2) = true →
    (false || b10) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a14) = true →
    (false || a15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk23 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((!a14) && (!b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a13) = true →
    (false || a15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || b11) = true →
    (false || b16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk24 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((!a15) && (!b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || b9) = true →
    (false || b12) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || a13) = true →
    (false || a14) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk25 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((!a2) && (!b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    (false || b0) = true →
    (false || b1) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a10) = true →
    (false || a13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk26 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((!a10) && (!b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a2) = true →
    (false || a13) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b11) = true →
    (false || b12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk27 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((!a13) && (!b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    (false || a2) = true →
    (false || a10) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b14) = true →
    (false || b15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk28 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && false) || ((!ew1) && true)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((!a16) && (!b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a11) = true →
    (false || a14) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk29 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((!a11) && (!b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b10) = true →
    (false || b12) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a14) = true →
    (false || a16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk30 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((!a14) && (!b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b13) = true →
    (false || b15) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    (false || a11) = true →
    (false || a16) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk31 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((!a9) && (!b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    (false || b3) = true →
    (false || b6) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a12) = true →
    (false || a15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk32 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((!a12) && (!b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((a15 && (!b15)) || ((!a15) && b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a9) = true →
    (false || a15) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    (false || b10) = true →
    (false || b11) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem npAtomk33 :
    ∀ (ek1 : Bool),
    ek1 = false →
    ∀ (ek2 : Bool),
    ek2 = true →
    ∀ (nk0 : Bool),
    nk0 = true →
    ∀ (nk1 : Bool),
    nk1 = true →
    ∀ (nk2 : Bool),
    nk2 = true →
    ∀ (ew1 : Bool),
    ((ew1 && true) || ((!ew1) && false)) = true →
    ∀ (ew2 : Bool),
    ew2 = false →
    ∀ (nw0 : Bool),
    nw0 = true →
    ∀ (nw1 : Bool),
    nw1 = true →
    ∀ (nw2 : Bool),
    nw2 = true →
    ∀ (a0 b0 : Bool),
    (false || ((a0 && (!b0)) || ((!a0) && b0))) = true →
    ∀ (a1 b1 : Bool),
    (false || ((a1 && (!b1)) || ((!a1) && b1))) = true →
    ∀ (a2 b2 : Bool),
    (false || ((a2 && (!b2)) || ((!a2) && b2))) = true →
    (!(all3 a0 a1 a2)) = true →
    (!(all3 b0 b1 b2)) = true →
    ∀ (a4 b4 : Bool),
    (false || ((a4 && (!b4)) || ((!a4) && b4))) = true →
    ∀ (a7 b7 : Bool),
    (false || ((a7 && (!b7)) || ((!a7) && b7))) = true →
    (!(all3 a0 a4 a7)) = true →
    (!(all3 b0 b4 b7)) = true →
    ((!a0) || (!((ex1 a0 a1 a2) && (ex1 a0 a4 a7)))) = true →
    ((!b0) || (!((ex1 b0 b1 b2) && (ex1 b0 b4 b7)))) = true →
    ∀ (a5 b5 : Bool),
    (false || ((a5 && (!b5)) || ((!a5) && b5))) = true →
    ∀ (a8 b8 : Bool),
    (false || ((a8 && (!b8)) || ((!a8) && b8))) = true →
    (!(all3 a1 a5 a8)) = true →
    (!(all3 b1 b5 b8)) = true →
    ((!a1) || (!((ex1 a0 a1 a2) && (ex1 a1 a5 a8)))) = true →
    ((!b1) || (!((ex1 b0 b1 b2) && (ex1 b1 b5 b8)))) = true →
    ∀ (a3 b3 : Bool),
    (false || ((a3 && (!b3)) || ((!a3) && b3))) = true →
    (!(all3 a3 a4 a5)) = true →
    (!(all3 b3 b4 b5)) = true →
    ((!a4) || (!((ex1 a3 a4 a5) && (ex1 a0 a4 a7)))) = true →
    ((!b4) || (!((ex1 b3 b4 b5) && (ex1 b0 b4 b7)))) = true →
    ((!a5) || (!((ex1 a3 a4 a5) && (ex1 a1 a5 a8)))) = true →
    ((!b5) || (!((ex1 b3 b4 b5) && (ex1 b1 b5 b8)))) = true →
    ∀ (a6 b6 : Bool),
    (false || ((a6 && (!b6)) || ((!a6) && b6))) = true →
    (!(all3 a6 a7 a8)) = true →
    (!(all3 b6 b7 b8)) = true →
    ((!a7) || (!((ex1 a6 a7 a8) && (ex1 a0 a4 a7)))) = true →
    ((!b7) || (!((ex1 b6 b7 b8) && (ex1 b0 b4 b7)))) = true →
    ((!a8) || (!((ex1 a6 a7 a8) && (ex1 a1 a5 a8)))) = true →
    ((!b8) || (!((ex1 b6 b7 b8) && (ex1 b1 b5 b8)))) = true →
    ∀ (a9 b9 : Bool),
    (false || ((a9 && (!b9)) || ((!a9) && b9))) = true →
    (!(all3 a3 a6 a9)) = true →
    (!(all3 b3 b6 b9)) = true →
    ((!a3) || (!((ex1 a3 a4 a5) && (ex1 a3 a6 a9)))) = true →
    ((!b3) || (!((ex1 b3 b4 b5) && (ex1 b3 b6 b9)))) = true →
    ((!a6) || (!((ex1 a6 a7 a8) && (ex1 a3 a6 a9)))) = true →
    ((!b6) || (!((ex1 b6 b7 b8) && (ex1 b3 b6 b9)))) = true →
    ∀ (a10 b10 : Bool),
    (false || ((a10 && (!b10)) || ((!a10) && b10))) = true →
    ∀ (a13 b13 : Bool),
    (false || ((a13 && (!b13)) || ((!a13) && b13))) = true →
    (!(all3 a2 a10 a13)) = true →
    (!(all3 b2 b10 b13)) = true →
    ((!a2) || (!((ex1 a0 a1 a2) && (ex1 a2 a10 a13)))) = true →
    ((!b2) || (!((ex1 b0 b1 b2) && (ex1 b2 b10 b13)))) = true →
    ∀ (a12 b12 : Bool),
    (false || ((a12 && (!b12)) || ((!a12) && b12))) = true →
    ∀ (a15 b15 : Bool),
    (false || ((!a15) && (!b15))) = true →
    (!(all3 a9 a12 a15)) = true →
    (!(all3 b9 b12 b15)) = true →
    (false || a9) = true →
    (false || a12) = true →
    ((!a9) || (!((ex1 a3 a6 a9) && (ex1 a9 a12 a15)))) = true →
    ((!b9) || (!((ex1 b3 b6 b9) && (ex1 b9 b12 b15)))) = true →
    ∀ (a11 b11 : Bool),
    (false || ((a11 && (!b11)) || ((!a11) && b11))) = true →
    (!(all3 a10 a11 a12)) = true →
    (!(all3 b10 b11 b12)) = true →
    ((!a10) || (!((ex1 a10 a11 a12) && (ex1 a2 a10 a13)))) = true →
    ((!b10) || (!((ex1 b10 b11 b12) && (ex1 b2 b10 b13)))) = true →
    ((!a12) || (!((ex1 a10 a11 a12) && (ex1 a9 a12 a15)))) = true →
    ((!b12) || (!((ex1 b10 b11 b12) && (ex1 b9 b12 b15)))) = true →
    ∀ (a14 b14 : Bool),
    (false || ((a14 && (!b14)) || ((!a14) && b14))) = true →
    (!(all3 a13 a14 a15)) = true →
    (!(all3 b13 b14 b15)) = true →
    (false || b13) = true →
    (false || b14) = true →
    ((!a13) || (!((ex1 a13 a14 a15) && (ex1 a2 a10 a13)))) = true →
    ((!b13) || (!((ex1 b13 b14 b15) && (ex1 b2 b10 b13)))) = true →
    ((!a15) || (!((ex1 a13 a14 a15) && (ex1 a9 a12 a15)))) = true →
    ((!b15) || (!((ex1 b13 b14 b15) && (ex1 b9 b12 b15)))) = true →
    ∀ (a16 b16 : Bool),
    (false || ((a16 && (!b16)) || ((!a16) && b16))) = true →
    (!(all3 a11 a14 a16)) = true →
    (!(all3 b11 b14 b16)) = true →
    ((!a11) || (!((ex1 a10 a11 a12) && (ex1 a11 a14 a16)))) = true →
    ((!b11) || (!((ex1 b10 b11 b12) && (ex1 b11 b14 b16)))) = true →
    ((!a14) || (!((ex1 a13 a14 a15) && (ex1 a11 a14 a16)))) = true →
    ((!b14) || (!((ex1 b13 b14 b15) && (ex1 b11 b14 b16)))) = true →
    ((!a16) || (!(ew1 && (ex1 a11 a14 a16)))) = true →
    ((!b16) || (!(ek1 && (ex1 b11 b14 b16)))) = true →
    profNK (sP2w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sP2k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3w a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) (sQ3k a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ew1 ew2 nw0 nw1 nw2 ek1 ek2 nk0 nk1 nk2) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem npk0 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 0 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hek1 : t1 k 0 = false) (hek2 : t2 k 0 = true) (hnk0 : nbok k 0 10 0 = true)
    (hnk1 : nbok k 0 10 1 = true) (hnk2 : nbok k 0 10 2 = true)
    (hew1 : (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hew2 : t2 w 0 = false) (hnw0 : nbok w 0 10 0 = true)
    (hnw1 : nbok w 0 10 1 = true) (hnw2 : nbok w 0 10 2 = true) :
    profNK (grp (p2b w) L0) (grp (p2b k) L0) (grp (q3v w) L0) (grp (q3v k) L0) := by
  rw [sP2w_0 w k, sP2k_0 w k, sQ3w_0 w k, sQ3k_0 w k]
  rcases pairs0 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomk0 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h1 48) (h3w 10) (h3k 10) (h4y 10 0) (h4y 10 1) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk1 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h1 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4x 1 1) (h4x 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4y 5 1) (h4y 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h1 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4x 1 0) (h4x 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4y 6 1) (h4y 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk3 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h1 2) (h3w 1) (h3k 1) (h4x 1 0) (h4x 1 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4y 9 1) (h4y 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk4 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h1 3) (h3w 2) (h3k 2) (h4x 2 1) (h4x 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4y 4 1) (h4y 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk5 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h1 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4y 5 0) (h4y 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4x 2 0) (h4x 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk6 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h1 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4y 6 0) (h4y 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4x 2 0) (h4x 2 1) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk7 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h1 6) (h3w 3) (h3k 3) (h4x 3 1) (h4x 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4y 4 0) (h4y 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk8 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h1 7) (h3w 5) (h3k 5) (h4y 5 0) (h4y 5 1) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4x 3 0) (h4x 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk9 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h1 8) (h3w 6) (h3k 6) (h4y 6 0) (h4y 6 1) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4x 3 0) (h4x 3 1) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk10 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h1 3) (h3w 2) (h3k 2) (h4y 2 1) (h4y 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4x 4 1) (h4x 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk11 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h1 6) (h3w 3) (h3k 3) (h4y 3 1) (h4y 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h4x 4 0) (h4x 4 2) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk12 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h1 9) (h3w 4) (h3k 4) (h4x 4 0) (h4x 4 1) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4y 11 1) (h4y 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk13 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h1 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4y 1 1) (h4y 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4x 5 1) (h4x 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk14 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h1 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h4x 5 0) (h4x 5 2) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4y 2 0) (h4y 2 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk15 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h1 7) (h3w 5) (h3k 5) (h4x 5 0) (h4x 5 1) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4y 3 0) (h4y 3 2) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk16 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h1 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (h4y 1 0) (h4y 1 2) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4x 6 1) (h4x 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk17 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h1 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h4x 6 0) (h4x 6 2) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h4y 2 0) (h4y 2 1) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk18 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h1 8) (h3w 6) (h3k 6) (h4x 6 0) (h4x 6 1) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h4y 3 0) (h4y 3 1) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk19 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h1 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4y 9 0) (h4y 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4x 7 1) (h4x 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk20 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h1 11) (h3w 7) (h3k 7) (h4x 7 0) (h4x 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4y 10 1) (h4y 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk21 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h1 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4y 11 0) (h4y 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4x 7 0) (h4x 7 1) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk22 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h1 13) (h3w 9) (h3k 9) (h4y 9 0) (h4y 9 1) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4x 8 1) (h4x 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk23 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h1 14) (h3w 8) (h3k 8) (h4x 8 0) (h4x 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4y 10 0) (h4y 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk24 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h1 15) (h3w 11) (h3k 11) (h4y 11 0) (h4y 11 1) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4x 8 0) (h4x 8 1) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk25 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h1 2) (h3w 1) (h3k 1) (h4y 1 0) (h4y 1 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4x 9 1) (h4x 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk26 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h1 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h4x 9 0) (h4x 9 2) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4y 7 1) (h4y 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk27 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h1 13) (h3w 9) (h3k 9) (h4x 9 0) (h4x 9 1) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4y 8 1) (h4y 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk28 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h1 48) (h3w 10) (h3k 10) (h4x 10 0) (h4x 10 1) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk29 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h1 11) (h3w 7) (h3k 7) (h4y 7 0) (h4y 7 2) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4x 10 1) (h4x 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk30 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h1 14) (h3w 8) (h3k 8) (h4y 8 0) (h4y 8 2) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h4x 10 0) (h4x 10 2) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk31 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h1 9) (h3w 4) (h3k 4) (h4y 4 0) (h4y 4 1) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4x 11 1) (h4x 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk32 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h1 12) (w 15) (k 15) (h2 15) (h3w 11) (h3k 11) (h4x 11 0) (h4x 11 2) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h4y 7 0) (h4y 7 1) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)
  · exact npAtomk33 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 10 0) hnk0 (nbok k 0 10 1) hnk1 (nbok k 0 10 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 10 0) hnw0 (nbok w 0 10 1) hnw1 (nbok w 0 10 2) hnw2 (w 0) (k 0) (h2 0) (w 1) (k 1) (h2 1) (w 2) (k 2) (h2 2) (h3w 1) (h3k 1) (w 4) (k 4) (h2 4) (w 7) (k 7) (h2 7) (h3w 5) (h3k 5) (h5w 0) (h5k 0) (w 5) (k 5) (h2 5) (w 8) (k 8) (h2 8) (h3w 6) (h3k 6) (h5w 1) (h5k 1) (w 3) (k 3) (h2 3) (h3w 2) (h3k 2) (h5w 4) (h5k 4) (h5w 5) (h5k 5) (w 6) (k 6) (h2 6) (h3w 3) (h3k 3) (h5w 7) (h5k 7) (h5w 8) (h5k 8) (w 9) (k 9) (h2 9) (h3w 4) (h3k 4) (h5w 3) (h5k 3) (h5w 6) (h5k 6) (w 10) (k 10) (h2 10) (w 13) (k 13) (h2 13) (h3w 9) (h3k 9) (h5w 2) (h5k 2) (w 12) (k 12) (h2 12) (w 15) (k 15) (h1 15) (h3w 11) (h3k 11) (h4x 11 0) (h4x 11 1) (h5w 9) (h5k 9) (w 11) (k 11) (h2 11) (h3w 7) (h3k 7) (h5w 10) (h5k 10) (h5w 12) (h5k 12) (w 14) (k 14) (h2 14) (h3w 8) (h3k 8) (h4y 8 0) (h4y 8 1) (h5w 13) (h5k 13) (h5w 15) (h5k 15) (w 48) (k 48) (h2 48) (h3w 10) (h3k 10) (h5w 11) (h5k 11) (h5w 14) (h5k 14) (h5w 48) (h5k 48)

set_option maxHeartbeats 0 in
theorem npk1 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 1 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hek1 : t1 k 0 = false) (hek2 : t2 k 0 = true) (hnk0 : nbok k 0 21 0 = true)
    (hnk1 : nbok k 0 21 1 = true) (hnk2 : nbok k 0 21 2 = true)
    (hew1 : (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hew2 : t2 w 0 = false) (hnw0 : nbok w 0 21 0 = true)
    (hnw1 : nbok w 0 21 1 = true) (hnw2 : nbok w 0 21 2 = true) :
    profNK (grp (p2b w) L1) (grp (p2b k) L1) (grp (q3v w) L1) (grp (q3v k) L1) := by
  rw [sP2w_1 w k, sP2k_1 w k, sQ3w_1 w k, sQ3k_1 w k]
  rcases pairs1 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomk0 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h1 49) (h3w 21) (h3k 21) (h4y 21 0) (h4y 21 1) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk1 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h1 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4x 12 1) (h4x 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4y 16 1) (h4y 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h1 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4x 12 0) (h4x 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4y 17 1) (h4y 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk3 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h1 18) (h3w 12) (h3k 12) (h4x 12 0) (h4x 12 1) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4y 20 1) (h4y 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk4 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h1 19) (h3w 13) (h3k 13) (h4x 13 1) (h4x 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4y 15 1) (h4y 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk5 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h1 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4y 16 0) (h4y 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4x 13 0) (h4x 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk6 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h1 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4y 17 0) (h4y 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4x 13 0) (h4x 13 1) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk7 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h1 22) (h3w 14) (h3k 14) (h4x 14 1) (h4x 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4y 15 0) (h4y 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk8 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h1 23) (h3w 16) (h3k 16) (h4y 16 0) (h4y 16 1) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4x 14 0) (h4x 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk9 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h1 24) (h3w 17) (h3k 17) (h4y 17 0) (h4y 17 1) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4x 14 0) (h4x 14 1) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk10 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h1 19) (h3w 13) (h3k 13) (h4y 13 1) (h4y 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4x 15 1) (h4x 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk11 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h1 22) (h3w 14) (h3k 14) (h4y 14 1) (h4y 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h4x 15 0) (h4x 15 2) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk12 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h1 25) (h3w 15) (h3k 15) (h4x 15 0) (h4x 15 1) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4y 22 1) (h4y 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk13 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h1 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4y 12 1) (h4y 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4x 16 1) (h4x 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk14 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h1 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h4x 16 0) (h4x 16 2) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4y 13 0) (h4y 13 2) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk15 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h1 23) (h3w 16) (h3k 16) (h4x 16 0) (h4x 16 1) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4y 14 0) (h4y 14 2) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk16 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h1 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (h4y 12 0) (h4y 12 2) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4x 17 1) (h4x 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk17 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h1 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h4x 17 0) (h4x 17 2) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h4y 13 0) (h4y 13 1) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk18 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h1 24) (h3w 17) (h3k 17) (h4x 17 0) (h4x 17 1) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h4y 14 0) (h4y 14 1) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk19 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h1 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4y 20 0) (h4y 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4x 18 1) (h4x 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk20 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h1 27) (h3w 18) (h3k 18) (h4x 18 0) (h4x 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4y 21 1) (h4y 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk21 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h1 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4y 22 0) (h4y 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4x 18 0) (h4x 18 1) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk22 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h1 29) (h3w 20) (h3k 20) (h4y 20 0) (h4y 20 1) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4x 19 1) (h4x 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk23 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h1 30) (h3w 19) (h3k 19) (h4x 19 0) (h4x 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4y 21 0) (h4y 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk24 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h1 31) (h3w 22) (h3k 22) (h4y 22 0) (h4y 22 1) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4x 19 0) (h4x 19 1) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk25 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h1 18) (h3w 12) (h3k 12) (h4y 12 0) (h4y 12 1) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4x 20 1) (h4x 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk26 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h1 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h4x 20 0) (h4x 20 2) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4y 18 1) (h4y 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk27 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h1 29) (h3w 20) (h3k 20) (h4x 20 0) (h4x 20 1) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4y 19 1) (h4y 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk28 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h1 49) (h3w 21) (h3k 21) (h4x 21 0) (h4x 21 1) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk29 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h1 27) (h3w 18) (h3k 18) (h4y 18 0) (h4y 18 2) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4x 21 1) (h4x 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk30 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h1 30) (h3w 19) (h3k 19) (h4y 19 0) (h4y 19 2) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h4x 21 0) (h4x 21 2) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk31 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h1 25) (h3w 15) (h3k 15) (h4y 15 0) (h4y 15 1) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4x 22 1) (h4x 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk32 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h1 28) (w 31) (k 31) (h2 31) (h3w 22) (h3k 22) (h4x 22 0) (h4x 22 2) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h4y 18 0) (h4y 18 1) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)
  · exact npAtomk33 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 21 0) hnk0 (nbok k 0 21 1) hnk1 (nbok k 0 21 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 21 0) hnw0 (nbok w 0 21 1) hnw1 (nbok w 0 21 2) hnw2 (w 16) (k 16) (h2 16) (w 17) (k 17) (h2 17) (w 18) (k 18) (h2 18) (h3w 12) (h3k 12) (w 20) (k 20) (h2 20) (w 23) (k 23) (h2 23) (h3w 16) (h3k 16) (h5w 16) (h5k 16) (w 21) (k 21) (h2 21) (w 24) (k 24) (h2 24) (h3w 17) (h3k 17) (h5w 17) (h5k 17) (w 19) (k 19) (h2 19) (h3w 13) (h3k 13) (h5w 20) (h5k 20) (h5w 21) (h5k 21) (w 22) (k 22) (h2 22) (h3w 14) (h3k 14) (h5w 23) (h5k 23) (h5w 24) (h5k 24) (w 25) (k 25) (h2 25) (h3w 15) (h3k 15) (h5w 19) (h5k 19) (h5w 22) (h5k 22) (w 26) (k 26) (h2 26) (w 29) (k 29) (h2 29) (h3w 20) (h3k 20) (h5w 18) (h5k 18) (w 28) (k 28) (h2 28) (w 31) (k 31) (h1 31) (h3w 22) (h3k 22) (h4x 22 0) (h4x 22 1) (h5w 25) (h5k 25) (w 27) (k 27) (h2 27) (h3w 18) (h3k 18) (h5w 26) (h5k 26) (h5w 28) (h5k 28) (w 30) (k 30) (h2 30) (h3w 19) (h3k 19) (h4y 19 0) (h4y 19 1) (h5w 29) (h5k 29) (h5w 31) (h5k 31) (w 49) (k 49) (h2 49) (h3w 21) (h3k 21) (h5w 27) (h5k 27) (h5w 30) (h5k 30) (h5w 49) (h5k 49)

set_option maxHeartbeats 0 in
theorem npk2 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 2 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hek1 : t1 k 0 = false) (hek2 : t2 k 0 = true) (hnk0 : nbok k 0 32 0 = true)
    (hnk1 : nbok k 0 32 1 = true) (hnk2 : nbok k 0 32 2 = true)
    (hew1 : (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true)
    (hew2 : t2 w 0 = false) (hnw0 : nbok w 0 32 0 = true)
    (hnw1 : nbok w 0 32 1 = true) (hnw2 : nbok w 0 32 2 = true) :
    profNK (grp (p2b w) L2) (grp (p2b k) L2) (grp (q3v w) L2) (grp (q3v k) L2) := by
  rw [sP2w_2 w k, sP2k_2 w k, sQ3w_2 w k, sQ3k_2 w k]
  rcases pairs2 x y hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact npAtomk0 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h1 50) (h3w 32) (h3k 32) (h4y 32 0) (h4y 32 1) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk1 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h1 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4x 23 1) (h4x 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4y 27 1) (h4y 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk2 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h1 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4x 23 0) (h4x 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4y 28 1) (h4y 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk3 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h1 34) (h3w 23) (h3k 23) (h4x 23 0) (h4x 23 1) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4y 31 1) (h4y 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk4 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h1 35) (h3w 24) (h3k 24) (h4x 24 1) (h4x 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4y 26 1) (h4y 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk5 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h1 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4y 27 0) (h4y 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4x 24 0) (h4x 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk6 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h1 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4y 28 0) (h4y 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4x 24 0) (h4x 24 1) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk7 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h1 38) (h3w 25) (h3k 25) (h4x 25 1) (h4x 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4y 26 0) (h4y 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk8 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h1 39) (h3w 27) (h3k 27) (h4y 27 0) (h4y 27 1) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4x 25 0) (h4x 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk9 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h1 40) (h3w 28) (h3k 28) (h4y 28 0) (h4y 28 1) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4x 25 0) (h4x 25 1) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk10 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h1 35) (h3w 24) (h3k 24) (h4y 24 1) (h4y 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4x 26 1) (h4x 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk11 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h1 38) (h3w 25) (h3k 25) (h4y 25 1) (h4y 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h4x 26 0) (h4x 26 2) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk12 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h1 41) (h3w 26) (h3k 26) (h4x 26 0) (h4x 26 1) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4y 33 1) (h4y 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk13 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h1 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4y 23 1) (h4y 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4x 27 1) (h4x 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk14 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h1 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h4x 27 0) (h4x 27 2) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4y 24 0) (h4y 24 2) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk15 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h1 39) (h3w 27) (h3k 27) (h4x 27 0) (h4x 27 1) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4y 25 0) (h4y 25 2) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk16 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h1 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (h4y 23 0) (h4y 23 2) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4x 28 1) (h4x 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk17 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h1 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h4x 28 0) (h4x 28 2) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h4y 24 0) (h4y 24 1) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk18 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h1 40) (h3w 28) (h3k 28) (h4x 28 0) (h4x 28 1) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h4y 25 0) (h4y 25 1) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk19 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h1 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4y 31 0) (h4y 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4x 29 1) (h4x 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk20 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h1 43) (h3w 29) (h3k 29) (h4x 29 0) (h4x 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4y 32 1) (h4y 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk21 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h1 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4y 33 0) (h4y 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4x 29 0) (h4x 29 1) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk22 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h1 45) (h3w 31) (h3k 31) (h4y 31 0) (h4y 31 1) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4x 30 1) (h4x 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk23 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h1 46) (h3w 30) (h3k 30) (h4x 30 0) (h4x 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4y 32 0) (h4y 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk24 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h1 47) (h3w 33) (h3k 33) (h4y 33 0) (h4y 33 1) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4x 30 0) (h4x 30 1) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk25 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h1 34) (h3w 23) (h3k 23) (h4y 23 0) (h4y 23 1) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4x 31 1) (h4x 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk26 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h1 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h4x 31 0) (h4x 31 2) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4y 29 1) (h4y 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk27 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h1 45) (h3w 31) (h3k 31) (h4x 31 0) (h4x 31 1) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4y 30 1) (h4y 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk28 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h1 50) (h3w 32) (h3k 32) (h4x 32 0) (h4x 32 1) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk29 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h1 43) (h3w 29) (h3k 29) (h4y 29 0) (h4y 29 2) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4x 32 1) (h4x 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk30 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h1 46) (h3w 30) (h3k 30) (h4y 30 0) (h4y 30 2) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h4x 32 0) (h4x 32 2) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk31 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h1 41) (h3w 26) (h3k 26) (h4y 26 0) (h4y 26 1) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4x 33 1) (h4x 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk32 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h1 44) (w 47) (k 47) (h2 47) (h3w 33) (h3k 33) (h4x 33 0) (h4x 33 2) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h4y 29 0) (h4y 29 1) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)
  · exact npAtomk33 (t1 k 0) hek1 (t2 k 0) hek2 (nbok k 0 32 0) hnk0 (nbok k 0 32 1) hnk1 (nbok k 0 32 2) hnk2 (t1 w 0) hew1 (t2 w 0) hew2 (nbok w 0 32 0) hnw0 (nbok w 0 32 1) hnw1 (nbok w 0 32 2) hnw2 (w 32) (k 32) (h2 32) (w 33) (k 33) (h2 33) (w 34) (k 34) (h2 34) (h3w 23) (h3k 23) (w 36) (k 36) (h2 36) (w 39) (k 39) (h2 39) (h3w 27) (h3k 27) (h5w 32) (h5k 32) (w 37) (k 37) (h2 37) (w 40) (k 40) (h2 40) (h3w 28) (h3k 28) (h5w 33) (h5k 33) (w 35) (k 35) (h2 35) (h3w 24) (h3k 24) (h5w 36) (h5k 36) (h5w 37) (h5k 37) (w 38) (k 38) (h2 38) (h3w 25) (h3k 25) (h5w 39) (h5k 39) (h5w 40) (h5k 40) (w 41) (k 41) (h2 41) (h3w 26) (h3k 26) (h5w 35) (h5k 35) (h5w 38) (h5k 38) (w 42) (k 42) (h2 42) (w 45) (k 45) (h2 45) (h3w 31) (h3k 31) (h5w 34) (h5k 34) (w 44) (k 44) (h2 44) (w 47) (k 47) (h1 47) (h3w 33) (h3k 33) (h4x 33 0) (h4x 33 1) (h5w 41) (h5k 41) (w 43) (k 43) (h2 43) (h3w 29) (h3k 29) (h5w 42) (h5k 42) (h5w 44) (h5k 44) (w 46) (k 46) (h2 46) (h3w 30) (h3k 30) (h4y 30 0) (h4y 30 1) (h5w 45) (h5k 45) (h5w 47) (h5k 47) (w 50) (k 50) (h2 50) (h3w 32) (h3k 32) (h5w 43) (h5k 43) (h5w 46) (h5k 46) (h5w 50) (h5k 50)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem centreAtom0 :
    ∀ (x : Fin 34),
    ∀ (y : Fin 34),
    cls 0 x y = true →
    ∀ (w48 k48 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w48) && (!k48))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w48 && (!k48)) || ((!w48) && k48))) = true →
    ∀ (w49 k49 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w49) && (!k49))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w49 && (!k49)) || ((!w49) && k49))) = true →
    ∀ (w50 k50 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w50) && (!k50))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w50 && (!k50)) || ((!w50) && k50))) = true →
    (!(all3 w48 w49 w50)) = true →
    (!(all3 k48 k49 k50)) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w48) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w49) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w50) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k48) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k49) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k50) = true →
    ∀ (tw1 : Bool),
    ((!w49) || tw1) = true →
    ((!w49) || (!((ex1 w48 w49 w50) && tw1))) = true →
    ∀ (tk1 : Bool),
    ((!k49) || tk1) = true →
    ((!k49) || (!((ex1 k48 k49 k50) && tk1))) = true →
    ∀ (tw2 : Bool),
    ((!w50) || tw2) = true →
    ((!w50) || (!((ex1 w48 w49 w50) && tw2))) = true →
    ∀ (tk2 : Bool),
    ((!k50) || tk2) = true →
    ((!k50) || (!((ex1 k48 k49 k50) && tk2))) = true →
    ∀ (tw0 tk0 : Bool),
    ((w49 = true ∧
      w50 = true ∧
      w48 = false ∧
      (ex1 w48 w49 w50) = false ∧
      (ex2 w48 w49 w50) = true ∧
      (ex2 k48 k49 k50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!k50) || tk2)) = true ∧
      (((ex1 k48 k49 k50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 k48 k49 k50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = false ∧
      tw1 = true ∧
      tw2 = true) ∨
    (k49 = true ∧
      k50 = true ∧
      k48 = false ∧
      (ex1 k48 k49 k50) = false ∧
      (ex2 k48 k49 k50) = true ∧
      (ex2 w48 w49 w50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!w50) || tw2)) = true ∧
      (((ex1 w48 w49 w50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 w48 w49 w50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = false ∧
      tk1 = true ∧
      tk2 = true)) := by
  decide +kernel

theorem centre0 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 0 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hpw1 : (!w 49 || t1 w 21) = true) (hpk1 : (!k 49 || t1 k 21) = true)
    (hpw2 : (!w 50 || t1 w 32) = true) (hpk2 : (!k 50 || t1 k 32) = true) :
    (w 49 = true ∧
      w 50 = true ∧
      w 48 = false ∧
      t1 w 0 = false ∧
      t2 w 0 = true ∧
      t2 k 0 = false ∧
      nbok w 0 10 0 = true ∧
      nbok w 0 10 1 = true ∧
      nbok w 0 10 2 = true ∧
      nbok w 0 21 0 = true ∧
      nbok w 0 21 1 = true ∧
      nbok w 0 21 2 = true ∧
      nbok w 0 32 0 = true ∧
      nbok w 0 32 1 = true ∧
      nbok w 0 32 2 = true ∧
      nbok k 0 10 0 = true ∧
      nbok k 0 10 1 = true ∧
      nbok k 0 10 2 = true ∧
      (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b w 0 = true ∧
      p2b k 0 = false ∧
      t1 w 21 = true ∧
      t1 w 32 = true) ∨
    (k 49 = true ∧
      k 50 = true ∧
      k 48 = false ∧
      t1 k 0 = false ∧
      t2 k 0 = true ∧
      t2 w 0 = false ∧
      nbok k 0 10 0 = true ∧
      nbok k 0 10 1 = true ∧
      nbok k 0 10 2 = true ∧
      nbok k 0 21 0 = true ∧
      nbok k 0 21 1 = true ∧
      nbok k 0 21 2 = true ∧
      nbok k 0 32 0 = true ∧
      nbok k 0 32 1 = true ∧
      nbok k 0 32 2 = true ∧
      nbok w 0 10 0 = true ∧
      nbok w 0 10 1 = true ∧
      nbok w 0 10 2 = true ∧
      (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b k 0 = true ∧
      p2b w 0 = false ∧
      t1 k 21 = true ∧
      t1 k 32 = true) :=
  centreAtom0 x y hc (w 48) (k 48) (h1 48) (h2 48) (w 49) (k 49) (h1 49) (h2 49) (w 50) (k 50) (h1 50) (h2 50) (h3w 0) (h3k 0) (h4x 0 0) (h4x 0 1) (h4x 0 2) (h4y 0 0) (h4y 0 1) (h4y 0 2) (t1 w 21) hpw1 (h5w 49) (t1 k 21) hpk1 (h5k 49) (t1 w 32) hpw2 (h5w 50) (t1 k 32) hpk2 (h5k 50) (t1 w 10) (t1 k 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem centreAtom1 :
    ∀ (x : Fin 34),
    ∀ (y : Fin 34),
    cls 1 x y = true →
    ∀ (w48 k48 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w48) && (!k48))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w48 && (!k48)) || ((!w48) && k48))) = true →
    ∀ (w49 k49 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w49) && (!k49))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w49 && (!k49)) || ((!w49) && k49))) = true →
    ∀ (w50 k50 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w50) && (!k50))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w50 && (!k50)) || ((!w50) && k50))) = true →
    (!(all3 w48 w49 w50)) = true →
    (!(all3 k48 k49 k50)) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w48) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w49) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w50) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k48) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k49) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k50) = true →
    ∀ (tw0 : Bool),
    ((!w48) || tw0) = true →
    ((!w48) || (!((ex1 w48 w49 w50) && tw0))) = true →
    ∀ (tk0 : Bool),
    ((!k48) || tk0) = true →
    ((!k48) || (!((ex1 k48 k49 k50) && tk0))) = true →
    ∀ (tw2 : Bool),
    ((!w50) || tw2) = true →
    ((!w50) || (!((ex1 w48 w49 w50) && tw2))) = true →
    ∀ (tk2 : Bool),
    ((!k50) || tk2) = true →
    ((!k50) || (!((ex1 k48 k49 k50) && tk2))) = true →
    ∀ (tw1 tk1 : Bool),
    ((w48 = true ∧
      w50 = true ∧
      w49 = false ∧
      (ex1 w48 w49 w50) = false ∧
      (ex2 w48 w49 w50) = true ∧
      (ex2 k48 k49 k50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!k50) || tk2)) = true ∧
      (((ex1 k48 k49 k50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 k48 k49 k50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = false ∧
      tw0 = true ∧
      tw2 = true) ∨
    (k48 = true ∧
      k50 = true ∧
      k49 = false ∧
      (ex1 k48 k49 k50) = false ∧
      (ex2 k48 k49 k50) = true ∧
      (ex2 w48 w49 w50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!w50) || tw2)) = true ∧
      (((ex1 w48 w49 w50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 w48 w49 w50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = false ∧
      tk0 = true ∧
      tk2 = true)) := by
  decide +kernel

theorem centre1 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 1 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hpw0 : (!w 48 || t1 w 10) = true) (hpk0 : (!k 48 || t1 k 10) = true)
    (hpw2 : (!w 50 || t1 w 32) = true) (hpk2 : (!k 50 || t1 k 32) = true) :
    (w 48 = true ∧
      w 50 = true ∧
      w 49 = false ∧
      t1 w 0 = false ∧
      t2 w 0 = true ∧
      t2 k 0 = false ∧
      nbok w 0 10 0 = true ∧
      nbok w 0 10 1 = true ∧
      nbok w 0 10 2 = true ∧
      nbok w 0 21 0 = true ∧
      nbok w 0 21 1 = true ∧
      nbok w 0 21 2 = true ∧
      nbok w 0 32 0 = true ∧
      nbok w 0 32 1 = true ∧
      nbok w 0 32 2 = true ∧
      nbok k 0 21 0 = true ∧
      nbok k 0 21 1 = true ∧
      nbok k 0 21 2 = true ∧
      (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b w 0 = true ∧
      p2b k 0 = false ∧
      t1 w 10 = true ∧
      t1 w 32 = true) ∨
    (k 48 = true ∧
      k 50 = true ∧
      k 49 = false ∧
      t1 k 0 = false ∧
      t2 k 0 = true ∧
      t2 w 0 = false ∧
      nbok k 0 10 0 = true ∧
      nbok k 0 10 1 = true ∧
      nbok k 0 10 2 = true ∧
      nbok k 0 21 0 = true ∧
      nbok k 0 21 1 = true ∧
      nbok k 0 21 2 = true ∧
      nbok k 0 32 0 = true ∧
      nbok k 0 32 1 = true ∧
      nbok k 0 32 2 = true ∧
      nbok w 0 21 0 = true ∧
      nbok w 0 21 1 = true ∧
      nbok w 0 21 2 = true ∧
      (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b k 0 = true ∧
      p2b w 0 = false ∧
      t1 k 10 = true ∧
      t1 k 32 = true) :=
  centreAtom1 x y hc (w 48) (k 48) (h1 48) (h2 48) (w 49) (k 49) (h1 49) (h2 49) (w 50) (k 50) (h1 50) (h2 50) (h3w 0) (h3k 0) (h4x 0 0) (h4x 0 1) (h4x 0 2) (h4y 0 0) (h4y 0 1) (h4y 0 2) (t1 w 10) hpw0 (h5w 48) (t1 k 10) hpk0 (h5k 48) (t1 w 32) hpw2 (h5w 50) (t1 k 32) hpk2 (h5k 50) (t1 w 21) (t1 k 21)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem centreAtom2 :
    ∀ (x : Fin 34),
    ∀ (y : Fin 34),
    cls 2 x y = true →
    ∀ (w48 k48 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w48) && (!k48))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w48 && (!k48)) || ((!w48) && k48))) = true →
    ∀ (w49 k49 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w49) && (!k49))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w49 && (!k49)) || ((!w49) && k49))) = true →
    ∀ (w50 k50 : Bool),
    ((!(((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || ((!w50) && (!k50))) = true →
    ((((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y)))) || ((w50 && (!k50)) || ((!w50) && k50))) = true →
    (!(all3 w48 w49 w50)) = true →
    (!(all3 k48 k49 k50)) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w48) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w49) = true →
    (((!(decide ((0 : Fin 34) = x))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || w50) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((10 : Fin 34) = y))) || ((decide ((10 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k48) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((21 : Fin 34) = y))) || ((decide ((21 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k49) = true →
    (((!(decide ((0 : Fin 34) = y))) || (((decide ((0 : Fin 34) = x)) && (decide ((32 : Fin 34) = y))) || ((decide ((32 : Fin 34) = x)) && (decide ((0 : Fin 34) = y))))) || k50) = true →
    ∀ (tw0 : Bool),
    ((!w48) || tw0) = true →
    ((!w48) || (!((ex1 w48 w49 w50) && tw0))) = true →
    ∀ (tk0 : Bool),
    ((!k48) || tk0) = true →
    ((!k48) || (!((ex1 k48 k49 k50) && tk0))) = true →
    ∀ (tw1 : Bool),
    ((!w49) || tw1) = true →
    ((!w49) || (!((ex1 w48 w49 w50) && tw1))) = true →
    ∀ (tk1 : Bool),
    ((!k49) || tk1) = true →
    ((!k49) || (!((ex1 k48 k49 k50) && tk1))) = true →
    ∀ (tw2 tk2 : Bool),
    ((w48 = true ∧
      w49 = true ∧
      w50 = false ∧
      (ex1 w48 w49 w50) = false ∧
      (ex2 w48 w49 w50) = true ∧
      (ex2 k48 k49 k50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!w50) || tw2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!k50) || tk2)) = true ∧
      (((ex1 k48 k49 k50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 k48 k49 k50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = false ∧
      tw0 = true ∧
      tw1 = true) ∨
    (k48 = true ∧
      k49 = true ∧
      k50 = false ∧
      (ex1 k48 k49 k50) = false ∧
      (ex2 k48 k49 k50) = true ∧
      (ex2 w48 w49 w50) = false ∧
      ((decide ((10 : Fin 34) = (10 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (10 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (10 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (21 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (21 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (21 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!k48) || tk0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!k49) || tk1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!k50) || tk2)) = true ∧
      ((decide ((10 : Fin 34) = (32 : Fin 34))) || ((!w48) || tw0)) = true ∧
      ((decide ((21 : Fin 34) = (32 : Fin 34))) || ((!w49) || tw1)) = true ∧
      ((decide ((32 : Fin 34) = (32 : Fin 34))) || ((!w50) || tw2)) = true ∧
      (((ex1 w48 w49 w50) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(ex1 w48 w49 w50)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      ((((ex2 k48 k49 k50) && ((!k48) || tk0)) && ((!k49) || tk1)) && ((!k50) || tk2)) = true ∧
      ((((ex2 w48 w49 w50) && ((!w48) || tw0)) && ((!w49) || tw1)) && ((!w50) || tw2)) = false ∧
      tk0 = true ∧
      tk1 = true)) := by
  decide +kernel

theorem centre2 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 2 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (hpw0 : (!w 48 || t1 w 10) = true) (hpk0 : (!k 48 || t1 k 10) = true)
    (hpw1 : (!w 49 || t1 w 21) = true) (hpk1 : (!k 49 || t1 k 21) = true) :
    (w 48 = true ∧
      w 49 = true ∧
      w 50 = false ∧
      t1 w 0 = false ∧
      t2 w 0 = true ∧
      t2 k 0 = false ∧
      nbok w 0 10 0 = true ∧
      nbok w 0 10 1 = true ∧
      nbok w 0 10 2 = true ∧
      nbok w 0 21 0 = true ∧
      nbok w 0 21 1 = true ∧
      nbok w 0 21 2 = true ∧
      nbok w 0 32 0 = true ∧
      nbok w 0 32 1 = true ∧
      nbok w 0 32 2 = true ∧
      nbok k 0 32 0 = true ∧
      nbok k 0 32 1 = true ∧
      nbok k 0 32 2 = true ∧
      (((t1 k 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 k 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b w 0 = true ∧
      p2b k 0 = false ∧
      t1 w 10 = true ∧
      t1 w 21 = true) ∨
    (k 48 = true ∧
      k 49 = true ∧
      k 50 = false ∧
      t1 k 0 = false ∧
      t2 k 0 = true ∧
      t2 w 0 = false ∧
      nbok k 0 10 0 = true ∧
      nbok k 0 10 1 = true ∧
      nbok k 0 10 2 = true ∧
      nbok k 0 21 0 = true ∧
      nbok k 0 21 1 = true ∧
      nbok k 0 21 2 = true ∧
      nbok k 0 32 0 = true ∧
      nbok k 0 32 1 = true ∧
      nbok k 0 32 2 = true ∧
      nbok w 0 32 0 = true ∧
      nbok w 0 32 1 = true ∧
      nbok w 0 32 2 = true ∧
      (((t1 w 0) && ((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))) || ((!(t1 w 0)) && (!((!(decide ((0 : Fin 34) = x))) && (!(decide ((0 : Fin 34) = y))))))) = true ∧
      p2b k 0 = true ∧
      p2b w 0 = false ∧
      t1 k 10 = true ∧
      t1 k 21 = true) :=
  centreAtom2 x y hc (w 48) (k 48) (h1 48) (h2 48) (w 49) (k 49) (h1 49) (h2 49) (w 50) (k 50) (h1 50) (h2 50) (h3w 0) (h3k 0) (h4x 0 0) (h4x 0 1) (h4x 0 2) (h4y 0 0) (h4y 0 1) (h4y 0 2) (t1 w 10) hpw0 (h5w 48) (t1 k 10) hpk0 (h5k 48) (t1 w 21) hpw1 (h5w 49) (t1 k 21) hpk1 (h5k 49) (t1 w 32) (t1 k 32)

set_option maxHeartbeats 0 in
theorem case0 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 0 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (h6 : (bif p2b w 0 then 1#8 else 0#8) + (grp (p2b w) L0 + (grp (p2b w) L1 + grp (p2b w) L2)) =
      (bif p2b k 0 then 1#8 else 0#8) + (grp (p2b k) L0 + (grp (p2b k) L1 + grp (p2b k) L2)))
    (h7 : (bif q3v w 0 then 1#8 else 0#8) + (grp (q3v w) L0 + (grp (q3v w) L1 + grp (q3v w) L2)) =
      (bif q3v k 0 then 1#8 else 0#8) + (grp (q3v k) L0 + (grp (q3v k) L1 + grp (q3v k) L2))) :
    False := by
  have hxor : ∀ i, inE 0 i = false → ((w i && !k i) || (!w i && k i)) = true := by
    intro i hi
    have h := h2 i
    unfold g2 at h
    rw [remF0 x y hc i hi] at h
    exact h
  have hxa : ∀ i, inE 1 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj10 i hi)
  have hxb : ∀ i, inE 2 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj20 i hi)
  have pw1 := plainw1 w k hxa h3w h3k h5w h5k
  have pk1 := plaink1 w k hxa h3w h3k h5w h5k
  have pw2 := plainw2 w k hxb h3w h3k h5w h5k
  have pk2 := plaink2 w k hxb h3w h3k h5w h5k
  rcases centre0 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k (bimp fun h => (pw1 h).1) (bimp fun h => (pk1 h).1)
      (bimp fun h => (pw2 h).1) (bimp fun h => (pk2 h).1) with
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩ | ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩
  · -- the two plain bridges are white
    have qa := (pw1 f0).2 f3 f4 f9 f10 f11 f5
    have qb := (pw2 f1).2 f3 f4 f12 f13 f14 f5
    have qc := npw0 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f6 f7 f8 f18 f5 f15 f16 f17
    have q0x : q3v w 0 = false := q3v_eq_false w 0 (pre3 (v := 0) (j := 0) f2) (pre1 (v := 0) (j := 1) f21) (pre1 (v := 0) (j := 2) f22)
    have q0y : q3v k 0 = false := q3v_eq_false k 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide
  · -- the two plain bridges are black
    have qa := (pk1 f0).2 f3 f4 f9 f10 f11 f5
    have qb := (pk2 f1).2 f3 f4 f12 f13 f14 f5
    have qc := npk0 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f6 f7 f8 f18 f5 f15 f16 f17
    have q0x : q3v k 0 = false := q3v_eq_false k 0 (pre3 (v := 0) (j := 0) f2) (pre1 (v := 0) (j := 1) f21) (pre1 (v := 0) (j := 2) f22)
    have q0y : q3v w 0 = false := q3v_eq_false w 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide

set_option maxHeartbeats 0 in
theorem case1 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 1 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (h6 : (bif p2b w 0 then 1#8 else 0#8) + (grp (p2b w) L0 + (grp (p2b w) L1 + grp (p2b w) L2)) =
      (bif p2b k 0 then 1#8 else 0#8) + (grp (p2b k) L0 + (grp (p2b k) L1 + grp (p2b k) L2)))
    (h7 : (bif q3v w 0 then 1#8 else 0#8) + (grp (q3v w) L0 + (grp (q3v w) L1 + grp (q3v w) L2)) =
      (bif q3v k 0 then 1#8 else 0#8) + (grp (q3v k) L0 + (grp (q3v k) L1 + grp (q3v k) L2))) :
    False := by
  have hxor : ∀ i, inE 1 i = false → ((w i && !k i) || (!w i && k i)) = true := by
    intro i hi
    have h := h2 i
    unfold g2 at h
    rw [remF1 x y hc i hi] at h
    exact h
  have hxa : ∀ i, inE 0 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj01 i hi)
  have hxb : ∀ i, inE 2 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj21 i hi)
  have pw0 := plainw0 w k hxa h3w h3k h5w h5k
  have pk0 := plaink0 w k hxa h3w h3k h5w h5k
  have pw2 := plainw2 w k hxb h3w h3k h5w h5k
  have pk2 := plaink2 w k hxb h3w h3k h5w h5k
  rcases centre1 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k (bimp fun h => (pw0 h).1) (bimp fun h => (pk0 h).1)
      (bimp fun h => (pw2 h).1) (bimp fun h => (pk2 h).1) with
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩ | ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩
  · -- the two plain bridges are white
    have qa := (pw0 f0).2 f3 f4 f6 f7 f8 f5
    have qb := (pw2 f1).2 f3 f4 f12 f13 f14 f5
    have qc := npw1 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f9 f10 f11 f18 f5 f15 f16 f17
    have q0x : q3v w 0 = false := q3v_eq_false w 0 (pre1 (v := 0) (j := 0) f21) (pre3 (v := 0) (j := 1) f2) (pre1 (v := 0) (j := 2) f22)
    have q0y : q3v k 0 = false := q3v_eq_false k 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide
  · -- the two plain bridges are black
    have qa := (pk0 f0).2 f3 f4 f6 f7 f8 f5
    have qb := (pk2 f1).2 f3 f4 f12 f13 f14 f5
    have qc := npk1 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f9 f10 f11 f18 f5 f15 f16 f17
    have q0x : q3v k 0 = false := q3v_eq_false k 0 (pre1 (v := 0) (j := 0) f21) (pre3 (v := 0) (j := 1) f2) (pre1 (v := 0) (j := 2) f22)
    have q0y : q3v w 0 = false := q3v_eq_false w 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide

set_option maxHeartbeats 0 in
theorem case2 (w k : Fin 51 → Bool) (x y : Fin 34) (hc : cls 2 x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (h6 : (bif p2b w 0 then 1#8 else 0#8) + (grp (p2b w) L0 + (grp (p2b w) L1 + grp (p2b w) L2)) =
      (bif p2b k 0 then 1#8 else 0#8) + (grp (p2b k) L0 + (grp (p2b k) L1 + grp (p2b k) L2)))
    (h7 : (bif q3v w 0 then 1#8 else 0#8) + (grp (q3v w) L0 + (grp (q3v w) L1 + grp (q3v w) L2)) =
      (bif q3v k 0 then 1#8 else 0#8) + (grp (q3v k) L0 + (grp (q3v k) L1 + grp (q3v k) L2))) :
    False := by
  have hxor : ∀ i, inE 2 i = false → ((w i && !k i) || (!w i && k i)) = true := by
    intro i hi
    have h := h2 i
    unfold g2 at h
    rw [remF2 x y hc i hi] at h
    exact h
  have hxa : ∀ i, inE 0 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj02 i hi)
  have hxb : ∀ i, inE 1 i = true → ((w i && !k i) || (!w i && k i)) = true :=
    fun i hi => hxor i (disj12 i hi)
  have pw0 := plainw0 w k hxa h3w h3k h5w h5k
  have pk0 := plaink0 w k hxa h3w h3k h5w h5k
  have pw1 := plainw1 w k hxb h3w h3k h5w h5k
  have pk1 := plaink1 w k hxb h3w h3k h5w h5k
  rcases centre2 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k (bimp fun h => (pw0 h).1) (bimp fun h => (pk0 h).1)
      (bimp fun h => (pw1 h).1) (bimp fun h => (pk1 h).1) with
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩ | ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩
  · -- the two plain bridges are white
    have qa := (pw0 f0).2 f3 f4 f6 f7 f8 f5
    have qb := (pw1 f1).2 f3 f4 f9 f10 f11 f5
    have qc := npw2 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f12 f13 f14 f18 f5 f15 f16 f17
    have q0x : q3v w 0 = false := q3v_eq_false w 0 (pre1 (v := 0) (j := 0) f21) (pre1 (v := 0) (j := 1) f22) (pre3 (v := 0) (j := 2) f2)
    have q0y : q3v k 0 = false := q3v_eq_false k 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide
  · -- the two plain bridges are black
    have qa := (pk0 f0).2 f3 f4 f6 f7 f8 f5
    have qb := (pk1 f1).2 f3 f4 f9 f10 f11 f5
    have qc := npk2 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k f3 f4 f12 f13 f14 f18 f5 f15 f16 f17
    have q0x : q3v k 0 = false := q3v_eq_false k 0 (pre1 (v := 0) (j := 0) f21) (pre1 (v := 0) (j := 1) f22) (pre3 (v := 0) (j := 2) f2)
    have q0y : q3v w 0 = false := q3v_eq_false w 0 (pre2 (v := 0) (j := 0) f5) (pre2 (v := 0) (j := 1) f5) (pre2 (v := 0) (j := 2) f5)
    rw [f19, f20] at h6
    rw [q0x, q0y] at h7
    rcases qa with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases qb with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    rcases qc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;>
    · rw [a1, a2, b1, b2, c1, c2] at h6
      rw [a3, a4, b3, b4, c3, c4] at h7
      revert h6 h7
      decide

/-- The Boolean core (kernel-checked): the local constraints and the two count equalities are
inconsistent. -/
theorem core2 (w k : Fin 51 → Bool) (x y : Fin 34) (hxy : adjB x y = true)
    (h1 : ∀ i, g1 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h2 : ∀ i, g2 w k (fun v => decide (v = x)) (fun v => decide (v = y)) i = true)
    (h3w : ∀ v, (!t3 w v) = true) (h3k : ∀ v, (!t3 k v) = true)
    (h4x : ∀ v j, g4x w (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h4y : ∀ v j, g4y k (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true)
    (h5w : ∀ i, g5 w i = true) (h5k : ∀ i, g5 k i = true)
    (h6 : bcount (p2b w) = bcount (p2b k)) (h7 : bcount (q3v w) = bcount (q3v k)) : False := by
  rw [bsplit (p2b w), bsplit (p2b k)] at h6
  rw [bsplit (q3v w), bsplit (q3v k)] at h7
  rcases cls_cases x y hxy with hc | hc | hc
  · exact case0 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k h6 h7
  · exact case1 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k h6 h7
  · exact case2 w k x y hc h1 h2 h3w h3k h4x h4y h5w h5k h6 h7


/-! ## From a strong Wormald colouring of `G34` to the Boolean constraints -/

section Bridge

variable {x y : Fin 34} {W B : SimpleGraph (Fin 34)}

theorem rem_iff (i : Fin 51) :
    rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = true ↔ s(ea i, eb i) = s(x, y) := by
  unfold rem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]
  tauto

theorem G34_adj_e (i : Fin 51) : G34.Adj (ea i) (eb i) := F_adj_e i

theorem G34_adj_nb (v : Fin 34) (j : Fin 3) : G34.Adj v (nb v j) := by
  rw [G34_adj]
  rcases j with ⟨_ | _ | _ | n, hj⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

theorem edge_ends (v : Fin 34) (j : Fin 3) : s(ea (ie v j), eb (ie v j)) = s(v, nb v j) := by
  rcases F_e v j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]

variable (hSW : IsSWColouring G34 x y W B)
include hSW

theorem bG1 (i : Fin 51) : g1 (bits W) (bits B) (fun v => decide (v = x)) (fun v => decide (v = y)) i
    = true := by
  obtain ⟨_, _, _, h4, _⟩ := hSW
  unfold g1
  by_cases hr : rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = true
  · have hs := (rem_iff i).mp hr
    have hn := mt (h4 (ea i) (eb i) (G34_adj_e i)).mp (not_not.mpr hs)
    rw [not_or] at hn
    have hw : bits W i = false := by unfold bits; simpa using hn.1
    have hb : bits B i = false := by unfold bits; simpa using hn.2
    rw [hw, hb]
    simp
  · simp only [Bool.not_eq_true] at hr
    rw [hr]
    rfl

theorem bG2 (i : Fin 51) : g2 (bits W) (bits B) (fun v => decide (v = x)) (fun v => decide (v = y)) i
    = true := by
  obtain ⟨_, _, _, h4, h5, _⟩ := hSW
  unfold g2
  by_cases hr : rem (fun v => decide (v = x)) (fun v => decide (v = y)) i = true
  · rw [hr]
    rfl
  · have hs : s(ea i, eb i) ≠ s(x, y) := fun h => hr ((rem_iff i).mpr h)
    have ho := (h4 (ea i) (eb i) (G34_adj_e i)).mpr hs
    have hd := h5 (ea i) (eb i)
    simp only [Bool.not_eq_true] at hr
    rw [hr]
    unfold bits
    rcases ho with h | h
    · have : ¬ B.Adj (ea i) (eb i) := fun h' => hd ⟨h, h'⟩
      simp [h, this]
    · have : ¬ W.Adj (ea i) (eb i) := fun h' => hd ⟨h', h⟩
      simp [h, this]

theorem bG3w (v : Fin 34) : (!t3 (bits W) v) = true := by
  obtain ⟨_, hW, _, _, _, hLW, _⟩ := hSW
  exact (deg_le_two hW v).mp (hLW.2 v)

theorem bG3k (v : Fin 34) : (!t3 (bits B) v) = true := by
  obtain ⟨_, _, hB, _, _, _, hLB, _⟩ := hSW
  exact (deg_le_two hB v).mp (hLB.2 v)

theorem bG4x (v : Fin 34) (j : Fin 3) :
    g4x (bits W) (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hx, _⟩ := hSW
  unfold g4x
  by_cases hv : v = x
  · by_cases hr : rem (fun z => decide (z = x)) (fun z => decide (z = y)) (ie v j) = true
    · rw [hr]
      simp
    · have hne : nb v j ≠ y := by
        intro hy
        apply hr
        rw [rem_iff, edge_ends, hy, hv]
      have := hx (nb v j) (by rw [← hv]; exact G34_adj_nb v j) hne
      rw [← hv, adj_nb] at this
      rw [this]
      simp
  · simp [hv]

theorem bG4y (v : Fin 34) (j : Fin 3) :
    g4y (bits B) (fun v => decide (v = x)) (fun v => decide (v = y)) v j = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hy⟩ := hSW
  unfold g4y
  by_cases hv : v = y
  · by_cases hr : rem (fun z => decide (z = x)) (fun z => decide (z = y)) (ie v j) = true
    · rw [hr]
      simp
    · have hne : nb v j ≠ x := by
        intro hx
        apply hr
        rw [rem_iff, edge_ends, hx, hv, Sym2.eq_swap]
      have := hy (nb v j) (by rw [← hv]; exact G34_adj_nb v j) hne
      rw [← hv, adj_nb] at this
      rw [this]
      simp
  · simp [hv]

theorem bG5w (i : Fin 51) : g5 (bits W) i = true := by
  obtain ⟨_, hW, _, _, _, _, _, _, hC, _⟩ := hSW
  unfold g5
  by_cases hw : bits W i = true
  · have hadj : W.Adj (ea i) (eb i) := by unfold bits at hw; simpa using hw
    rw [hw]
    cases h1 : t1 (bits W) (ea i) <;> cases h2 : t1 (bits W) (eb i)
    · rfl
    · rfl
    · rfl
    · exact (no_short W hC hadj ((deg_one hW _).mpr h1) ((deg_one hW _).mpr h2)).elim
  · simp only [Bool.not_eq_true] at hw
    rw [hw]
    rfl

theorem bG5k (i : Fin 51) : g5 (bits B) i = true := by
  obtain ⟨_, _, hW, _, _, _, _, _, _, hC, _⟩ := hSW
  unfold g5
  by_cases hw : bits B i = true
  · have hadj : B.Adj (ea i) (eb i) := by unfold bits at hw; simpa using hw
    rw [hw]
    cases h1 : t1 (bits B) (ea i) <;> cases h2 : t1 (bits B) (eb i)
    · rfl
    · rfl
    · rfl
    · exact (no_short B hC hadj ((deg_one hW _).mpr h1) ((deg_one hW _).mpr h2)).elim
  · simp only [Bool.not_eq_true] at hw
    rw [hw]
    rfl

theorem bG6 : bcount (p2b (bits W)) = bcount (p2b (bits B)) := by
  obtain ⟨_, hW, hB, _, _, _, _, ⟨e⟩, _⟩ := hSW
  rw [bcount_P2 hW, bcount_P2 hB, ← P2set_edgeSub W, ← P2set_edgeSub B, P2set_iso e]

theorem bG7 : bcount (q3v (bits W)) = bcount (q3v (bits B)) := by
  obtain ⟨_, hW, hB, _, _, _, _, ⟨e⟩, _⟩ := hSW
  rw [bcount_P3 hW, bcount_P3 hB, ← P3set_edgeSub W, ← P3set_edgeSub B, P3set_iso e]

theorem no_SW : False :=
  core2 (bits W) (bits B) x y hSW.1
    (bG1 hSW) (bG2 hSW) (bG3w hSW) (bG3k hSW) (bG4x hSW) (bG4y hSW) (bG5w hSW) (bG5k hSW)
    (bG6 hSW) (bG7 hSW)

end Bridge

theorem G34_cubic (v : Fin 34) : deg G34 v = 3 := by
  have h : ∀ i, bits G34 i = true := by
    intro i
    unfold bits
    simp only [decide_eq_true_eq]
    exact G34_adj_e i
  rw [deg_bits le_rfl, h, h, h]
  rfl

end Concrete

/-- **Main theorem.** Problem 3.12 of Abreu–Goedgebeur–Labbate–Mazzuoccolo (connected version) has a
negative answer: the connected cubic graph `G34` of order 34 ≡ 2 (mod 4) has no Strong Wormald
Colouring. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  obtain ⟨x, y, W, B, hSW⟩ :=
    h (Fin 34) G34 G34_connected G34_cubic (by rw [Fintype.card_fin])
  exact no_SW hSW

end StrongWormald

#print axioms StrongWormald.not_conjecture
