import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation

/-!
# Written on the Wall II, Conjecture 281 (Graffiti.pc, Mar. 1, 2007) — disproof

Source (WOWII official data, `files/conjectures.json`, id 281):
"If G is a simple connected graph such that n(G) > 2, then
 γ_t(G) ≤ [frequency of λ_min(Ḡ)] + μ(G)".

* `γ_t(G)`: total domination number (every vertex must be adjacent to a vertex of `D`).
* `μ(G)`: matching number.
* `λ(v)`: local independence, the independence number of the subgraph induced by the
  neighbours of `v`; `λ_min` its minimum over all vertices; here computed in the
  complement `Ḡ`. The frequency of `λ_min` is the number of vertices attaining it.

Counterexample: hub `0`, triangles `{1,2,3}`, `{4,5,6}` joined to the hub, and four
pendant paths `0 - s_i - a_i - b_i` with `s_i = 7+i`, `a_i = 11+i`, `b_i = 15+i`.
Here `γ_t = 9`, frequency `= 1`, `μ = 7`.
-/

namespace WOWII281

open SimpleGraph Finset

/-! ## Definitions (faithful to the WOWII glossary) -/

/-- Total domination number: least size of a set `D` such that every vertex is adjacent
to some vertex of `D`. -/
noncomputable def totalDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, (∀ v, ∃ u ∈ D, G.Adj v u) ∧ D.card = k}

/-- Matching number: the maximum number of edges of a matching. -/
noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- Local independence `λ_H(v)`: independence number of the subgraph of `H` induced by
the neighbours of `v`. -/
noncomputable def localIndep {V : Type*} (H : SimpleGraph V) (v : V) : ℕ :=
  (H.induce (H.neighborSet v)).indepNum

/-- `λ_min(H)`: the smallest local independence number. -/
noncomputable def lambdaMin {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf (Set.range (localIndep H))

/-- Frequency of `λ_min(H)`: number of vertices whose local independence equals `λ_min(H)`. -/
noncomputable def freqLambdaMin {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun v => localIndep H v = lambdaMin H)).card

/-- WOWII Conjecture 281. -/
def Conjecture281 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → 2 < Fintype.card V →
    totalDominationNumber G ≤ freqLambdaMin Gᶜ + matchingNumber G

/-! ## The counterexample graph on `Fin 19` -/

/-- Edge relation for `a < b`. -/
def eB (a b : ℕ) : Bool :=
  decide (a < b) && ((a == 0 && decide (b ≤ 10)) || (decide (1 ≤ a) && decide (b ≤ 3)) ||
    (decide (4 ≤ a) && decide (b ≤ 6)) || (decide (7 ≤ a) && b == a + 4))

def G19 : SimpleGraph (Fin 19) where
  Adj x y := (eB x.val y.val || eB y.val x.val) = true
  symm := ⟨fun x y h => by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun x h => by simp [eB] at h⟩

instance : DecidableRel G19.Adj := fun x y =>
  inferInstanceAs (Decidable ((eB x.val y.val || eB y.val x.val) = true))

/-! ### Connectedness -/

def par (u : Fin 19) : Fin 19 := if u.val ≤ 10 then 0 else u - 4

theorem par_adj : ∀ u : Fin 19, u ≠ 0 → G19.Adj u (par u) := by decide

theorem par3 : ∀ u : Fin 19, par (par (par u)) = 0 := by decide

theorem reach_par (u : Fin 19) : G19.Reachable u (par u) := by
  by_cases h : u = 0
  · subst h
    exact Reachable.refl _
  · exact (par_adj u h).reachable

theorem G19_connected : G19.Connected := by
  have key : ∀ u, G19.Reachable u 0 := fun u => by
    have := (reach_par u).trans ((reach_par _).trans (reach_par _))
    rwa [par3] at this
  exact (connected_iff_exists_forall_reachable G19).2 ⟨0, fun w => (key w).symm⟩

/-! ### Total domination number `≥ 9` -/

/-- piece labels -/
def pl : Fin 19 → Fin 9 := ![8, 8, 8, 8, 8, 8, 8, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]

/-- witness vertices: all neighbours of `wit j` carry label `j` -/
def wit : Fin 9 → Fin 19 := ![15, 16, 17, 18, 11, 12, 13, 14, 1]

theorem wit_spec : ∀ j : Fin 9, ∀ u : Fin 19, G19.Adj (wit j) u → pl u = j := by decide

theorem tds_card (D : Finset (Fin 19)) (hD : ∀ v, ∃ u ∈ D, G19.Adj v u) : 9 ≤ D.card := by
  have hsub : (Finset.univ : Finset (Fin 9)) ⊆ D.image pl := by
    intro j _
    obtain ⟨u, hu, hadj⟩ := hD (wit j)
    exact Finset.mem_image.2 ⟨u, hu, wit_spec j u hadj⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := D) (f := pl)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem no_isolated : ∀ v : Fin 19, ∃ u, G19.Adj v u := by decide

theorem gammaT_ge : 9 ≤ totalDominationNumber G19 := by
  apply le_csInf
  · exact ⟨_, Finset.univ, fun v => by
      obtain ⟨u, hu⟩ := no_isolated v
      exact ⟨u, Finset.mem_univ _, hu⟩, rfl⟩
  · rintro k ⟨D, hD, rfl⟩
    exact tds_card D hD

/-- Sanity check: the bound is exact, `{hub, s_i, a_i}` is a total dominating set. -/
theorem gammaT_eq : totalDominationNumber G19 = 9 :=
  le_antisymm
    (Nat.sInf_le ⟨({0, 7, 8, 9, 10, 11, 12, 13, 14} : Finset (Fin 19)), by decide, by decide⟩)
    gammaT_ge

/-! ### Matching number `≤ 7` -/

/-- vertex labels: hub 0, a_i ↦ 1..4, first triangle 5, second triangle 6, others 7 -/
def L : Fin 19 → ℕ := ![0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 1, 2, 3, 4, 7, 7, 7, 7]

def edgeLab : Sym2 (Fin 19) → ℕ := Sym2.lift ⟨fun x y => min (L x) (L y), fun _ _ => min_comm _ _⟩

theorem lab_lt : ∀ x y : Fin 19, G19.Adj x y → min (L x) (L y) < 7 := by decide

theorem lab_inj : ∀ x1 y1 : Fin 19, G19.Adj x1 y1 → ∀ x2 y2 : Fin 19, G19.Adj x2 y2 →
    min (L x1) (L y1) = min (L x2) (L y2) → (x1 = x2 ∨ x1 = y2 ∨ y1 = x2 ∨ y1 = y2) := by
  decide +kernel

theorem matching_card (M : G19.Subgraph) (hM : M.IsMatching) : M.edgeSet.ncard ≤ 7 := by
  have h := Set.ncard_le_ncard_of_injOn (s := M.edgeSet)
    (t := ((Finset.range 7 : Finset ℕ) : Set ℕ)) edgeLab ?_ ?_ (Finset.finite_toSet _)
  · rwa [Set.ncard_coe_finset, Finset.card_range] at h
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Subgraph.mem_edgeSet] at he
      simp only [edgeLab, Sym2.lift_mk, Finset.coe_range, Set.mem_Iio]
      exact lab_lt x y (M.adj_sub he)
  · intro e1 he1 e2 he2 heq
    induction e1 using Sym2.ind with
    | h x1 y1 =>
    induction e2 using Sym2.ind with
    | h x2 y2 =>
    rw [Subgraph.mem_edgeSet] at he1 he2
    simp only [edgeLab, Sym2.lift_mk] at heq
    rcases lab_inj x1 y1 (M.adj_sub he1) x2 y2 (M.adj_sub he2) heq with h | h | h | h
    · subst h
      obtain rfl := hM.eq_of_adj_left he1 he2
      rfl
    · subst h
      obtain rfl := hM.eq_of_adj_left he1 he2.symm
      exact Sym2.eq_swap
    · subst h
      obtain rfl := hM.eq_of_adj_left he1.symm he2
      exact Sym2.eq_swap
    · subst h
      obtain rfl := hM.eq_of_adj_left he1.symm he2.symm
      rfl

theorem mu_le : matchingNumber G19 ≤ 7 := by
  apply csSup_le
  · refine ⟨0, ⊥, ?_, ?_⟩
    · intro v hv
      simp [Subgraph.verts_bot] at hv
    · simp [Subgraph.edgeSet_bot]
  · rintro k ⟨M, hM, rfl⟩
    exact matching_card M hM

/-! ### Frequency of `λ_min(Ḡ)` is at most 1 -/

theorem hub_triple : ∀ a b c : Fin 19, G19ᶜ.Adj 0 a → G19ᶜ.Adj 0 b → G19ᶜ.Adj 0 c →
    a ≠ b → a ≠ c → b ≠ c → G19ᶜ.Adj a b ∨ G19ᶜ.Adj a c ∨ G19ᶜ.Adj b c := by
  decide

theorem lam_hub_le : localIndep G19ᶜ 0 ≤ 2 := by
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := G19ᶜ.induce (G19ᶜ.neighborSet 0))
  unfold localIndep
  rw [← hs.card_eq]
  by_contra hlt'
  have hlt : 2 < s.card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hlt
  have hind := hs.isIndepSet
  have nab : ¬ G19ᶜ.Adj a.val b.val := hind ha hb hab
  have nac : ¬ G19ᶜ.Adj a.val c.val := hind ha hc hac
  have nbc : ¬ G19ᶜ.Adj b.val c.val := hind hb hc hbc
  have h0a : G19ᶜ.Adj 0 a.val := a.prop
  have h0b : G19ᶜ.Adj 0 b.val := b.prop
  have h0c : G19ᶜ.Adj 0 c.val := c.prop
  rcases hub_triple a.val b.val c.val h0a h0b h0c
    (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    with h | h | h
  · exact nab h
  · exact nac h
  · exact nbc h

theorem three_le (u : Fin 19) (K : Finset (Fin 19)) (hK : ∀ x ∈ K, G19ᶜ.Adj u x)
    (hInd : ∀ x ∈ K, ∀ y ∈ K, ¬ G19ᶜ.Adj x y) (hc : K.card = 3) :
    3 ≤ localIndep G19ᶜ u := by
  let t : Finset (G19ᶜ.neighborSet u) := K.subtype (· ∈ G19ᶜ.neighborSet u)
  have ht : (G19ᶜ.induce (G19ᶜ.neighborSet u)).IsIndepSet (t : Set _) := by
    intro a ha b hb _
    rw [induce_adj]
    rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
    exact hInd _ ha _ hb
  have hcard : t.card = 3 := by
    simp only [t, Finset.card_subtype]
    rw [Finset.filter_true_of_mem (p := fun x => x ∈ G19ᶜ.neighborSet u)
      (fun x hx => (hK x hx : x ∈ G19ᶜ.neighborSet u)), hc]
  have := ht.card_le_indepNum
  unfold localIndep
  omega

def K1 : Finset (Fin 19) := {1, 2, 3}
def K2 : Finset (Fin 19) := {4, 5, 6}

theorem K1_adj : ∀ u : Fin 19, u ≠ 0 → u ∉ K1 → ∀ x ∈ K1, G19ᶜ.Adj u x := by decide
theorem K2_adj : ∀ u ∈ K1, ∀ x ∈ K2, G19ᶜ.Adj u x := by decide
theorem K1_ind : ∀ x ∈ K1, ∀ y ∈ K1, ¬ G19ᶜ.Adj x y := by decide
theorem K2_ind : ∀ x ∈ K2, ∀ y ∈ K2, ¬ G19ᶜ.Adj x y := by decide
theorem K1_card : K1.card = 3 := by decide
theorem K2_card : K2.card = 3 := by decide

theorem lam_ge (u : Fin 19) (hu : u ≠ 0) : 3 ≤ localIndep G19ᶜ u := by
  by_cases h : u ∈ K1
  · exact three_le u K2 (K2_adj u h) K2_ind K2_card
  · exact three_le u K1 (K1_adj u hu h) K1_ind K1_card

theorem freq_le : freqLambdaMin G19ᶜ ≤ 1 := by
  have hmin : lambdaMin G19ᶜ ≤ 2 :=
    le_trans (Nat.sInf_le ⟨0, rfl⟩) lam_hub_le
  have hsub : Finset.univ.filter (fun v => localIndep G19ᶜ v = lambdaMin G19ᶜ) ⊆ {0} := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [Finset.mem_singleton]
    by_contra hne
    have := lam_ge u hne
    omega
  unfold freqLambdaMin
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-! ## Main theorem -/

theorem G19_violates :
    freqLambdaMin G19ᶜ + matchingNumber G19 < totalDominationNumber G19 := by
  have := gammaT_ge
  have := mu_le
  have := freq_le
  omega

/-- WOWII Conjecture 281 is false. -/
theorem not_conjecture281 : ¬ Conjecture281 := by
  intro h
  have := h (Fin 19) G19 G19_connected (by simp)
  have := G19_violates
  omega

end WOWII281

#print axioms WOWII281.not_conjecture281
