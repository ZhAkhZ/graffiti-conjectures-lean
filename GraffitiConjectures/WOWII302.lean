import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Written on the Wall II (Graffiti.pc), Conjecture 302 — a counterexample

Source: E. DeLaVina, *Written on the Wall II*, conjecture 302 (status "open" on the WOWII page).

**Conjecture 302.** If `G` is a simple connected graph with `n(G) > 2`, then
`γ_t(G) ≤ min_v dist_even(v) + (frequency of λ_max(Ḡ))`.

Definitions (WOWII):
* `γ_t(G)`: total domination number: least size of a set `D` such that every vertex
  has a neighbour in `D`.
* `dist_even(v)`: number of vertices at even distance from `v` (`v` itself is at distance 0).
* `λ(v)` (local independence): independence number of the subgraph induced by the neighbours
  of `v`. Here it is taken in the complement `Ḡ`.
* frequency of `λ_max(Ḡ)`: number of vertices `v` with `λ_Ḡ(v) = max_w λ_Ḡ(w)`.

We exhibit an 18-vertex connected graph with `γ_t = 7`, `min dist_even = 5`, frequency `= 1`.
-/

namespace WOWII302

open SimpleGraph Finset

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` is a total dominating set: every vertex has a neighbour in `D`. -/
def IsTotalDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- Total domination number. -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ IsTotalDominating G D}

/-- Number of vertices at even distance from `v` (including `v` itself). -/
noncomputable def distEven (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter fun w => Even (G.dist v w)).card

/-- Minimum of `distEven` over all vertices. -/
noncomputable def minDistEven (G : SimpleGraph V) : ℕ :=
  sInf (Set.range (distEven G))

/-- Local independence `λ_H(v)`: the independence number of `H` restricted to the
neighbourhood of `v` in `H`. -/
def localIndep (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : ℕ :=
  ((H.neighborFinset v).powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y)).sup
    Finset.card

lemma le_localIndep {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} {S : Finset V}
    (hS : S ⊆ H.neighborFinset v) (hI : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) :
    S.card ≤ localIndep H v := by
  unfold localIndep
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS, hI⟩)

lemma localIndep_le {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} {m : ℕ}
    (h : ∀ S : Finset V, S ⊆ H.neighborFinset v → (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) →
      S.card ≤ m) :
    localIndep H v ≤ m := by
  unfold localIndep
  apply Finset.sup_le
  intro S hS
  rw [mem_filter, mem_powerset] at hS
  exact h S hS.1 hS.2

/-- Frequency of `λ_max(H)`: number of vertices attaining the maximum local independence. -/
def freqMaxLocalIndep (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  (univ.filter fun v => localIndep H v = univ.sup (localIndep H)).card

end Defs

/-- WOWII Conjecture 302, as stated in the source. -/
def Conj302 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V →
      totalDominationNumber G ≤ minDistEven G + freqMaxLocalIndep Gᶜ

/-! ## The counterexample

Vertices: `0 = v0`, `1 = y0`, `2,3,4 = y1,y2,y3`, `5 = a`, `6,7,8 = w1,w2,w3`,
`9..14` = clique vertices `b`, `15,16,17 = z1,z2,z3`.
Edges: `v0-y_i`, `y0-a`, `y_i-a`, `y_i-w_i`, `w_i-b_i`, `w_i-z_i`, `z_i-b_{i+3}`, and
`K = {5,9,10,11,12,13,14}` is a clique. Row `i` of `masks` is the neighbourhood bitmask of `i`. -/

/-- Adjacency bitmasks. -/
def masks : List ℕ :=
  [28, 32, 97, 161, 289, 32286, 33284, 66568, 133136, 31840, 31392, 30496, 60960, 89632,
   146976, 4160, 8320, 16640]

/-- Boolean adjacency. -/
def adjB (x y : Fin 18) : Bool := Nat.testBit (masks.getD x.val 0) y.val

/-- The 18-vertex counterexample graph. -/
def G18 : SimpleGraph (Fin 18) where
  Adj x y := adjB x y = true
  symm := by
    have key : ∀ x y : Fin 18, adjB x y = true → adjB y x = true := by decide +kernel
    exact ⟨fun x y h => key x y h⟩
  loopless := by
    have key : ∀ x : Fin 18, adjB x x = false := by decide +kernel
    exact ⟨fun x h => by rw [key x] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G18.Adj := fun x y => inferInstanceAs (Decidable (adjB x y = true))

/-- The clique `K`. -/
def K : Finset (Fin 18) := {5, 9, 10, 11, 12, 13, 14}

/-! ### Generic distance lemmas -/

lemma dist_eq_one {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v = 1 := by
  have hle : G.dist u v ≤ 1 := by
    have := SimpleGraph.dist_le (Walk.cons h Walk.nil)
    simpa using this
  have hpos : 0 < G.dist u v := (Walk.cons h Walk.nil).reachable.pos_dist_of_ne h.ne
  omega

lemma dist_eq_three {V : Type*} {G : SimpleGraph V} {u v : V}
    (h0 : u ≠ v) (h1 : ¬ G.Adj u v) (h2 : ∀ w, G.Adj u w → ¬ G.Adj w v)
    (p : G.Walk u v) (hp : p.length = 3) : G.dist u v = 3 := by
  have hle : G.dist u v ≤ 3 := hp ▸ SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  rcases q with _ | ⟨h, _ | ⟨h', _ | ⟨h'', r⟩⟩⟩
  · exact absurd rfl h0
  · exact absurd h h1
  · exact absurd h' (h2 _ h)
  · simp only [Walk.length_cons] at hq
    omega

/-! ### Connectivity -/

lemma G18_connected : G18.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have e : ∀ {x y z : Fin 18}, G18.Reachable x y → G18.Adj y z → G18.Reachable x z :=
    fun h a => h.trans a.reachable
  have r0 : G18.Reachable 0 0 := Reachable.refl _
  have r2 : G18.Reachable 0 2 := e r0 (by decide)
  have r3 : G18.Reachable 0 3 := e r0 (by decide)
  have r4 : G18.Reachable 0 4 := e r0 (by decide)
  have r5 : G18.Reachable 0 5 := e r2 (by decide)
  have r6 : G18.Reachable 0 6 := e r2 (by decide)
  have r7 : G18.Reachable 0 7 := e r3 (by decide)
  have r8 : G18.Reachable 0 8 := e r4 (by decide)
  intro w
  fin_cases w
  · exact r0
  · exact e r5 (by decide)
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact e r5 (by decide)
  · exact e r5 (by decide)
  · exact e r5 (by decide)
  · exact e r5 (by decide)
  · exact e r5 (by decide)
  · exact e r5 (by decide)
  · exact e r6 (by decide)
  · exact e r7 (by decide)
  · exact e r8 (by decide)

/-! ### Total domination number is at least 7 -/

lemma tds_card (D : Finset (Fin 18)) (hD : IsTotalDominating G18 D) : 7 ≤ D.card := by
  let xs : Fin 7 → Fin 18 := ![1, 15, 16, 17, 6, 7, 8]
  choose g hgD hgA using fun i => hD (xs i)
  have hinj : ∀ i j : Fin 7, ∀ w : Fin 18, G18.Adj (xs i) w → G18.Adj (xs j) w → i = j := by
    decide +kernel
  have hc : (univ : Finset (Fin 7)).card ≤ D.card :=
    Finset.card_le_card_of_injOn g (fun i _ => hgD i)
      (fun i _ j _ hij => hinj i j (g i) (hgA i) (by rw [hij]; exact hgA j))
  simpa using hc

lemma gammaT_ge : 7 ≤ totalDominationNumber G18 := by
  have hT : IsTotalDominating G18 {2, 3, 4, 5, 6, 7, 8} := by
    unfold IsTotalDominating
    decide +kernel
  unfold totalDominationNumber
  apply le_csInf
  · exact ⟨_, _, rfl, hT⟩
  · rintro k ⟨D, rfl, hD⟩
    exact tds_card D hD

/-! ### `min dist_even ≤ 5` -/

lemma odd_dist (w : Fin 18) (hw : w ∉ ({0, 5, 6, 7, 8} : Finset (Fin 18))) :
    G18.dist 0 w = 1 ∨ G18.dist 0 w = 3 := by
  have h3 : ∀ {a b c : Fin 18}, w ≠ 0 → ¬ G18.Adj 0 w → (∀ x, G18.Adj 0 x → ¬ G18.Adj x w) →
      G18.Adj 0 a → G18.Adj a b → G18.Adj b c → c = w → G18.dist 0 w = 3 := by
    intro a b c h0 h1 h2 ha hb hc hcw
    subst hcw
    exact dist_eq_three (Ne.symm h0) h1 h2 (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil)))
      rfl
  fin_cases w
  · exact absurd (by decide) hw
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inl (dist_eq_one (by decide))
  · exact Or.inl (dist_eq_one (by decide))
  · exact Or.inl (dist_eq_one (by decide))
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact absurd (by decide) hw
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 5) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 2) (b := 6) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 3) (b := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)
  · exact Or.inr (h3 (a := 4) (b := 8) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl)

lemma distEven_zero_le : distEven G18 0 ≤ 5 := by
  unfold distEven
  calc (univ.filter fun w => Even (G18.dist 0 w)).card
      ≤ ({0, 5, 6, 7, 8} : Finset (Fin 18)).card := by
        apply card_le_card
        intro w hw
        rw [mem_filter] at hw
        by_contra hn
        rcases odd_dist w hn with h | h
        · rw [h] at hw; exact absurd hw.2 (by decide)
        · rw [h] at hw; exact absurd hw.2 (by decide)
    _ = 5 := by decide

lemma minDistEven_le : minDistEven G18 ≤ 5 :=
  le_trans (Nat.sInf_le ⟨0, rfl⟩) distEven_zero_le

/-! ### Frequency of `λ_max(Ḡ)` is 1 -/

lemma mem_compl_nbr (v x : Fin 18) : x ∈ G18ᶜ.neighborFinset v ↔ v ≠ x ∧ ¬ G18.Adj v x := by
  rw [mem_neighborFinset, compl_adj]

lemma lam0 : 7 ≤ localIndep G18ᶜ 0 := by
  have hK : K.card = 7 := by decide +kernel
  rw [← hK]
  apply le_localIndep
  · intro x hx
    rw [mem_compl_nbr]
    have key : ∀ x ∈ K, (0 : Fin 18) ≠ x ∧ ¬ G18.Adj 0 x := by decide +kernel
    exact key x hx
  · intro x hx y hy
    rw [compl_adj]
    have key : ∀ x ∈ K, ∀ y ∈ K, ¬ (x ≠ y ∧ ¬ G18.Adj x y) := by decide +kernel
    exact key x hx y hy

lemma triangle_in_K : ∀ x y z : Fin 18, G18.Adj x y → G18.Adj x z → G18.Adj y z → x ∈ K := by
  decide +kernel

lemma Kfil_card : ∀ v : Fin 18, v ≠ 0 →
    (K.filter (fun x => v ≠ x ∧ ¬ G18.Adj v x)).card ≤ 6 := by
  decide +kernel

lemma lam_le (v : Fin 18) (hv : v ≠ 0) : localIndep G18ᶜ v ≤ 6 := by
  apply localIndep_le
  intro S hsub hind
  have hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G18.Adj x y := by
    intro x hx y hy hxy
    have h := hind x hx y hy
    rw [compl_adj] at h
    by_contra hc
    exact h ⟨hxy, hc⟩
  have hnn : ∀ x ∈ S, v ≠ x ∧ ¬ G18.Adj v x := fun x hx => (mem_compl_nbr v x).mp (hsub hx)
  by_cases hc : S.card ≤ 2
  · omega
  · have hsK : S ⊆ K.filter (fun x => v ≠ x ∧ ¬ G18.Adj v x) := by
      intro x hx
      rw [mem_filter]
      refine ⟨?_, hnn x hx⟩
      have h2 : 1 < (S.erase x).card := by
        rw [card_erase_of_mem hx]
        omega
      obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp h2
      have hyx : y ≠ x := ne_of_mem_erase hy
      have hzx : z ≠ x := ne_of_mem_erase hz
      have hyS : y ∈ S := mem_of_mem_erase hy
      have hzS : z ∈ S := mem_of_mem_erase hz
      exact triangle_in_K x y z (hcl x hx y hyS (Ne.symm hyx)) (hcl x hx z hzS (Ne.symm hzx))
        (hcl y hyS z hzS hyz)
    exact le_trans (card_le_card hsK) (Kfil_card v hv)

lemma freq_le : freqMaxLocalIndep G18ᶜ ≤ 1 := by
  unfold freqMaxLocalIndep
  have hM : 7 ≤ univ.sup (localIndep G18ᶜ) :=
    le_trans lam0 (Finset.le_sup (f := localIndep G18ᶜ) (mem_univ 0))
  calc (univ.filter fun v => localIndep G18ᶜ v = univ.sup (localIndep G18ᶜ)).card
      ≤ ({0} : Finset (Fin 18)).card := by
        apply card_le_card
        intro v hv
        rw [mem_filter] at hv
        rw [mem_singleton]
        by_contra hne
        have := lam_le v hne
        omega
    _ = 1 := by decide

/-! ### Main theorem -/

/-- WOWII Conjecture 302 is false. -/
theorem not_conj302 : ¬ Conj302 := by
  intro h
  have hc := h (Fin 18) G18 G18_connected (by decide)
  have h1 := gammaT_ge
  have h2 := minDistEven_le
  have h3 := freq_le
  omega

end WOWII302

#print axioms WOWII302.not_conj302
