import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# WOWII (Graffiti.pc) Conjecture 108 is false

Conjecture 108 of E. DeLaVina's "Written on the Wall II" states:
for every simple connected graph `G`,
  `alpha(G) ≤ maximum dist_even(v) + 2 * FLOOR[alphacore(G) / 3]`,
where
* `alpha(G)` is the independence number,
* `dist_even(v)` is the number of vertices whose distance from `v` is even
  (so `v` itself, at distance 0, is counted),
* `alphacore(G)` is the cardinality of the intersection of all maximum independent sets.

We give a connected counterexample on 19 vertices with
`alpha = 9`, `max dist_even = 8`, `alphacore = 2`.
-/

namespace WOWII108

open SimpleGraph Finset

section Defs
variable {V : Type*} [Fintype V]

open Classical in
/-- `dist_even(v)`: number of vertices `u` with `dist(v,u)` even (including `v`). -/
noncomputable def distEven (G : SimpleGraph V) (v : V) : ℕ :=
  (univ.filter (fun u => Even (G.dist v u))).card

/-- maximum of `dist_even(v)` over all vertices. -/
noncomputable def maxDistEven (G : SimpleGraph V) : ℕ := univ.sup (distEven G)

open Classical in
/-- `alphacore(G)`: size of the intersection of all maximum independent sets. -/
noncomputable def alphaCore (G : SimpleGraph V) : ℕ :=
  (univ.filter (fun v => ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card = G.indepNum → v ∈ s)).card

end Defs

/-- WOWII Conjecture 108 (as stated on the WOWII page). -/
def Conjecture108 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    G.indepNum ≤ maxDistEven G + 2 * (alphaCore G / 3)

/-! ## A distance certificate lemma -/

theorem dist_eq_of_cert {V : Type*} (G : SimpleGraph V) (D : V → V → ℕ)
    (h0 : ∀ v, D v v = 0)
    (h1 : ∀ v u w, G.Adj u w → D v w ≤ D v u + 1)
    (h2 : ∀ v u, u ≠ v → ∃ w, G.Adj u w ∧ D v w + 1 = D v u) (v u : V) :
    G.dist v u = D v u ∧ G.Reachable v u := by
  have hb : ∀ {a b : V} (p : G.Walk a b), D v b ≤ D v a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := h1 v _ _ h
      simp only [Walk.length_cons]
      omega
  have hw : ∀ m (x : V), D v x = m → ∃ p : G.Walk x v, p.length = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx
      by_cases hxv : x = v
      · subst hxv
        exact ⟨Walk.nil, by simp [← hx, h0]⟩
      · obtain ⟨w, hadj, hwd⟩ := h2 v x hxv
        obtain ⟨p, hp⟩ := ih (D v w) (by omega) w rfl
        exact ⟨Walk.cons hadj p, by simp [hp]; omega⟩
  obtain ⟨q, hq⟩ := hw (D v u) u rfl
  have hr : G.Reachable v u := ⟨q.reverse⟩
  refine ⟨le_antisymm ?_ ?_, hr⟩
  · have := G.dist_le q.reverse
    simpa [hq] using this
  · obtain ⟨r, hr'⟩ := hr.exists_walk_length_eq_dist
    have := hb r
    rw [h0] at this
    omega

/-! ## The counterexample -/

/-- adjacency bitmasks -/
def adjMask : List ℕ := [8480, 507904, 507904, 507904, 122368, 7169, 768, 768, 393409, 208, 122928, 122928, 122928, 7169, 7198, 7198, 7198, 270, 270]

def adjB (i j : Fin 19) : Bool := (adjMask.getD i.val 0).testBit j.val

theorem adjB_symm : ∀ i j : Fin 19, adjB i j = adjB j i := by decide

theorem adjB_irrefl : ∀ i : Fin 19, adjB i i = false := by decide

/-- The counterexample graph on 19 vertices. -/
def G : SimpleGraph (Fin 19) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun i h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

/-- distance table, row `v` encoded in base 4 -/
def distRows : List ℕ := [188822169596, 91782839971, 91782839947, 91782839851, 263491922091, 269129544445, 188977876734, 188977852158, 103011605417, 269217848831, 263445018026, 263438726570, 263413560746, 268995328765, 182693132631, 181082519895, 174640068951, 148981526358, 45902311254]

def D (v u : Fin 19) : ℕ := (distRows.getD v.val 0) / 4 ^ u.val % 4

set_option maxRecDepth 100000 in
theorem D_h0 : ∀ v, D v v = 0 := by decide

set_option maxRecDepth 100000 in
theorem D_h1 : ∀ v u w, G.Adj u w → D v w ≤ D v u + 1 := by decide

set_option maxRecDepth 100000 in
theorem D_h2 : ∀ v u, u ≠ v → ∃ w, G.Adj u w ∧ D v w + 1 = D v u := by decide

theorem G_dist (v u : Fin 19) : G.dist v u = D v u :=
  (dist_eq_of_cert G D D_h0 D_h1 D_h2 v u).1

theorem G_connected : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨0, fun u => (dist_eq_of_cert G D D_h0 D_h1 D_h2 0 u).2⟩

/-! ### independence number -/

/-- a partition of the vertices into 9 cliques -/
def cliqueOf : List ℕ := [7, 2, 4, 5, 0, 3, 6, 8, 6, 8, 0, 1, 3, 7, 0, 1, 2, 4, 5]

def cp (v : Fin 19) : Fin 9 := ⟨cliqueOf.getD v.val 0 % 9, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
theorem cp_adj : ∀ x y : Fin 19, x ≠ y → cp x = cp y → G.Adj x y := by decide

theorem indep_card_le (s : Finset (Fin 19)) (hs : G.IsIndepSet (s : Set (Fin 19))) : s.card ≤ 9 := by
  have hinj : Set.InjOn cp (s : Set (Fin 19)) := by
    intro x hx y hy hxy
    by_contra hne
    exact hs hx hy hne (cp_adj x y hne hxy)
  calc s.card ≤ (univ : Finset (Fin 9)).card :=
        card_le_card_of_injOn cp (fun _ _ => mem_univ _) hinj
    _ = 9 := by simp

def S0 : Finset (Fin 19) := {0, 1, 2, 3, 6, 7, 10, 11, 12}
def S1 : Finset (Fin 19) := {5, 6, 7, 13, 14, 15, 16, 17, 18}

theorem indep_of_dec (s : Finset (Fin 19)) (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) :
    G.IsIndepSet (s : Set (Fin 19)) :=
  fun x hx y hy hne => h x (Finset.mem_coe.1 hx) y (Finset.mem_coe.1 hy) hne

theorem S0_indep : G.IsIndepSet (S0 : Set (Fin 19)) := indep_of_dec _ (by decide)
theorem S1_indep : G.IsIndepSet (S1 : Set (Fin 19)) := indep_of_dec _ (by decide)
theorem S0_card : S0.card = 9 := by decide
theorem S1_card : S1.card = 9 := by decide

theorem G_indepNum : G.indepNum = 9 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact indep_card_le s hs.isIndepSet
  · have := S0_indep.card_le_indepNum
    rwa [S0_card] at this

/-! ### alphacore -/

theorem S0S1_card : (S0 ∩ S1).card = 2 := by decide

theorem core_sub (v : Fin 19)
    (hv : ∀ s : Finset (Fin 19), G.IsIndepSet (s : Set (Fin 19)) → s.card = G.indepNum → v ∈ s) :
    v ∈ S0 ∩ S1 := by
  have hS0 : S0.card = G.indepNum := by rw [S0_card, G_indepNum]
  have hS1 : S1.card = G.indepNum := by rw [S1_card, G_indepNum]
  exact mem_inter.2 ⟨hv S0 S0_indep hS0, hv S1 S1_indep hS1⟩

theorem alphaCore_le_of {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (hT : ∀ v, (∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card = G.indepNum → v ∈ s) → v ∈ T) :
    alphaCore G ≤ T.card := by
  classical
  unfold alphaCore
  apply card_le_card
  intro v hv
  exact hT v (mem_filter.1 hv).2

theorem G_alphaCore_le : alphaCore G ≤ 2 :=
  (alphaCore_le_of G (S0 ∩ S1) core_sub).trans S0S1_card.le

/-! ### maximum even distance count -/

set_option maxRecDepth 100000 in
theorem evenD_le : ∀ v : Fin 19, (univ.filter (fun u => D v u % 2 = 0)).card ≤ 8 := by decide

theorem G_maxDistEven_le : maxDistEven G ≤ 8 := by
  classical
  unfold maxDistEven
  apply Finset.sup_le
  intro v _
  have : distEven G v = (univ.filter (fun u => D v u % 2 = 0)).card := by
    unfold distEven
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, G_dist, Nat.even_iff]
  rw [this]
  exact evenD_le v

/-! ## Main theorem -/

theorem not_conjecture108 : ¬ Conjecture108 := by
  intro h
  have h1 := h (Fin 19) G G_connected
  have h2 := G_alphaCore_le
  have h3 := G_maxDistEven_le
  rw [G_indepNum] at h1
  omega

end WOWII108

#print axioms WOWII108.not_conjecture108
