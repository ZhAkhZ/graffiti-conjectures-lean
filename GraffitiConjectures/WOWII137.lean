import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Written on the Wall II (Graffiti.pc), Conjecture 137

Source (WOWII, conjectures.json, id 137, announced July 12, 2005, status "open"):
"If G is a simple connected graph, then path(G) ≥ 4/p(Ḡ)", where
* `path(G)` is the number of vertices of a largest induced path of `G`,
* `p(G)` is the minimum number of vertex disjoint paths needed to cover the vertices of `G`,
* `Ḡ` is the complement of `G`.

The definitions `isInducedPath`, `path`, `IsPathCover`, `pathCoverNumber` below are copied
verbatim from google-deepmind/formal-conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{VertexDistance,PathCover}.lean`).

Results:
* `not_conjecture137` : the literal statement is false, because of the one-vertex graph `K₁`
  (path = 1, p(K̄₁) = 1, and 1 < 4/1).
* `conjecture137_of_two_le_card` / `conjecture137_nontrivial` : the statement holds for every
  connected graph with at least 2 vertices.  The key ingredient is Seinsche's lemma:
  if `G` has no induced `P₄` then for every vertex set `S` with `|S| ≥ 2`,
  `G[S]` or `Ḡ[S]` is disconnected.
-/

namespace WOWII137

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Definitions (verbatim from formal-conjectures) -/

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

/-- WOWII Conjecture 137, literal form: for every (finite, simple) connected graph `G`,
`path(G) ≥ 4 / p(Ḡ)`. -/
def Conjecture137 : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β), G.Connected →
    (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (path G : ℝ)

/-- WOWII Conjecture 137, restricted to graphs with at least two vertices. -/
def Conjecture137Nontrivial : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β), G.Connected →
    2 ≤ Fintype.card β → (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (path G : ℝ)

/-! ## Basic facts about `path` -/

lemma le_max_getD (T : Finset ℕ) (m : ℕ) (hm : m ∈ T) : m ≤ T.max.getD 0 := by
  have h := Finset.le_max hm
  cases hT : T.max with
  | bot => rw [hT] at h; exact absurd h (WithBot.not_coe_le_bot m)
  | coe M => rw [hT] at h; exact WithBot.coe_le_coe.mp h

lemma max_getD_le (T : Finset ℕ) (b : ℕ) (hb : ∀ m ∈ T, m ≤ b) : T.max.getD 0 ≤ b := by
  cases hT : T.max with
  | bot => exact Nat.zero_le _
  | coe M => exact hb M (Finset.mem_of_max hT)

theorem length_le_path (G : SimpleGraph α) (l : List α) (hl : isInducedPath G l) :
    l.length ≤ path G := by
  classical
  unfold path
  dsimp only
  rw [← List.toFinset_card_of_nodup hl.1]
  exact le_max_getD _ _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, rfl, hl⟩))

theorem path_le_card (G : SimpleGraph α) : path G ≤ Fintype.card α := by
  unfold path
  dsimp only
  apply max_getD_le
  intro m hm
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hm
  exact Finset.card_le_univ s

/-- An induced `P₄`: `a - b - c - d`. -/
def IsP4 (G : SimpleGraph α) (a b c d : α) : Prop :=
  G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d

theorem four_le_path (G : SimpleGraph α) {a b c d : α} (h : IsP4 G a b c d) : 4 ≤ path G := by
  obtain ⟨hab, hbc, hcd, hac, had, hbd⟩ := h
  have hab' : a ≠ b := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hcd' : c ≠ d := G.ne_of_adj hcd
  have hac' : a ≠ c := fun e => by rw [e] at had; exact had hcd
  have had' : a ≠ d := fun e => by rw [← e] at hcd; exact hac hcd.symm
  have hbd' : b ≠ d := fun e => by rw [e] at hab; exact had hab
  have hca : ¬G.Adj c a := fun h => hac h.symm
  have hda : ¬G.Adj d a := fun h => had h.symm
  have hdb : ¬G.Adj d b := fun h => hbd h.symm
  have hl : isInducedPath G [a, b, c, d] := by
    refine ⟨by simp [hab', hac', had', hbc', hbd', hcd'], ?_⟩
    show ∀ i j : Fin 4, _
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, hac, had, hbd, hca, hda, hdb]
  exact length_le_path G _ hl

theorem two_le_path (G : SimpleGraph α) {x y : α} (h : G.Adj x y) : 2 ≤ path G := by
  have hxy : x ≠ y := G.ne_of_adj h
  have hl : isInducedPath G [x, y] := by
    refine ⟨by simp [hxy], ?_⟩
    show ∀ i j : Fin 2, _
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  exact length_le_path G _ hl

/-! ## Seinsche's lemma (P₄-free graphs: `G[S]` or `Ḡ[S]` is disconnected) -/

/-- `S` splits into two nonempty parts with no `H`-edges between them. -/
def IsSplit (H : SimpleGraph α) (S : Finset α) : Prop :=
  ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬H.Adj a b

def P4Free (H : SimpleGraph α) : Prop := ∀ a b c d, ¬IsP4 H a b c d

lemma p4free_compl (H : SimpleGraph α) (hH : P4Free H) : P4Free Hᶜ := by
  intro a b c d ⟨h1, h2, h3, h4, h5, h6⟩
  rw [compl_adj] at h1 h2 h3 h4 h5 h6
  push_neg at h4 h5 h6
  have hac : a ≠ c := fun e => by rw [← e] at h3; exact h3.2 (h5 h3.1)
  have had : a ≠ d := fun e => by rw [← e] at h3; exact h3.2 (h4 h3.1.symm).symm
  have hbd : b ≠ d := fun e => by rw [← e] at h5; exact h1.2 (h5 h1.1)
  exact hH c a d b ⟨(h4 hac).symm, h5 had, (h6 hbd).symm, h3.2, fun h => h2.2 h.symm, h1.2⟩

lemma step (H : SimpleGraph α) (hH : P4Free H) (S : Finset α) (v : α) (hv : v ∉ S)
    (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) (hS : A ∪ B = S)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬H.Adj a b) :
    IsSplit H (insert v S) ∨ IsSplit Hᶜ (insert v S) := by
  classical
  by_cases hall : ∀ x ∈ S, H.Adj v x
  · right
    refine ⟨{v}, S, singleton_nonempty v, hS ▸ hA.mono subset_union_left,
      disjoint_singleton_left.mpr hv, (insert_eq v S).symm, ?_⟩
    intro a ha b hb
    rw [mem_singleton] at ha
    subst ha
    rw [compl_adj]
    push_neg
    intro _
    exact hall b hb
  · push_neg at hall
    obtain ⟨u, huS, hvu⟩ := hall
    have key : ∀ A B : Finset α, A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = S →
        (∀ a ∈ A, ∀ b ∈ B, ¬H.Adj a b) → u ∈ A → IsSplit H (insert v S) := by
      intro A B hA hB hAB hS hno huA
      have hAS : A ⊆ S := hS ▸ subset_union_left
      have hBS : B ⊆ S := hS ▸ subset_union_right
      by_cases hvB : ∃ b ∈ B, H.Adj v b
      · obtain ⟨b, hbB, hvb⟩ := hvB
        by_cases hedge : ∃ x ∈ A, ∃ y ∈ A.filter (fun x => ¬H.Adj v x), H.Adj x y ∧ H.Adj v x
        · exfalso
          obtain ⟨x, hxA, y, hyA2, hxy, hvx⟩ := hedge
          rw [mem_filter] at hyA2
          exact hH y x v b ⟨hxy.symm, hvx.symm, hvb, fun h => hyA2.2 h.symm,
            hno y hyA2.1 b hbB, hno x hxA b hbB⟩
        · push_neg at hedge
          have hvA2 : v ∉ A.filter (fun x => ¬H.Adj v x) := fun h =>
            hv (hAS (mem_filter.mp h).1)
          refine ⟨A.filter (fun x => ¬H.Adj v x), insert v S \ A.filter (fun x => ¬H.Adj v x),
            ⟨u, mem_filter.mpr ⟨huA, hvu⟩⟩, ⟨v, mem_sdiff.mpr ⟨mem_insert_self v S, hvA2⟩⟩,
            disjoint_sdiff, union_sdiff_of_subset
              (fun x hx => mem_insert_of_mem (hAS (mem_filter.mp hx).1)), ?_⟩
          intro a ha c hc hac
          rw [mem_filter] at ha
          rw [mem_sdiff] at hc
          rcases mem_insert.mp hc.1 with rfl | hcS
          · exact ha.2 hac.symm
          · have hcAB : c ∈ A ∪ B := hS ▸ hcS
            rcases mem_union.mp hcAB with hcA | hcB
            · have hvc : H.Adj v c := by
                by_contra hn
                exact hc.2 (mem_filter.mpr ⟨hcA, hn⟩)
              exact hedge c hcA a (mem_filter.mpr ha) hac.symm hvc
            · exact hno a ha.1 c hcB hac
      · push_neg at hvB
        have hvB' : v ∉ B := fun h => hv (hBS h)
        refine ⟨B, insert v A, hB, insert_nonempty v A,
          disjoint_insert_right.mpr ⟨hvB', hAB.symm⟩, ?_, ?_⟩
        · rw [← hS]
          ext x
          simp only [mem_union, mem_insert]
          tauto
        · intro a ha c hc
          rcases mem_insert.mp hc with rfl | hcA
          · exact fun h => hvB a ha h.symm
          · exact fun h => hno c hcA a ha h.symm
    have huAB : u ∈ A ∪ B := hS ▸ huS
    rcases mem_union.mp huAB with huA | huB
    · left
      exact key A B hA hB hAB hS hno huA
    · left
      exact key B A hB hA hAB.symm (by rw [union_comm]; exact hS)
        (fun a ha b hb h => hno b hb a ha h.symm) huB

/-- Seinsche's lemma, finset form. -/
theorem seinsche (H : SimpleGraph α) (hH : P4Free H) :
    ∀ (n : ℕ) (S : Finset α), S.card = n + 2 → IsSplit H S ∨ IsSplit Hᶜ S := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
    by_cases h : H.Adj x y
    · right
      refine ⟨{x}, {y}, singleton_nonempty x, singleton_nonempty y,
        disjoint_singleton.mpr hxy, (insert_eq x {y}).symm, ?_⟩
      intro a ha b hb
      rw [mem_singleton] at ha hb
      subst ha hb
      rw [compl_adj]
      push_neg
      intro _
      exact h
    · left
      refine ⟨{x}, {y}, singleton_nonempty x, singleton_nonempty y,
        disjoint_singleton.mpr hxy, (insert_eq x {y}).symm, ?_⟩
      intro a ha b hb
      rw [mem_singleton] at ha hb
      subst ha hb
      exact h
  | succ n ih =>
    intro S hS
    obtain ⟨v, hv⟩ : S.Nonempty := card_pos.mp (by omega)
    have hcard : (S.erase v).card = n + 2 := by rw [card_erase_of_mem hv]; omega
    rw [← insert_erase hv]
    rcases ih _ hcard with ⟨A, B, hA, hB, hAB, hU, hno⟩ | ⟨A, B, hA, hB, hAB, hU, hno⟩
    · exact step H hH _ v (notMem_erase v S) A B hA hB hAB hU hno
    · have := step Hᶜ (p4free_compl H hH) _ v (notMem_erase v S) A B hA hB hAB hU hno
      rw [compl_compl] at this
      exact this.symm

theorem not_connected_of_split (H : SimpleGraph α) (h : IsSplit H Finset.univ) :
    ¬H.Connected := by
  intro hc
  obtain ⟨A, B, ⟨a, ha⟩, ⟨b, hb⟩, hAB, hU, hno⟩ := h
  obtain ⟨p⟩ := hc.preconnected a b
  have hbA : b ∉ A := fun h => disjoint_left.mp hAB h hb
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑A) ha hbA
  have hdB : d.snd ∈ B := by
    have hm : d.snd ∈ A ∪ B := hU ▸ mem_univ d.snd
    rcases mem_union.mp hm with h | h
    · exact absurd h hd2
    · exact h
  exact hno _ hd1 _ hdB d.adj

/-! ## Facts about `pathCoverNumber` -/

theorem connected_of_cover_card_one (H : SimpleGraph α) [Nonempty α] (P : Finset (Finset α))
    (hP : IsPathCover H P) (h1 : P.card = 1) : H.Connected := by
  obtain ⟨s, rfl⟩ := card_eq_one.mp h1
  obtain ⟨-, hcov, hpath⟩ := hP
  obtain ⟨u, w, p, -, hs⟩ := hpath s (mem_singleton_self s)
  have hall : ∀ x, x ∈ p.support := fun x => by
    have hx := hcov (mem_univ x)
    simp only [singleton_biUnion, id] at hx
    rw [hs, List.mem_toFinset] at hx
    exact hx
  have reach : ∀ x, H.Reachable u x := fun x => ⟨p.takeUntil x (hall x)⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem cover_nonempty (H : SimpleGraph α) [Nonempty α] (P : Finset (Finset α))
    (hP : IsPathCover H P) : P.card ≠ 0 := by
  intro h
  rw [card_eq_zero] at h
  subst h
  have hx := hP.2.1 (mem_univ (Classical.arbitrary α))
  simp at hx

theorem pathCoverNumber_mem (H : SimpleGraph α) (hk : 0 < pathCoverNumber H) :
    ∃ P : Finset (Finset α), P.card = pathCoverNumber H ∧ IsPathCover H P := by
  have hne : { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover H P }.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold pathCoverNumber at hk
    rw [h, Nat.sInf_empty] at hk
    exact lt_irrefl _ hk
  exact Nat.sInf_mem hne

theorem two_le_pathCoverNumber (H : SimpleGraph α) [Nonempty α] (hnc : ¬H.Connected)
    (hk : 0 < pathCoverNumber H) : 2 ≤ pathCoverNumber H := by
  obtain ⟨P, hPc, hP⟩ := pathCoverNumber_mem H hk
  have h0 := cover_nonempty H P hP
  have h1 : P.card ≠ 1 := fun h => hnc (connected_of_cover_card_one H P hP h)
  omega

theorem exists_adj (G : SimpleGraph α) (hG : G.Connected) [Nontrivial α] :
    ∃ x y, G.Adj x y := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨p⟩ := hG.preconnected x y
  cases p with
  | nil => exact absurd rfl hxy
  | cons h _ => exact ⟨_, _, h⟩

/-! ## Main theorem: the conjecture for `n ≥ 2` -/

theorem conjecture137_of_two_le_card (G : SimpleGraph α) (hG : G.Connected)
    (h2 : 2 ≤ Fintype.card α) :
    (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ (path G : ℝ) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases Nat.eq_zero_or_pos (pathCoverNumber Gᶜ) with hk | hk
  · rw [hk]; simp
  have hkR : (0 : ℝ) < (pathCoverNumber Gᶜ : ℝ) := by exact_mod_cast hk
  rw [div_le_iff₀ hkR]
  by_cases hp : 4 ≤ path G
  · have h1 : (4 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast hp
    have h2 : (1 : ℝ) ≤ (pathCoverNumber Gᶜ : ℝ) := by exact_mod_cast hk
    nlinarith
  · have noP4 : P4Free G := fun a b c d h => hp (four_le_path G h)
    have hcard : (Finset.univ : Finset α).card = (Fintype.card α - 2) + 2 := by
      rw [Finset.card_univ]; omega
    rcases seinsche G noP4 _ _ hcard with h | h
    · exact absurd hG (not_connected_of_split G h)
    · have hk2 := two_le_pathCoverNumber Gᶜ (not_connected_of_split Gᶜ h) hk
      obtain ⟨x, y, hxy⟩ := exists_adj G hG
      have hp2 := two_le_path G hxy
      have h1 : (2 : ℝ) ≤ (path G : ℝ) := by exact_mod_cast hp2
      have h2 : (2 : ℝ) ≤ (pathCoverNumber Gᶜ : ℝ) := by exact_mod_cast hk2
      nlinarith

theorem conjecture137_nontrivial : Conjecture137Nontrivial :=
  fun _ _ _ G hG h2 => conjecture137_of_two_le_card G hG h2

/-! ## The literal statement fails for `K₁` -/

theorem K1_connected : (⊥ : SimpleGraph Unit).Connected :=
  ⟨fun u v => by cases u; cases v; exact Reachable.refl _⟩

theorem K1_cover : IsPathCover (⊥ : SimpleGraph Unit)ᶜ {Finset.univ} := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 h1 s2 h2 hne
    rw [mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · intro x _
    simp
  · intro s hs
    rw [mem_singleton] at hs
    subst hs
    exact ⟨(), (), Walk.nil, Walk.IsPath.nil, by ext x; simp⟩

theorem K1_pathCoverNumber : pathCoverNumber (⊥ : SimpleGraph Unit)ᶜ = 1 := by
  have hle : pathCoverNumber (⊥ : SimpleGraph Unit)ᶜ ≤ 1 :=
    Nat.sInf_le ⟨{Finset.univ}, card_singleton _, K1_cover⟩
  have hpos : 0 < pathCoverNumber (⊥ : SimpleGraph Unit)ᶜ := by
    rcases Nat.eq_zero_or_pos (pathCoverNumber (⊥ : SimpleGraph Unit)ᶜ) with h | h
    · exfalso
      have hne : { k | ∃ P : Finset (Finset Unit), P.card = k ∧
          IsPathCover (⊥ : SimpleGraph Unit)ᶜ P }.Nonempty :=
        ⟨1, {Finset.univ}, card_singleton _, K1_cover⟩
      obtain ⟨P, hPc, hP⟩ := Nat.sInf_mem hne
      exact cover_nonempty _ P hP (hPc.trans h)
    · exact h
  omega

theorem not_conjecture137 : ¬Conjecture137 := by
  intro h
  have h1 := h Unit (⊥ : SimpleGraph Unit) K1_connected
  rw [K1_pathCoverNumber] at h1
  have hp : path (⊥ : SimpleGraph Unit) ≤ 1 :=
    (path_le_card _).trans (by simp)
  have hpR : (path (⊥ : SimpleGraph Unit) : ℝ) ≤ 1 := by exact_mod_cast hp
  norm_num at h1
  linarith

end WOWII137

#print axioms WOWII137.conjecture137_nontrivial
#print axioms WOWII137.not_conjecture137
