import StrongWormaldFamily.Block
import StrongWormaldFamily.Components
import Mathlib.Tactic.Tauto

/-!
# The block lemmas, following the hand proof (`family/PROOF.md`, section 2)

No colouring is enumerated.  The case splits are those of the hand proof ((a), (b), (c); (I), (II); which of
`6`, `7` is `p`; which of `8`, `9`, `10` is `q`), together with a few small ones that the text leaves implicit;
`family/PROOF.md` lists where the two arguments are arranged differently.

* `lemma1`, `lemma2`: the components of the two halves `L` and `M`; `oddOn_L`, `oddOn_M` count the odd ones and
  `lemma1_edges`, `lemma2_edges` count the edges between the colours.
* `lemma3`: add the two links with the merge lemma.  `block_surplus` is its first statement: in every block one
  colour has exactly one odd component more than the other.
* `block_plain` (hand Lemma 4): count who picks which edge, then use the last sentence of `lemma3`.  In a plain
  block the root picks no edge of the block, and the colour opposite to the root is the one that is ahead.
-/

open SimpleGraph

namespace StrongWormald.Family

/-! ## The conditions -/

/-- the conditions satisfied by the colouring of any block -/
structure BlockOK (c : Fin 11 → Bool) : Prop where
  opp : ∀ a, a ≠ 9 → ∃ b, QG.Adj a b ∧ c a ≠ c b
  no_c4 : ∀ a b d e, QG.Adj a b → QG.Adj b d → QG.Adj d e → QG.Adj e a → a ≠ d → b ≠ e →
    ¬ (c a = c b ∧ c b = c d ∧ c d = c e)
  no_k23 : ∀ p q r s t, p ≠ q → r ≠ s → r ≠ t → s ≠ t → QG.Adj p r → QG.Adj p s → QG.Adj p t →
    QG.Adj q r → QG.Adj q s → QG.Adj q t → ¬ (c p = c q ∧ c r = c s ∧ c s = c t ∧ c p ≠ c r)

/-- `R a e` means: vertex `a` of the block picks edge `e` of the block. -/
structure Picks (c : Fin 11 → Bool) (R : Fin 11 → Fin 16 → Prop) : Prop where
  bi : ∀ a e, R a e → c (qa e) ≠ c (qb e)
  mem : ∀ a e, R a e → a = qa e ∨ a = qb e
  uniq : ∀ a e e', R a e → R a e' → e = e'
  inj : ∀ a b e, R a e → R b e → a = b
  cover : ∀ e, c (qa e) ≠ c (qb e) → ∃ a, R a e
  ex : ∀ a, a ≠ 9 → ∃ e, R a e

/-! ## The block without the links -/

def L1 : Finset (Fin 11) := {0, 1, 2}
def L2 : Finset (Fin 11) := {3, 4, 5}
def M1 : Finset (Fin 11) := {6, 7}
def M2 : Finset (Fin 11) := {8, 9, 10}
/-- the vertices of the half `L` -/
def Lv : Finset (Fin 11) := L1 ∪ L2
/-- the vertices of the half `M` -/
def Mv : Finset (Fin 11) := M1 ∪ M2

/-- The two halves without the links: all pairs between `L1` and `L2` except `0-3`, and all pairs between
`M1` and `M2`. -/
def Q0 : SimpleGraph (Fin 11) where
  Adj a b := (a ∈ L1 ∧ b ∈ L2 ∧ ¬ (a = 0 ∧ b = 3)) ∨ (a ∈ L2 ∧ b ∈ L1 ∧ ¬ (b = 0 ∧ a = 3)) ∨
    (a ∈ M1 ∧ b ∈ M2) ∨ (a ∈ M2 ∧ b ∈ M1)
  symm := ⟨fun a b h => by tauto⟩
  loopless := ⟨fun a => by revert a; decide⟩

instance : DecidableRel Q0.Adj := fun a b =>
  inferInstanceAs (Decidable ((a ∈ L1 ∧ b ∈ L2 ∧ ¬ (a = 0 ∧ b = 3)) ∨ (a ∈ L2 ∧ b ∈ L1 ∧ ¬ (b = 0 ∧ a = 3)) ∨
    (a ∈ M1 ∧ b ∈ M2) ∨ (a ∈ M2 ∧ b ∈ M1)))

/-- the two halves and the link `0-8` -/
def Q1 : SimpleGraph (Fin 11) where
  Adj a b := Q0.Adj a b ∨ (a = 0 ∧ b = 8) ∨ (a = 8 ∧ b = 0)
  symm := ⟨fun a b h => by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun a => by revert a; decide⟩

/-- the block is the two halves plus the two links -/
theorem QG_adj : ∀ a b, QG.Adj a b ↔ Q1.Adj a b ∨ (a = 3 ∧ b = 10) ∨ (a = 10 ∧ b = 3) := by
  unfold Q1; decide +kernel

theorem Q0_le : ∀ {a b}, Q0.Adj a b → QG.Adj a b := by decide +kernel

/-- the colour classes of the block without the links -/
abbrev K0 (c : Fin 11 → Bool) : SimpleGraph (Fin 11) := mono Q0 c

theorem univ_eq : (Finset.univ : Finset (Fin 11)) = Lv ∪ Mv := by decide
theorem disjLM : Disjoint Lv Mv := by decide
theorem disjM : Disjoint M1 M2 := by decide
theorem Lv_closed : ∀ x ∈ Lv, ∀ y, Q0.Adj x y → y ∈ Lv := by decide
theorem mem_M1 : ∀ x ∈ M1, x = 6 ∨ x = 7 := by decide
theorem mem_M2 : ∀ x ∈ M2, x = 8 ∨ x = 9 ∨ x = 10 := by decide

/-- in `M` the neighbours of a vertex of `M1` are the vertices of `M2` -/
theorem adjM1 : ∀ {x}, x ∈ M1 → ∀ {y}, (Q0.Adj x y ↔ y ∈ M2) := by decide
/-- in `M` the neighbours of a vertex of `M2` are the vertices of `M1` -/
theorem adjM2 : ∀ {x}, x ∈ M2 → ∀ {y}, (Q0.Adj x y ↔ y ∈ M1) := by decide

theorem bipM : Bip Q0 M1 M2 := ⟨by decide, by decide⟩

/-- The symmetry of `L`: the roles of `(L1, 0)` and `(L2, 3)` can be exchanged. -/
def Sides (S T : Finset (Fin 11)) (s t : Fin 11) : Prop :=
  (S = L1 ∧ T = L2 ∧ s = 0 ∧ t = 3) ∨ (S = L2 ∧ T = L1 ∧ s = 3 ∧ t = 0)

theorem sides : Sides L1 L2 0 3 := Or.inl ⟨rfl, rfl, rfl, rfl⟩

namespace Sides

variable {S T : Finset (Fin 11)} {s t x y : Fin 11}

theorem symm (hf : Sides S T s t) : Sides T S t s := by
  rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩]

/-- the neighbours in `L` of a vertex `x` of `S` are the vertices of `T`, except that `st` is not an edge -/
theorem adj (hf : Sides S T s t) (hx : x ∈ S) : Q0.Adj x y ↔ y ∈ T ∧ ¬ (x = s ∧ y = t) := by
  rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> revert x y <;> decide

/-- The neighbours of `x` with the colour of `x` are the vertices of `T` with that colour, as long as the missing
edge `st` is not an edge at `x` inside a colour. -/
theorem adj_col {c : Fin 11 → Bool} (hf : Sides S T s t) (hx : x ∈ S) (hne : x ≠ s ∨ c s ≠ c t) :
    Q0.Adj x y ∧ c y = c x ↔ y ∈ T ∧ c y = c x := by
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨((hf.adj hx).mp h).1, hc⟩
  · rintro ⟨hy, hc⟩
    refine ⟨(hf.adj hx).mpr ⟨hy, ?_⟩, hc⟩
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h hc.symm)

theorem bip (hf : Sides S T s t) : Bip Q0 S T :=
  ⟨fun _ hx _ h => ((hf.adj hx).mp h).1, fun _ hy _ h => ((hf.symm.adj hy).mp h).1⟩

theorem ne (hf : Sides S T s t) (hx : x ∈ S) (hy : y ∈ T) : x ≠ y := by
  rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> revert x y <;> decide

theorem union (hf : Sides S T s t) : S ∪ T = Lv := by
  rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

theorem disj (hf : Sides S T s t) : Disjoint S T := by
  rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

end Sides

/-- the fixed part of a `K_{2,3}` with sides `{a₁, a₂}` and `{x, y, z}` in which `a₁`, `a₂` are not the root and
have no other neighbours -/
def K23 (a₁ a₂ x y z : Fin 11) : Prop :=
  a₁ ≠ 9 ∧ a₂ ≠ 9 ∧ a₁ ≠ a₂ ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ QG.Adj a₁ x ∧ QG.Adj a₁ y ∧ QG.Adj a₁ z ∧
    QG.Adj a₂ x ∧ QG.Adj a₂ y ∧ QG.Adj a₂ z ∧ ∀ b, QG.Adj a₁ b ∨ QG.Adj a₂ b → b = x ∨ b = y ∨ b = z

/-- `x, y, z` do not all have the same colour `d`: otherwise `a₁` and `a₂` could not have colour `d` (three
neighbours of their own colour), and `{a₁, a₂}`, `{x, y, z}` would be a `K_{2,3}` with one side of each colour. -/
theorem no_mono_triple {c : Fin 11 → Bool} (h : BlockOK c) {a₁ a₂ x y z : Fin 11} (hg : K23 a₁ a₂ x y z) :
    ¬ ∃ d, c x = d ∧ c y = d ∧ c z = d := by
  obtain ⟨n1, n2, n12, hxy, hxz, hyz, e1, e2, e3, e4, e5, e6, hnb⟩ := hg
  rintro ⟨d, hx, hy, hz⟩
  have key : ∀ a, a ≠ 9 → (∀ b, QG.Adj a b → b = x ∨ b = y ∨ b = z) → c a = !d := by
    intro a ha hn
    obtain ⟨b, hb, hc⟩ := h.opp a ha
    refine eq_not_of_ne fun e => hc ?_
    rcases hn b hb with e' | e' | e' <;> rw [e, e']
    exacts [hx.symm, hy.symm, hz.symm]
  have k1 := key a₁ n1 fun b hb => hnb b (Or.inl hb)
  have k2 := key a₂ n2 fun b hb => hnb b (Or.inr hb)
  exact h.no_k23 a₁ a₂ x y z n12 hxy hxz hyz e1 e2 e3 e4 e5 e6
    ⟨k1.trans k2.symm, hx.trans hy.symm, hy.trans hz.symm, by rw [k1, hx]; simp⟩

/-- If `6` and `7` have the colour of `v` (which is `8` or `10`), then the third neighbour `l` of `v` has the
other colour, because `v` has a neighbour of the other colour. -/
theorem third_nb {c : Fin 11 → Bool} (h : BlockOK c) {v l : Fin 11}
    (hv : v ≠ 9 ∧ ∀ b, QG.Adj v b → b = l ∨ b = 6 ∨ b = 7) (h6 : c 6 = c v) (h7 : c 7 = c v) :
    c l ≠ c v := by
  obtain ⟨b, hb, hc⟩ := h.opp v hv.1
  rcases hv.2 b hb with rfl | rfl | rfl
  · exact fun e => hc e.symm
  · exact absurd h6.symm hc
  · exact absurd h7.symm hc

/-! ## Lemma 1: the half `L` -/

/-- Case (a) of Lemma 1: "0 and 3 have the same colour c.  Colour c has a single vertex, which is 0 or 3, and a
pair, formed by the other one and a neighbour; colour c' has one 3-vertex path."
Here `s` is the single vertex and `t` the other one of `0`, `3` (this is what `Sides` says), the pair is `t g`
and the path is `x - w - y`. -/
def CaseA (c : Fin 11 → Bool) : Prop :=
  ∃ S T s t g w x y d, Sides S T s t ∧ Split c S s g w d ∧ Split c T x y t (!d) ∧
    Comp (K0 c) {s} 1 ∧ Comp (K0 c) {t, g} 2 ∧ Comp (K0 c) {w, x, y} 3

/-- Case (b) of Lemma 1: "0 and 3 have different colours; each colour has one 3-vertex path."
The paths are `u₁ - w₂ - v₁` and `u₂ - w₁ - v₂`. -/
def CaseB (c : Fin 11 → Bool) : Prop :=
  ∃ u₁ v₁ w₁ u₂ v₂ w₂ d, c 0 ≠ c 3 ∧ Split c L1 u₁ v₁ w₁ d ∧ Split c L2 u₂ v₂ w₂ (!d) ∧
    Comp (K0 c) {w₂, u₁, v₁} 3 ∧ Comp (K0 c) {w₁, u₂, v₂} 3

/-- Case (c) of Lemma 1: "0 and 3 have the same colour c, and colour c has one 4-vertex path with ends 0 and 3;
colour c' has one pair."  The path is `0 - k - g - 3` and the pair is `g' k'`. -/
def CaseC (c : Fin 11 → Bool) : Prop :=
  ∃ g g' k k' d, Split c L1 0 g g' d ∧ Split c L2 3 k k' d ∧
    Comp (K0 c) {0, k, g, 3} 4 ∧ Comp (K0 c) {g', k'} 2

/-- The components in case (a): "one of the two possible edges of colour c is the missing edge 03.  So one of 0,
3 is alone, and the other forms a pair with the third vertex of colour c.  The colour c' has both of its edges
and forms a 3-vertex path." -/
theorem caseA_core {c : Fin 11 → Bool} {S T : Finset (Fin 11)} {s t g w x y : Fin 11} {d : Bool}
    (hf : Sides S T s t) (h1 : Split c S s g w d) (h2 : Split c T x y t (!d)) :
    Comp (K0 c) {s} 1 ∧ Comp (K0 c) {t, g} 2 ∧ Comp (K0 c) {w, x, y} 3 := by
  have ht : c t = d := by simpa using h2.cw
  refine ⟨?_, ?_, ?_⟩
  · -- `s` is alone: a neighbour of `s` with its colour would be `t`, and `st` is the missing edge
    exact comp_single fun z hz hc => by
      obtain ⟨hzT, hne⟩ := (hf.adj h1.mu).mp hz
      exact hne ⟨rfl, h2.only hzT (hc.trans (h1.cu.trans ht.symm))⟩
  · -- the pair `t g`: the vertices of `S` with the colour of `t` are `s` and `g`, and `ts` is the missing edge;
    -- `t` is the only vertex of `T` with that colour
    refine comp_star hf.symm.bip h2.mw (fun z => ?_) (fun _ => h2.only) (Finset.card_singleton g)
    constructor
    · rintro ⟨hz, hc⟩
      obtain ⟨hzS, hne⟩ := (hf.symm.adj h2.mw).mp hz
      rcases h1.of_col hzS (hc.trans ht) with e | e
      · exact absurd ⟨rfl, e⟩ hne
      · exact Finset.mem_singleton.mpr e
    · intro hz
      rw [Finset.mem_singleton.mp hz]
      exact ⟨(hf.symm.adj h2.mw).mpr ⟨h1.mv, fun e => h1.uv e.2.symm⟩, h1.cv.trans ht.symm⟩
  · -- the path `x - w - y`: the neighbours of `w` with its colour are `x`, `y`, and `w` is the only vertex of
    -- `S` with that colour
    exact comp_star hf.bip h1.mw
      (fun z => by rw [hf.adj_col h1.mw (Or.inl h1.uw.symm), h1.cw]; exact h2.maj)
      (fun _ => h1.only) (Finset.card_pair h2.uv)

/-- The components in case (c): "The edges among them are 0-h, h-g and g-3: the path 0-h-g-3 with ends 0 and 3.
The two remaining vertices ... have colour d' and are adjacent, so they form a pair." -/
theorem caseC_core {c : Fin 11 → Bool} {g g' k k' : Fin 11} {d : Bool}
    (h1 : Split c L1 0 g g' d) (h2 : Split c L2 3 k k' d) :
    Comp (K0 c) {0, k, g, 3} 4 ∧ Comp (K0 c) {g', k'} 2 := by
  refine ⟨?_, ?_⟩
  · -- the path: these are all vertices of `L` of colour `d`, and they are connected
    refine comp_class (e := d) 0 Lv_closed (fun z => ?_) ?_ ?_
    · rw [← sides.union, Finset.mem_union, or_and_right, h1.maj, h2.maj]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · have e1 : (K0 c).Adj 0 k :=
        ⟨(sides.adj h1.mu).mpr ⟨h2.mv, fun e => h2.uv e.2.symm⟩, h1.cu.trans h2.cv.symm⟩
      have e2 : (K0 c).Adj k g :=
        ⟨((sides.adj h1.mv).mpr ⟨h2.mv, fun e => h1.uv e.1.symm⟩).symm, h2.cv.trans h1.cv.symm⟩
      have e3 : (K0 c).Adj g 3 :=
        ⟨(sides.adj h1.mv).mpr ⟨h2.mu, fun e => h1.uv e.1.symm⟩, h1.cv.trans h2.cu.symm⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [Reachable.refl _, e1.reachable, e1.reachable.trans e2.reachable,
        e1.reachable.trans (e2.reachable.trans e3.reachable)]
    · exact card_four (sides.ne h1.mu h2.mv) h1.uv (by decide) (sides.ne h1.mv h2.mv).symm h2.uv.symm
        (sides.ne h1.mv h2.mu)
  · -- the pair `g' k'`: `k'` is the only vertex of `L2` with the colour of `g'`, and conversely
    exact comp_star sides.bip h1.mw
      (fun z => by rw [sides.adj_col h1.mw (Or.inl h1.uw.symm), h1.cw.trans h2.cw.symm]; exact h2.min)
      (fun _ => h1.only) (Finset.card_singleton k')

/-- **Lemma 1 (L).** "One of the following cases holds.  In each case the components inside L are exactly the ones
listed." -/
theorem lemma1 {c : Fin 11 → Bool} (h : BlockOK c) : CaseA c ∨ CaseB c ∨ CaseC c := by
  -- "So L1 has both colours, and by symmetry so has L2."
  obtain hmono | ⟨u₁, v₁, w₁, d, h1⟩ :=
    split3 c (x := (0 : Fin 11)) (y := 1) (z := 2) (by decide) (by decide) (by decide)
  · exact absurd hmono (no_mono_triple h (a₁ := 4) (a₂ := 5) (by unfold K23; decide))
  obtain hmono | ⟨u₂, v₂, w₂, d₂, h2⟩ :=
    split3 c (x := (3 : Fin 11)) (y := 4) (z := 5) (by decide) (by decide) (by decide)
  · exact absurd hmono (no_mono_triple h (a₁ := 1) (a₂ := 2) (by unfold K23; decide))
  have h1 : Split c L1 u₁ v₁ w₁ d := h1
  have h2 : Split c L2 u₂ v₂ w₂ d₂ := h2
  -- "Let d be the colour with two vertices in L1.  It has one or two vertices in L2."
  rcases Bool.eq_or_eq_not d₂ d with e | rfl
  · -- "Suppose d has two vertices in L2. ... unless 0 and 3 are both among these four vertices, they form a
    -- 4-cycle of colour d."  This is (c).
    right; right
    rw [e] at h2
    have key : (u₁ = 0 ∨ v₁ = 0) ∧ (u₂ = 3 ∨ v₂ = 3) := by
      by_contra hne
      have hadj : ∀ x, x = u₁ ∨ x = v₁ → ∀ y, y = u₂ ∨ y = v₂ → QG.Adj x y ∧ c x = c y := by
        intro x hx y hy
        refine ⟨Q0_le ((sides.adj ?_).mpr ⟨?_, ?_⟩), ?_⟩
        · rcases hx with rfl | rfl; exacts [h1.mu, h1.mv]
        · rcases hy with rfl | rfl; exacts [h2.mu, h2.mv]
        · rintro ⟨rfl, rfl⟩; exact hne ⟨by tauto, by tauto⟩
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [h1.cu, h1.cv, h2.cu, h2.cv]
      have a1 := hadj u₁ (Or.inl rfl) u₂ (Or.inl rfl)
      have a2 := hadj v₁ (Or.inr rfl) u₂ (Or.inl rfl)
      have a3 := hadj v₁ (Or.inr rfl) v₂ (Or.inr rfl)
      have a4 := hadj u₁ (Or.inl rfl) v₂ (Or.inr rfl)
      exact h.no_c4 u₁ u₂ v₁ v₂ a1.1 a2.1.symm a3.1 a4.1.symm h1.uv h2.uv ⟨a1.2, a2.2.symm, a3.2⟩
    -- "So the four vertices are 0, 3, one vertex g of {1,2} and one vertex h of {4,5}."
    obtain ⟨g, g', h1'⟩ : ∃ g g', Split c L1 0 g g' d := by
      rcases key.1 with rfl | rfl
      exacts [⟨_, _, h1⟩, ⟨_, _, h1.swap⟩]
    obtain ⟨k, k', h2'⟩ : ∃ k k', Split c L2 3 k k' d := by
      rcases key.2 with rfl | rfl
      exacts [⟨_, _, h2⟩, ⟨_, _, h2.swap⟩]
    exact ⟨g, g', k, k', d, h1', h2', caseC_core h1' h2'⟩
  · -- "Suppose d has one vertex in L2.  Then d has two vertices in L1 and one in L2, and d' has one in L1 and
    -- two in L2."
    have hw₂ : c w₂ = d := by simpa using h2.cw
    by_cases h03 : c 0 = c 3
    · -- (a) "If 0 and 3 agree, with colour c, ... one of 0, 3 is alone"
      left
      by_cases h0 : c 0 = d
      · -- 0 is one of u₁, v₁ and 3 is w₂: here `s = 0` is alone and `t = 3`
        have e3 : (3 : Fin 11) = w₂ := h2.only (by decide) ((h03.symm.trans h0).trans hw₂.symm)
        obtain ⟨g, h1'⟩ : ∃ g, Split c L1 0 g w₁ d := by
          rcases h1.of_col (by decide) h0 with e | e
          exacts [⟨v₁, e ▸ h1⟩, ⟨u₁, e ▸ h1.swap⟩]
        have h2' : Split c L2 u₂ v₂ 3 (!d) := e3 ▸ h2
        exact ⟨L1, L2, 0, 3, g, w₁, u₂, v₂, d, sides, h1', h2', caseA_core sides h1' h2'⟩
      · -- 0 is w₁ and 3 is one of u₂, v₂: here `s = 3` is alone and `t = 0`
        have h0' : c 0 = !d := eq_not_of_ne h0
        have e0 : (0 : Fin 11) = w₁ := h1.only (by decide) (h0'.trans h1.cw.symm)
        obtain ⟨g, h2'⟩ : ∃ g, Split c L2 3 g w₂ (!d) := by
          rcases h2.of_col (by decide) (h03 ▸ h0') with e | e
          exacts [⟨v₂, e ▸ h2⟩, ⟨u₂, e ▸ h2.swap⟩]
        have h1' : Split c L1 u₁ v₁ 0 (!!d) := by rw [Bool.not_not]; exact e0 ▸ h1
        exact ⟨L2, L1, 3, 0, g, w₂, u₁, v₁, !d, sides.symm, h2', h1', caseA_core sides.symm h2' h1'⟩
    · -- (b) "If 0 and 3 differ, the missing edge 03 is not between two vertices of the same colour, so each
      -- colour has both of its possible edges and forms a 3-vertex path."
      right; left
      refine ⟨u₁, v₁, w₁, u₂, v₂, w₂, d, h03, h1, h2, ?_, ?_⟩
      · -- colour `d`: `w₂` is its only vertex in L2, and its neighbours of that colour are `u₁`, `v₁`
        exact comp_star sides.symm.bip h2.mw
          (fun z => by rw [sides.symm.adj_col h2.mw (Or.inr (Ne.symm h03)), hw₂]; exact h1.maj)
          (fun _ => h2.only) (Finset.card_pair h1.uv)
      · -- the other colour: `w₁` is its only vertex in L1, and its neighbours of that colour are `u₂`, `v₂`
        exact comp_star sides.bip h1.mw
          (fun z => by rw [sides.adj_col h1.mw (Or.inr h03), h1.cw]; exact h2.maj)
          (fun _ => h1.only) (Finset.card_pair h2.uv)

/-- "In L both colours have equally many odd components, one each in (a), (b) and none in (c)." -/
theorem oddOn_L {c : Fin 11 → Bool} (hL : CaseA c ∨ CaseB c ∨ CaseC c) :
    ∃ n : ℚ, n ≤ 1 ∧ ∀ e, oddOn (K0 c) c e Lv = n := by
  rcases hL with ⟨S, T, s, t, g, w, x, y, d, hf, h1, h2, C1, C2, C3⟩ |
    ⟨u₁, v₁, w₁, u₂, v₂, w₂, d, -, h1, h2, C1, C2⟩ | ⟨g, g', k, k', d, h1, h2, C1, C2⟩
  · have ht : c t = d := by simpa using h2.cw
    have s1 := C1.size1
    obtain ⟨s2, s3⟩ := C2.size2
    obtain ⟨s4, s5, s6⟩ := C3.size3
    refine ⟨1, le_rfl, fun e => ?_⟩
    rw [← hf.union, oddOn_union _ _ _ hf.disj, oddOn, oddOn, h1.sum, h2.sum]
    rcases Bool.eq_or_eq_not e d with rfl | rfl <;>
      norm_num [h1.cu, h1.cv, h1.cw, h2.cu, h2.cv, ht, s1, s2, s3, s4, s5, s6, q1, q2, q3]
  · have hw₂ : c w₂ = d := by simpa using h2.cw
    obtain ⟨s1, s2, s3⟩ := C1.size3
    obtain ⟨s4, s5, s6⟩ := C2.size3
    refine ⟨1, le_rfl, fun e => ?_⟩
    rw [← sides.union, oddOn_union _ _ _ sides.disj, oddOn, oddOn, h1.sum, h2.sum]
    rcases Bool.eq_or_eq_not e d with rfl | rfl <;>
      norm_num [h1.cu, h1.cv, h1.cw, h2.cu, h2.cv, hw₂, s1, s2, s3, s4, s5, s6, q3]
  · obtain ⟨s1, s2, s3, s4⟩ := C1.size4
    obtain ⟨s5, s6⟩ := C2.size2
    refine ⟨0, zero_le_one, fun e => ?_⟩
    rw [← sides.union, oddOn_union _ _ _ sides.disj, oddOn, oddOn, h1.sum, h2.sum]
    rcases Bool.eq_or_eq_not e d with rfl | rfl <;>
      norm_num [h1.cu, h1.cv, h1.cw, h2.cu, h2.cv, h2.cw, s1, s2, s3, s4, s5, s6, q2, q4]

/-! ## Lemma 2: the half `M` -/

/-- Case (I) of Lemma 2: "6 and 7 differ; one of them, p, has two neighbours of its colour among 8, 9, 10 and the
other has one.  Components inside M: a 3-vertex path with middle p and a pair of the other colour."
Here `A` is the colour of `p`, the path is `r₁ - p - r₂` and the pair is `p' r₃`. -/
def CaseI (c : Fin 11 → Bool) (A : Bool) : Prop :=
  ∃ p p' r₁ r₂ r₃, M1 = {p, p'} ∧ p ≠ p' ∧ c p = A ∧ c p' = !A ∧ Split c M2 r₁ r₂ r₃ A ∧
    Comp (K0 c) {p, r₁, r₂} 3 ∧ Comp (K0 c) {p', r₃} 2

/-- Case (II) of Lemma 2: "6 and 7 have the same colour z, exactly one vertex q in {8, 9, 10} has colour z, and
the other two have colour z'.  Components inside M: the path 6 - q - 7 and two single vertices.  The third
neighbour of q, the one outside M, has colour z'."
Here `A` is the colour `z'`; the third neighbour of `q` is `0` if `q = 8`, and `3` if `q = 10`. -/
def CaseII (c : Fin 11 → Bool) (A : Bool) : Prop :=
  ∃ q r r', c 6 = !A ∧ c 7 = !A ∧ Split c M2 r r' q A ∧
    Comp (K0 c) {q, 6, 7} 3 ∧ Comp (K0 c) {r} 1 ∧ Comp (K0 c) {r'} 1 ∧
    (q = 8 → c 0 = A) ∧ (q = 10 → c 3 = A)

/-- **Lemma 2 (M).** "One of the following cases holds.  In each case the components inside M are exactly the ones
listed." -/
theorem lemma2 {c : Fin 11 → Bool} (h : BlockOK c) : ∃ A, CaseI c A ∨ CaseII c A := by
  -- 8, 9, 10 do not all have the same colour; let `d` be the colour of two of them, `r₁` and `r₂`
  obtain hmono | ⟨r₁, r₂, r₃, d, hs⟩ :=
    split3 c (x := (8 : Fin 11)) (y := 9) (z := 10) (by decide) (by decide) (by decide)
  · exact absurd hmono (no_mono_triple h (a₁ := 6) (a₂ := 7) (by unfold K23; decide))
  have hs : Split c M2 r₁ r₂ r₃ d := hs
  refine ⟨d, ?_⟩
  by_cases h67 : c 6 = c 7
  · -- (II) "Suppose 6 and 7 both have colour z."  It is not `d`: "two vertices of colour z among 8, 9, 10
    -- would form a 4-cycle of colour z with 6 and 7".  So `q = r₃`.
    right
    have h6 : c 6 = !d := by
      refine eq_not_of_ne fun h6 => ?_
      have a6 : ∀ {r}, r ∈ M2 → QG.Adj 6 r := fun hr => Q0_le ((adjM1 (by decide)).mpr hr)
      have a7 : ∀ {r}, r ∈ M2 → QG.Adj 7 r := fun hr => Q0_le ((adjM1 (by decide)).mpr hr)
      exact h.no_c4 6 r₁ 7 r₂ (a6 hs.mu) (a7 hs.mu).symm (a7 hs.mv) (a6 hs.mv).symm (by decide) hs.uv
        ⟨h6.trans hs.cu.symm, hs.cu.trans (h67 ▸ h6).symm, (h67 ▸ h6).trans hs.cv.symm⟩
    have h7 : c 7 = !d := h67 ▸ h6
    have hM1 : ∀ y ∈ M1, c y = c r₃ := fun y hy => by
      rcases mem_M1 y hy with rfl | rfl
      exacts [h6.trans hs.cw.symm, h7.trans hs.cw.symm]
    -- "the other two vertices, which are not adjacent": their neighbours 6, 7 have the other colour
    have single : ∀ r ∈ M2, c r = d → Comp (K0 c) {r} 1 := fun r hr hc =>
      comp_single fun y hy hcy => by
        rw [hM1 y ((adjM2 hr).mp hy), hs.cw, hc] at hcy
        simp at hcy
    -- "q already has two neighbours of its own colour, so its third neighbour has colour z'"
    have third : ∀ {v l : Fin 11}, (v ≠ 9 ∧ ∀ b, QG.Adj v b → b = l ∨ b = 6 ∨ b = 7) → r₃ = v → c l = d := by
      rintro v l hv rfl
      exact eq_of_ne_not fun e =>
        third_nb h hv (h6.trans hs.cw.symm) (h7.trans hs.cw.symm) (e.trans hs.cw.symm)
    refine ⟨r₃, r₁, r₂, h6, h7, hs, ?_, single r₁ hs.mu hs.cu, single r₂ hs.mv hs.cv,
      third (v := 8) (l := 0) (by decide), third (v := 10) (l := 3) (by decide)⟩
    -- "the path 6 - q - 7": the neighbours of q are 6 and 7, with its colour, and q is the only vertex of
    -- 8, 9, 10 with that colour
    exact comp_star bipM.symm hs.mw
      (fun z => by rw [adjM2 hs.mw]; exact ⟨fun hz => hz.1, fun hz => ⟨hz, hM1 z hz⟩⟩)
      (fun _ => hs.only) (Finset.card_pair (by decide))
  · -- (I) "Suppose 6 and 7 differ."  Let `p` be the one with colour `d`: it "agrees with two of 8, 9, 10 and
    -- the other with one".
    left
    obtain ⟨p, p', hP, hpp, hp, hp'⟩ : ∃ p p', M1 = {p, p'} ∧ p ≠ p' ∧ c p = d ∧ c p' = !d := by
      by_cases h6 : c 6 = d
      · exact ⟨6, 7, rfl, by decide, h6, eq_not_of_ne fun h7 => h67 (h6.trans h7.symm)⟩
      · exact ⟨7, 6, by decide, by decide, eq_of_ne_not fun h7 => h67 ((eq_not_of_ne h6).trans h7.symm),
          eq_not_of_ne h6⟩
    have hpm : p ∈ M1 := by rw [hP]; simp
    have hpm' : p' ∈ M1 := by rw [hP]; simp
    refine ⟨p, p', r₁, r₂, r₃, hP, hpp, hp, hp', hs, ?_, ?_⟩
    · -- "the 3-vertex path with middle p": the neighbours of p with its colour are r₁, r₂, and p is the only
      -- one of 6, 7 with that colour
      exact comp_star bipM hpm (fun z => by rw [adjM1 hpm, hp]; exact hs.maj)
        (pair_only hP (by rw [hp, hp']; simp)) (Finset.card_pair hs.uv)
    · -- "the pair formed by the other one and its neighbour of the same colour"
      exact comp_star bipM hpm' (fun z => by rw [adjM1 hpm', hp'.trans hs.cw.symm]; exact hs.min)
        (pair_only (hP.trans (Finset.pair_comm p p')) (by rw [hp, hp']; simp)) (Finset.card_singleton r₃)

/-- "In M the colour A is ahead by 1: in (I) A has one odd component and A' none, and in (II) A has two and A'
one." -/
theorem oddOn_M {c : Fin 11 → Bool} {A : Bool} (hM : CaseI c A ∨ CaseII c A) :
    oddOn (K0 c) c A Mv = oddOn (K0 c) c (!A) Mv + 1 ∧ oddOn (K0 c) c A Mv ≤ 2 := by
  have hsum : ∀ e, oddOn (K0 c) c e Mv = oddOn (K0 c) c e M1 + oddOn (K0 c) c e M2 :=
    fun e => oddOn_union _ _ _ disjM
  rcases hM with ⟨p, p', r₁, r₂, r₃, hP, hpp, hp, hp', hs, C1, C2⟩ | ⟨q, r, r', h6, h7, hs, C1, C2, C3, -, -⟩
  · obtain ⟨s1, s2, s3⟩ := C1.size3
    obtain ⟨s4, s5⟩ := C2.size2
    have e : ∀ e, oddOn (K0 c) c e Mv = (if A = e then (1 : ℚ) else 0) := by
      intro e
      rw [hsum, oddOn, oddOn, hs.sum, hP, Finset.sum_pair hpp]
      rcases Bool.eq_or_eq_not e A with rfl | rfl <;>
        norm_num [hp, hp', hs.cu, hs.cv, hs.cw, s1, s2, s3, s4, s5, q2, q3]
    rw [e, e]; norm_num
  · obtain ⟨s1, s2, s3⟩ := C1.size3
    have s4 := C2.size1
    have s5 := C3.size1
    have e : ∀ e, oddOn (K0 c) c e Mv = (if A = e then (2 : ℚ) else 1) := by
      intro e
      rw [hsum, oddOn, oddOn, hs.sum, M1, Finset.sum_pair (by decide)]
      rcases Bool.eq_or_eq_not e A with rfl | rfl <;>
        norm_num [h6, h7, hs.cu, hs.cv, hs.cw, s1, s2, s3, s4, s5, q1, q3]
    rw [e, e]; norm_num

/-! ## Lemma 3: adding the two links -/

/-- "Colour A' loses nothing.  Each link has exactly one end in M, so a link inside colour A' attaches to the
only component of colour A' in M.  In (I) this is a pair; it contains only one of 8, 9, 10, so it meets at most
one link ... In (II) it is 6-q-7, and the third neighbour of q has the other colour."
So: if 8 has colour `A'`, it lies in a pair or `0` has colour `A`; if 10 has colour `A'`, it lies in a pair and
8 has colour `A`, or `3` has colour `A`. -/
theorem link_in_M {c : Fin 11 → Bool} {A : Bool} (hM : CaseI c A ∨ CaseII c A) :
    (c 8 = !A → sz (K0 c) 8 = 2 ∨ c 0 = A) ∧ (c 10 = !A → (sz (K0 c) 10 = 2 ∧ c 8 = A) ∨ c 3 = A) := by
  rcases hM with ⟨p, p', r₁, r₂, r₃, hP, hpp, hp, hp', hs, C1, C2⟩ |
    ⟨q, r, r', h6, h7, hs, C1, C2, C3, hq8, hq10⟩
  · obtain ⟨-, s5⟩ := C2.size2
    constructor
    · intro h8
      have e : (8 : Fin 11) = r₃ := hs.only (by decide) (h8.trans hs.cw.symm)
      exact Or.inl (by rw [e]; exact s5)
    · intro h10
      have e : (10 : Fin 11) = r₃ := hs.only (by decide) (h10.trans hs.cw.symm)
      exact Or.inl ⟨by rw [e]; exact s5, hs.col_of_ne (by decide) (by rw [← e]; decide)⟩
  · constructor
    · intro h8; exact Or.inr (hq8 (hs.only (by decide) (h8.trans hs.cw.symm)).symm)
    · intro h10; exact Or.inr (hq10 (hs.only (by decide) (h10.trans hs.cw.symm)).symm)

/-- **Lemma 3 (the block is always off by one).** "The numbers of white and black odd components inside Q differ
by exactly 1.  More precisely, let A be the colour of p in case (I) and the colour z' of Lemma 2 in case (II),
and let A' be the other colour.  If neither link joins two vertices of the same colour, then A has exactly one
more odd component inside Q than A'." -/
theorem lemma3 {c : Fin 11 → Bool} (h : BlockOK c) {A : Bool} (hM : CaseI c A ∨ CaseII c A) :
    (oddOn (mono QG c) c A Finset.univ = oddOn (mono QG c) c (!A) Finset.univ + 1 ∨
      oddOn (mono QG c) c A Finset.univ = oddOn (mono QG c) c (!A) Finset.univ - 1) ∧
    (c 0 ≠ c 8 → c 3 ≠ c 10 →
      oddOn (mono QG c) c A Finset.univ = oddOn (mono QG c) c (!A) Finset.univ + 1) := by
  classical
  -- "In L both colours have equally many odd components" (`n` each, at most one).  "In M the colour A is ahead
  -- by 1."
  obtain ⟨n, hn, hL⟩ := oddOn_L (lemma1 h)
  obtain ⟨hM1, hM2⟩ := oddOn_M hM
  obtain ⟨hl8, hl10⟩ := link_in_M hM
  -- "Start with the components inside L and inside M": no edge joins L and M, so the counts add up.
  have h0 : ∀ e, oddOn (K0 c) c e Finset.univ = n + oddOn (K0 c) c e Mv := fun e => by
    rw [univ_eq, oddOn_union _ _ _ disjLM, hL]
  -- "then add the two links": first 0-8, then 3-10.
  have m1 := fun e => odd_mono_add (G := Q0) (G' := Q1) (c := c) (u := 0) (v := 8) (fun _ _ => Iff.rfl) e
  have m2 := fun e => odd_mono_add (G := Q1) (G' := QG) (c := c) (u := 3) (v := 10) QG_adj e
  -- "Colour A' loses nothing": a link inside colour A' attaches to an even component of M, or cannot exist.
  have d1 : ¬ (c 0 = c 8 ∧ c 0 = !A ∧ ¬ (mono Q0 c).Reachable 0 8 ∧ sz (mono Q0 c) 0 % 2 = 1 ∧
      sz (mono Q0 c) 8 % 2 = 1) := by
    rintro ⟨h08, h0A, -, -, hodd⟩
    rcases hl8 (h08.symm.trans h0A) with e | e
    · rw [e] at hodd; exact absurd hodd (by decide)
    · rw [e] at h0A; simp at h0A
  have d2 : ¬ (c 3 = c 10 ∧ c 3 = !A ∧ ¬ (mono Q1 c).Reachable 3 10 ∧ sz (mono Q1 c) 3 % 2 = 1 ∧
      sz (mono Q1 c) 10 % 2 = 1) := by
    rintro ⟨h310, h3A, -, -, hodd⟩
    have h10 : c 10 = !A := h310.symm.trans h3A
    rcases hl10 h10 with ⟨e, h8⟩ | e
    · -- "it meets at most one link": the link 0-8, if it is inside a colour, is inside colour A, so the pair
      -- that contains 10 is the same before and after adding it
      rw [sz_mono_add_of_ne (G := Q0) (G' := Q1) (u := 0) (v := 8) (fun _ _ => Iff.rfl) 10
        (fun h08 => by rw [h10, h08, h8]; simp), e] at hodd
      exact absurd hodd (by decide)
    · rw [e] at h3A; simp at h3A
  have hA' : oddOn (mono QG c) c (!A) Finset.univ = oddOn (K0 c) c (!A) Finset.univ := by
    rw [m2, m1]; simp only [d1, d2, ite_false, sub_zero]
  -- "Colour A loses at most 2, because it starts with at most 2 + 1 = 3 odd components and each loss uses up two
  -- of them."
  have hA := m2 A
  rw [m1 A] at hA
  have hpos := oddOn_nonneg (mono QG c) c A Finset.univ
  have e1 := h0 A
  have e2 := h0 (!A)
  constructor
  · split_ifs at hA
    · exfalso; linarith   -- both links lower the count: impossible, that needs four odd components
    · right; linarith
    · right; linarith
    · left; linarith
  · intro h08 h310
    simp only [h08, h310, false_and, ite_false, sub_zero] at hA
    linarith

/-- "So at the end A is ahead by 1 or by -1": in every block one colour has exactly one odd component more than
the other. -/
theorem block_surplus {c : Fin 11 → Bool} (h : BlockOK c) :
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = 3465 ∨
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = -3465 := by
  obtain ⟨A, hM⟩ := lemma2 h
  rcases (lemma3 h hM).1 with e | e
  · rw [sum_of_surplus (by simp) _ c A 1 (by rw [e]; norm_num)]
    cases A <;> simp [sgn]
  · rw [sum_of_surplus (by simp) _ c A (-1) (by rw [e]; push_cast; ring)]
    cases A <;> simp [sgn]

/-! ## Lemma 4: plain blocks -/

/-! ### Picked edges -/

/-- `a` picks the edge `ab` -/
def pk (R : Fin 11 → Fin 16 → Prop) (a b : Fin 11) : Prop := ∃ e, R a e ∧ s(qa e, qb e) = s(a, b)

/-- The rules of section 1, (2), for the edges of the block: an edge that joins different colours is picked by
exactly one of its ends, an edge inside a colour by none, and every vertex other than the root picks exactly
one edge of the block. -/
structure Orient (c : Fin 11 → Bool) (P : Fin 11 → Fin 11 → Prop) : Prop where
  bi : ∀ a b, P a b → QG.Adj a b ∧ c a ≠ c b
  uniq : ∀ a b b', P a b → P a b' → b = b'
  anti : ∀ a b, P a b → ¬ P b a
  cover : ∀ a b, QG.Adj a b → c a ≠ c b → P a b ∨ P b a
  ex : ∀ a, a ≠ 9 → ∃ b, P a b

theorem QG_adj_iff {a b : Fin 11} : QG.Adj a b ↔ ∃ e, s(qa e, qb e) = s(a, b) :=
  exists_congr fun _ => Sym2.eq_iff.symm

/-- two edges of the block with the same ends are equal -/
theorem edge_ext (e e' : Fin 16) (h : s(qa e, qb e) = s(qa e', qb e')) : e = e' :=
  (by decide : ∀ e e' : Fin 16,
    (qa e = qa e' ∧ qb e = qb e') ∨ (qa e = qb e' ∧ qb e = qa e') → e = e') e e' (Sym2.eq_iff.mp h)

theorem pk_of {c : Fin 11 → Bool} {R : Fin 11 → Fin 16 → Prop} (hR : Picks c R) {a : Fin 11} {e : Fin 16}
    (he : R a e) : ∃ b, pk R a b := by
  rcases hR.mem a e he with h | h
  · exact ⟨qb e, e, he, by rw [h]⟩
  · exact ⟨qa e, e, he, by rw [h]; exact Sym2.eq_swap⟩

theorem orient_of_picks {c : Fin 11 → Bool} {R : Fin 11 → Fin 16 → Prop} (hR : Picks c R) :
    Orient c (pk R) where
  bi := by
    rintro a b ⟨e, he, h1⟩
    refine ⟨QG_adj_iff.mpr ⟨e, h1⟩, ?_⟩
    have := hR.bi a e he
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [this, this.symm]
  uniq := by
    rintro a b b' ⟨e, he, h1⟩ ⟨e', he', h2⟩
    obtain rfl := hR.uniq a e e' he he'
    exact Sym2.congr_right.mp (h1.symm.trans h2)
  anti := by
    rintro a b ⟨e, he, h1⟩ ⟨e', he', h2⟩
    obtain rfl := edge_ext e e' (h1.trans (Sym2.eq_swap.trans h2.symm))
    exact QG.ne_of_adj (QG_adj_iff.mpr ⟨e, h1⟩) (hR.inj a b e he he')
  cover := by
    intro a b hab hc
    obtain ⟨e, h1⟩ := QG_adj_iff.mp hab
    have hc' : c (qa e) ≠ c (qb e) := by
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hc, hc.symm]
    obtain ⟨x, hx⟩ := hR.cover e hc'
    have hxab : x = a ∨ x = b := by
      have : x ∈ s(qa e, qb e) := Sym2.mem_iff.mpr (hR.mem x e hx)
      rw [h1] at this
      exact Sym2.mem_iff.mp this
    rcases hxab with rfl | rfl
    · exact Or.inl ⟨e, hx, h1⟩
    · exact Or.inr ⟨e, hx, h1.trans Sym2.eq_swap⟩
  ex := fun a ha => (hR.ex a ha).elim fun _ he => pk_of hR he

/-! ### Counting the edges that join different colours -/

/-- the number of edges between `X` and `Y` that join different colours -/
def biE (c : Fin 11 → Bool) (X Y : Finset (Fin 11)) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, if QG.Adj x y ∧ c x ≠ c y then 1 else 0

open Classical in
/-- the number of edges from `x` to `Y` that `x` picks; it is 0 or 1 -/
noncomputable def out (P : Fin 11 → Fin 11 → Prop) (Y : Finset (Fin 11)) (x : Fin 11) : ℕ :=
  ∑ y ∈ Y, if P x y then 1 else 0

section Count

open Classical

variable {c : Fin 11 → Bool} {P : Fin 11 → Fin 11 → Prop}

/-- "Every edge that joins different colours is picked by exactly one of its ends": the number of such edges
between `X` and `Y` is the number of vertices of `X` that pick an edge to `Y` plus the number of vertices of `Y`
that pick an edge to `X`. -/
theorem count_bip (ho : Orient c P) (X Y : Finset (Fin 11)) :
    biE c X Y = ∑ x ∈ X, out P Y x + ∑ y ∈ Y, out P X y := by
  have pt : ∀ x y, (if QG.Adj x y ∧ c x ≠ c y then 1 else 0 : ℕ) =
      (if P x y then 1 else 0) + (if P y x then 1 else 0) := by
    intro x y
    by_cases h1 : P x y
    · have h2 := ho.anti _ _ h1
      have h3 := ho.bi _ _ h1
      simp [h1, h2, h3.1, h3.2]
    · by_cases h2 : P y x
      · have h3 := ho.bi _ _ h2
        simp [h1, h2, h3.1.symm, h3.2.symm]
      · have h3 : ¬ (QG.Adj x y ∧ c x ≠ c y) := fun h => (ho.cover _ _ h.1 h.2).elim h1 h2
        simp only [h1, h2, h3, ite_false]
  unfold biE out
  rw [Finset.sum_comm (s := Y) (t := X), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => pt x y

/-- a vertex picks at most one edge: if `a` picks `ab`, it picks an edge to `Y` exactly if `b` is in `Y` -/
theorem out_eq (ho : Orient c P) {a b : Fin 11} (hb : P a b) (Y : Finset (Fin 11)) :
    out P Y a = if b ∈ Y then 1 else 0 := by
  have : ∀ y, P a y ↔ b = y := fun y => ⟨fun hy => ho.uniq _ _ _ hb hy, fun e => e ▸ hb⟩
  simp only [out, this, Finset.sum_ite_eq]

theorem out_eq_zero {a : Fin 11} {Y : Finset (Fin 11)} (h : ∀ y ∈ Y, ¬ P a y) : out P Y a = 0 :=
  Finset.sum_eq_zero fun y hy => by simp only [h y hy, ite_false]

theorem out_le_one (ho : Orient c P) (Y : Finset (Fin 11)) (x : Fin 11) : out P Y x ≤ 1 := by
  by_cases h : ∃ b, P x b
  · obtain ⟨b, hb⟩ := h
    rw [out_eq ho hb]
    split_ifs <;> omega
  · rw [out_eq_zero fun y _ hy => h ⟨y, hy⟩]
    exact zero_le_one

/-- a vertex whose neighbours all lie in `Y` picks an edge to `Y` -/
theorem out_one (ho : Orient c P) {a : Fin 11} {Y : Finset (Fin 11)} (ha : a ≠ 9)
    (hnb : ∀ b, QG.Adj a b → b ∈ Y) : out P Y a = 1 := by
  obtain ⟨b, hb⟩ := ho.ex a ha
  rw [out_eq ho hb]
  simp only [hnb b (ho.bi _ _ hb).1, ite_true]

/-- a vertex with one neighbour `l` outside `Y` picks an edge to `Y` or the edge to `l`, and not both -/
theorem out_add (ho : Orient c P) {a l : Fin 11} {Y : Finset (Fin 11)} (ha : a ≠ 9)
    (hnb : ∀ b, QG.Adj a b → b ∈ Y ∨ b = l) (hl : l ∉ Y) : out P Y a + out P {l} a = 1 := by
  obtain ⟨b, hb⟩ := ho.ex a ha
  rw [out_eq ho hb, out_eq ho hb]
  rcases hnb b (ho.bi _ _ hb).1 with h | rfl
  · simp [h, show b ≠ l from fun e => hl (e ▸ h)]
  · simp [hl]

/-- a vertex whose neighbours in `Y` all have its colour picks no edge to `Y` -/
theorem out_zero (ho : Orient c P) {a : Fin 11} {Y : Finset (Fin 11)} (hY : ∀ y ∈ Y, c a = c y) :
    out P Y a = 0 :=
  out_eq_zero fun y hy hP => (ho.bi _ _ hP).2 (hY y hy)

/-- an edge is picked by at most one of its ends -/
theorem link_le (ho : Orient c P) (u v : Fin 11) : out P {v} u + out P {u} v ≤ 1 := by
  simp only [out, Finset.sum_singleton]
  by_cases h : P u v
  · simp only [h, ho.anti _ _ h, ite_true, ite_false, add_zero, le_refl]
  · simp only [h, ite_false, zero_add]
    split_ifs <;> omega

/-- "an edge inside a colour is picked by nobody" -/
theorem link_same (ho : Orient c P) {u v : Fin 11} (hc : c u = c v) :
    out P {v} u = 0 ∧ out P {u} v = 0 :=
  ⟨out_zero ho fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hc,
    out_zero ho fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hc.symm⟩

/-- "an edge that joins different colours is picked by one of its ends" -/
theorem link_diff (ho : Orient c P) {u v : Fin 11} (huv : QG.Adj u v) (hc : c u ≠ c v) :
    1 ≤ out P {v} u + out P {u} v := by
  simp only [out, Finset.sum_singleton]
  rcases ho.cover u v huv hc with h | h
  · simp only [h, ite_true]; exact Nat.le_add_right 1 _
  · simp only [h, ite_true]; exact Nat.le_add_left 1 _

end Count

theorem sum_L1 (f : Fin 11 → ℕ) : ∑ x ∈ L1, f x = f 0 + f 1 + f 2 := by
  rw [L1, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

theorem sum_L2 (f : Fin 11 → ℕ) : ∑ x ∈ L2, f x = f 3 + f 4 + f 5 := by
  rw [L2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

theorem sum_M1 (f : Fin 11 → ℕ) : ∑ x ∈ M1, f x = f 6 + f 7 := by
  rw [M1, Finset.sum_pair (by decide)]

theorem sum_M2 (f : Fin 11 → ℕ) : ∑ x ∈ M2, f x = f 8 + f 9 + f 10 := by
  rw [M2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- all pairs between `L1` and `L2` are edges except `0-3` -/
theorem biE_L (c : Fin 11 → Bool) : biE c L1 L2 + (if c 0 ≠ c 3 then 1 else 0) =
    ∑ x ∈ L1, ∑ y ∈ L2, (if c x ≠ c y then 1 else 0) := by
  have adj : ∀ x ∈ L1, ∀ y ∈ L2, (QG.Adj x y ↔ ¬ (x = 0 ∧ y = 3)) := by decide +kernel
  have pt : ∀ x ∈ L1, ∀ y ∈ L2, (if c x ≠ c y then 1 else 0 : ℕ) =
      (if QG.Adj x y ∧ c x ≠ c y then 1 else 0) +
        (if x = 0 ∧ y = 3 then (if c 0 ≠ c 3 then 1 else 0) else 0) := by
    intro x hx y hy
    by_cases e : x = 0 ∧ y = 3
    · have := (adj x hx y hy).not.mpr (not_not.mpr e)
      obtain ⟨rfl, rfl⟩ := e
      simp [this]
    · simp [(adj x hx y hy).mpr e, e]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => pt x hx y hy]
  simp only [Finset.sum_add_distrib]
  rw [biE]
  refine congrArg₂ (· + ·) rfl ?_
  rw [sum_L1]
  simp only [sum_L2]
  simp

/-- **Lemma 1, the edges.** "Exactly 5 edges of L join different colours" in case (a), where 0 and 3 have the
same colour, and "exactly 4" in cases (b) and (c).
(All pairs between `L1` and `L2`: 5 of them have different colours in (a) and (b), and 4 in (c); the pair 03 is
not an edge, and it is one of the 5 in case (b).) -/
theorem lemma1_edges {c : Fin 11 → Bool} (hL : CaseA c ∨ CaseB c ∨ CaseC c) :
    (biE c L1 L2 = 5 ∧ c 0 = c 3) ∨ biE c L1 L2 = 4 := by
  have key := biE_L c
  rcases hL with ⟨S, T, s, t, g, w, x, y, d, hf, h1, h2, -⟩ | ⟨u₁, v₁, w₁, u₂, v₂, w₂, d, h03, h1, h2, -⟩ |
    ⟨g, g', k, k', d, h1, h2, -⟩
  · left
    have ht : c t = d := by simpa using h2.cw
    have hst : c 0 = c 3 := by
      rcases hf with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      exacts [h1.cu.trans ht.symm, ht.trans h1.cu.symm]
    have hsum : ∑ x ∈ L1, ∑ y ∈ L2, (if c x ≠ c y then 1 else 0 : ℕ) = 5 := by
      rcases hf with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
      · rw [two_splits h1 h2]; simp
      · rw [two_splits h2 h1]; simp
    rw [hsum] at key
    simp only [hst, ne_eq, not_true_eq_false, ite_false, add_zero] at key
    exact ⟨key, hst⟩
  · right
    rw [two_splits h1 h2] at key
    simp only [h03, ne_eq, not_false_eq_true, ite_true, Bool.not_eq_eq_eq_not,
      Bool.eq_not_self, ite_false] at key
    omega
  · right
    have h03 : c 0 = c 3 := h1.cu.trans h2.cu.symm
    rw [two_splits h1 h2] at key
    simpa [h03] using key

/-- **Lemma 2, the edges.** "Exactly 3 edges of M join different colours" in case (I), and "exactly 4" in
case (II). -/
theorem lemma2_edges {c : Fin 11 → Bool} {A : Bool} :
    (CaseI c A → biE c M1 M2 = 3) ∧ (CaseII c A → biE c M1 M2 = 4) := by
  have adj : ∀ x ∈ M1, ∀ y ∈ M2, QG.Adj x y := by decide +kernel
  have e : biE c M1 M2 = ∑ x ∈ M1, ∑ y ∈ M2, (if c x ≠ c y then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp [adj x hx y hy]
  constructor
  · rintro ⟨p, p', r₁, r₂, r₃, hP, hpp, hp, hp', hs, -⟩
    rw [e]
    simp only [hs.sum]
    rw [hP, Finset.sum_pair hpp]
    simp [hp, hp', hs.cu, hs.cv, hs.cw]
  · rintro ⟨q, r, r', h6, h7, hs, -⟩
    rw [e]
    simp only [hs.sum]
    rw [M1, Finset.sum_pair (by decide)]
    simp [h6, h7, hs.cu, hs.cv, hs.cw]

/-! ### Who picks what

In the statements below, for an orientation `P`:
* `out P {8} 0` is 1 if `0` picks the link `0-8`, and `out P {10} 3` is 1 if `3` picks the link `3-10`;
  their sum is the number `s` of the hand proof;
* `out P {0} 8` is 1 if `8` picks the link `0-8`, and `out P {3} 10` is 1 if `10` picks the link `3-10`;
* `out P M1 v` is 1 if `v` (one of 8, 9, 10) picks an edge of `M`.
-/

section Picking

variable {c : Fin 11 → Bool} {P : Fin 11 → Fin 11 → Prop}

/-- "Let s be the number of vertices of L that pick a link; only 0 and 3 can.  The other 6 - s vertices of L pick
the edges of L that join different colours, one each." -/
theorem picks_L (ho : Orient c P) : biE c L1 L2 + (out P {8} 0 + out P {10} 3) = 6 := by
  have e := count_bip ho L1 L2
  rw [sum_L1, sum_L2, out_one ho (a := 1) (by decide) (by decide), out_one ho (a := 2) (by decide) (by decide),
    out_one ho (a := 4) (by decide) (by decide), out_one ho (a := 5) (by decide) (by decide)] at e
  have o0 := out_add ho (a := 0) (l := 8) (Y := L2) (by decide) (by decide) (by decide)
  have o3 := out_add ho (a := 3) (l := 10) (Y := L1) (by decide) (by decide) (by decide)
  omega

/-- "so by Lemma 1, s = 1 in case (a) and s = 2 in cases (b), (c)"; in case (a), 0 and 3 have the same colour. -/
theorem s_eq (h : BlockOK c) (ho : Orient c P) :
    (out P {8} 0 + out P {10} 3 = 1 ∧ c 0 = c 3) ∨ out P {8} 0 + out P {10} 3 = 2 := by
  have e := picks_L ho
  rcases lemma1_edges (lemma1 h) with ⟨e5, h03⟩ | e4
  · exact Or.inl ⟨by omega, h03⟩
  · exact Or.inr (by omega)

/-- The edges of `M` that join different colours are picked by 6, by 7, and by those of 8, 9, 10 that pick an
edge of `M`. -/
theorem picks_M (ho : Orient c P) : biE c M1 M2 = 2 + (out P M1 8 + out P M1 9 + out P M1 10) := by
  have e := count_bip ho M1 M2
  rw [sum_M1, sum_M2, out_one ho (a := 6) (by decide) (by decide),
    out_one ho (a := 7) (by decide) (by decide)] at e
  omega

/-- 8 picks an edge of `M` or the link `0-8` -/
theorem pick_8 (ho : Orient c P) : out P M1 8 + out P {0} 8 = 1 :=
  out_add ho (by decide) (by decide) (by decide)

/-- 10 picks an edge of `M` or the link `3-10` -/
theorem pick_10 (ho : Orient c P) : out P M1 10 + out P {3} 10 = 1 :=
  out_add ho (by decide) (by decide) (by decide)

end Picking

/-- if the root picks no edge of `M`, it picks no edge of the block -/
theorem root_free {c : Fin 11 → Bool} {R : Fin 11 → Fin 16 → Prop} (hR : Picks c R)
    (h0 : out (pk R) M1 9 = 0) : ¬ ∃ e, R 9 e := by
  rintro ⟨e, he⟩
  obtain ⟨b, hb⟩ := pk_of hR he
  have ho := orient_of_picks hR
  have hbM : b ∈ M1 := (by decide : ∀ b, QG.Adj 9 b → b ∈ M1) b (ho.bi _ _ hb).1
  exact absurd h0 (by rw [out_eq ho hb]; simp [hbM])

/-- **Lemma 4 (plain blocks).** "In a plain block 9 picks the edge to the outside, so that edge joins different
colours, and the colour opposite to the colour of 9 has exactly one more odd component in Q than the colour
of 9."
In Lean: if every vertex of the block other than the root picks an edge of the block, then the root picks no
edge of the block, and the weighted sum is `3465` times the sign of the colour opposite to the root. -/
theorem block_plain {c : Fin 11 → Bool} (h : BlockOK c) {R : Fin 11 → Fin 16 → Prop}
    (hR : Picks c R) : (¬ ∃ e, R 9 e) ∧
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = -(sgn (c 9) * 3465) := by
  have ho := orient_of_picks hR
  -- the first paragraph of the hand proof: s = 1 in case (a), s = 2 in cases (b), (c)
  have hs := s_eq h ho
  -- who picks the edges of M, and what 8 and 10 pick
  have hM := picks_M ho
  have p8 := pick_8 ho
  have p10 := pick_10 ho
  have m9 := out_le_one ho M1 9
  -- a link is picked by at most one of its ends
  have le1 := link_le ho 0 8
  have le2 := link_le ho 3 10
  obtain ⟨A, hA⟩ := lemma2 h
  have h3 := (lemma3 h hA).2
  -- It is enough to show: the root picks no edge of M, both links join different colours, and `A` is the colour
  -- opposite to the root.  Then "Lemma 3 applies, and by its last sentence A is ahead by exactly 1".
  suffices hgoal : out (pk R) M1 9 = 0 ∧ c 0 ≠ c 8 ∧ c 3 ≠ c 10 ∧ c 9 = !A by
    obtain ⟨g1, g2, g3, g4⟩ := hgoal
    refine ⟨root_free hR g1, ?_⟩
    rw [sum_of_surplus (by simp) _ c A 1 (by rw [h3 g2 g3]; norm_num), g4]
    cases A <;> simp [sgn]
  rcases hA.symm with hII | hI
  · -- Case (II).
    have e4 := lemma2_edges.2 hII
    obtain ⟨q, r, r', h6, h7, hr, -, -, -, hq8, hq10⟩ := hII
    -- "Four of the five vertices of M pick the four edges of M between different colours."
    have two_stay : out (pk R) M1 8 + out (pk R) M1 9 + out (pk R) M1 10 = 2 := by omega
    -- "The fifth is q, as both its edges in M are inside colour z"
    have q_leaves : out (pk R) M1 q = 0 := out_zero ho fun y hy => by
      rcases mem_M1 y hy with rfl | rfl
      exacts [hr.cw.trans h6.symm, hr.cw.trans h7.symm]
    rcases mem_M2 q hr.mw with rfl | rfl | rfl
    · -- "If q = 8, it picks the link 0-8,"
      exfalso
      have q_link : out (pk R) {0} 8 = 1 := by omega
      -- "so 0 does not, so s = 1 and we are in case (a), and 3 picks 3-10."
      have not0 : out (pk R) {8} 0 = 0 := by omega
      obtain ⟨hs1, h03⟩ : out (pk R) {8} 0 + out (pk R) {10} 3 = 1 ∧ c 0 = c 3 :=
        hs.resolve_right (by omega)
      have picks3 : out (pk R) {10} 3 = 1 := by omega
      -- "Then 0 has colour z' (it differs from 8) and 3 has colour z (it differs from 10, which has colour z').
      -- But in case (a) they agree, a contradiction."
      have hc2 : c 3 ≠ c 10 := fun hc => by have := link_same ho hc; omega
      exact hc2 ((h03.symm.trans (hq8 rfl)).trans (hr.col_of_ne (by decide) (by decide)).symm)
    · -- "So q = 9 picks the edge to the outside.  Then 8 and 10 pick edges of M, so they pick no link."
      have no8 : out (pk R) {0} 8 = 0 := by omega
      have no10 : out (pk R) {3} 10 = 0 := by omega
      have h8 : c 8 = A := hr.col_of_ne (by decide) (by decide)
      have h10 : c 10 = A := hr.col_of_ne (by decide) (by decide)
      -- "If s = 1, only one link is picked; the other link ... joins two vertices of the same colour, and the
      -- picked link joins different colours.  As 8 and 10 have the same colour z', the vertices 0 and 3 differ.
      -- But s = 1 means case (a), where they agree, a contradiction.  So s = 2,"
      have hs2 : out (pk R) {8} 0 + out (pk R) {10} 3 = 2 := by
        refine hs.resolve_left fun ⟨hs1, h03⟩ => ?_
        by_cases hc : c 0 = c 8
        · -- then 3 and 10 agree as well, and no link is picked at all
          have := link_same ho hc
          have := link_same ho (show c 3 = c 10 from (h03.symm.trans hc).trans (h8.trans h10.symm))
          omega
        · -- then 3 and 10 differ as well, and both links are picked
          have := link_diff ho (by decide) hc
          have := link_diff ho (by decide)
            (show c 3 ≠ c 10 from fun e => hc ((h03.trans e).trans (h10.trans h8.symm)))
          omega
      -- "both links are picked and so join different colours."
      have hc1 : c 0 ≠ c 8 := fun hc => by have := link_same ho hc; omega
      have hc2 : c 3 ≠ c 10 := fun hc => by have := link_same ho hc; omega
      exact ⟨q_leaves, hc1, hc2, hr.cw⟩
    · -- "q = 10 is excluded by symmetry": 10 picks 3-10, so 3 does not, s = 1, case (a), and 0 picks 0-8
      exfalso
      have q_link : out (pk R) {3} 10 = 1 := by omega
      have not3 : out (pk R) {10} 3 = 0 := by omega
      obtain ⟨hs1, h03⟩ : out (pk R) {8} 0 + out (pk R) {10} 3 = 1 ∧ c 0 = c 3 :=
        hs.resolve_right (by omega)
      have picks0 : out (pk R) {8} 0 = 1 := by omega
      have hc1 : c 0 ≠ c 8 := fun hc => by have := link_same ho hc; omega
      exact hc1 ((h03.trans (hq10 rfl)).trans (hr.col_of_ne (by decide) (by decide)).symm)
  · -- Case (I).
    have e3 := lemma2_edges.1 hI
    obtain ⟨p, p', r₁, r₂, r₃, hP, hpp, hp, hp', hr, -⟩ := hI
    -- "Three vertices of M pick the three edges of M between different colours, and two vertices of M pick an
    -- edge leaving M; these two are among 8, 9, 10."
    have one_stays : out (pk R) M1 8 + out (pk R) M1 9 + out (pk R) M1 10 = 1 := by omega
    -- "If 9 is not one of these two, then 8 and 10 pick both links and s = 0, a contradiction.  So 9 picks the
    -- edge to the outside,"
    have root : out (pk R) M1 9 = 0 := by omega
    -- "and one of 8, 10 picks a link."
    have one_link : out (pk R) {0} 8 + out (pk R) {3} 10 = 1 := by omega
    -- "That link is not picked by its end in L, so s ≤ 1, and s ≥ 1 by the first paragraph.  So s = 1, case (a)
    -- holds,"
    obtain ⟨hs1, h03⟩ : out (pk R) {8} 0 + out (pk R) {10} 3 = 1 ∧ c 0 = c 3 := hs.resolve_right (by omega)
    -- "both links are picked and so join different colours."
    have hc1 : c 0 ≠ c 8 := fun hc => by have := link_same ho hc; omega
    have hc2 : c 3 ≠ c 10 := fun hc => by have := link_same ho hc; omega
    -- "Since 0 and 3 agree, 8 and 10 agree, with colour e say."
    have h810 : c 8 = c 10 := by rw [eq_not_of_ne (Ne.symm hc1), eq_not_of_ne (Ne.symm hc2), h03]
    -- "Then 9 has colour e' (otherwise all of 8, 9, 10 would have the colour of 6 or 7 ...).  So p has colour e":
    -- the vertex `r₃` of the other colour is not 8 and not 10 (they agree), so it is 9, and `A = e`.
    have h9 : r₃ = 9 := by
      rcases mem_M2 r₃ hr.mw with e | e | e
      · exact absurd (hr.only (x := 10) (by decide) (by rw [e, h810])) (by rw [e]; decide)
      · exact e
      · exact absurd (hr.only (x := 8) (by decide) (by rw [e, h810])) (by rw [e]; decide)
    exact ⟨root, hc1, hc2, h9 ▸ hr.cw⟩

end StrongWormald.Family
