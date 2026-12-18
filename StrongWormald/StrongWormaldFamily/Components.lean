import StrongWormaldFamily.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# Components of a coloured graph, and what one more edge does to them

General lemmas about finite graphs; nothing here mentions the block.

* `Comp K S n`: the set `S` is a component of `K` with `n` vertices.  Three ways to get one: `comp_single`
  (a vertex with no neighbour of its colour), `comp_star` (a vertex together with its neighbours of its colour),
  `comp_class` (a connected set that contains every vertex of its colour).
* `oddOn K c d H`: the number of odd components of colour `d` among the vertices of `H`, when `H` is a union
  of whole components.
* The merge lemma `odd_mono_add`: adding one edge inside a colour lowers the number of odd components of that
  colour by 2 if it joins two different odd components, and changes nothing otherwise.
* `Split`: three vertices, two of one colour and one of the other.
-/

open SimpleGraph

namespace StrongWormald.Family

section PartA

variable {V : Type*}

/-! ### Components -/

theorem sz_congr {K : SimpleGraph V} {a b : V} (h : K.Reachable a b) : sz K a = sz K b := by
  unfold sz
  congr 1
  ext x
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

theorem sz_pos [Finite V] (K : SimpleGraph V) (a : V) : 1 ≤ sz K a :=
  (Set.ncard_pos).mpr ⟨a, Reachable.refl a⟩

theorem sz_le [Fintype V] (K : SimpleGraph V) (a : V) : sz K a ≤ Fintype.card V := by
  unfold sz
  exact (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card

/-- `S` is a component of `K` with `n` vertices: from every vertex of `S` one reaches exactly the vertices of
`S`. -/
def Comp (K : SimpleGraph V) (S : Finset V) (n : ℕ) : Prop :=
  (∀ x ∈ S, ∀ y, K.Reachable x y ↔ y ∈ S) ∧ S.card = n

theorem Comp.size {K : SimpleGraph V} {S : Finset V} {n : ℕ} (h : Comp K S n) {x : V} (hx : x ∈ S) :
    sz K x = n := by
  unfold sz
  have : {u | K.Reachable x u} = (S : Set V) := by ext y; exact h.1 x hx y
  rw [this, Set.ncard_coe_finset, h.2]

/-- **Certificate.** A set that is connected and closed under adjacency is a component. -/
theorem comp_of_closed {K : SimpleGraph V} {S : Finset V} {n : ℕ} (a : V)
    (hconn : ∀ x ∈ S, K.Reachable a x) (hcl : ∀ x ∈ S, ∀ y, K.Adj x y → y ∈ S) (hn : S.card = n) :
    Comp K S n := by
  refine ⟨fun x hx y => ⟨?_, fun hy => (hconn x hx).symm.trans (hconn y hy)⟩, hn⟩
  rintro ⟨p⟩
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hcl _ hx _ hadj)

/-- **A single vertex.** A vertex with no neighbour of its own colour is a component of `mono G c`. -/
theorem comp_single {G : SimpleGraph V} {c : V → Bool} {m : V} (h : ∀ y, G.Adj m y → c y ≠ c m) :
    Comp (mono G c) {m} 1 := by
  refine comp_of_closed m (fun x hx => by rw [Finset.mem_singleton.mp hx]) (fun x hx y hxy => ?_)
    (Finset.card_singleton m)
  rw [Finset.mem_singleton.mp hx] at hxy
  exact absurd hxy.2.symm (h y hxy.1)

/-- the edges of `G` at `X` go to `Y`, and the edges at `Y` go to `X` -/
def Bip (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) ∧ (∀ y ∈ Y, ∀ x, G.Adj y x → x ∈ X)

theorem Bip.symm {G : SimpleGraph V} {X Y : Finset V} (h : Bip G X Y) : Bip G Y X := ⟨h.2, h.1⟩

/-- **A star.** Let `m` be a vertex of `X`, and let `N` be the set of the neighbours of `m` that have the colour
of `m`.  If `m` is the only vertex of `X` with its colour, then `m` together with `N` is a component of
`mono G c`: a neighbour of the same colour of a vertex of `N` lies in `X`, so it is `m`. -/
theorem comp_star [DecidableEq V] {G : SimpleGraph V} {c : V → Bool} {X Y : Finset V} (hb : Bip G X Y)
    {m : V} (hmX : m ∈ X) {N : Finset V} {n : ℕ} (hN : ∀ y, G.Adj m y ∧ c y = c m ↔ y ∈ N)
    (hm : ∀ x ∈ X, c x = c m → x = m) (hn : N.card = n) : Comp (mono G c) (insert m N) (n + 1) := by
  have hadj : ∀ y ∈ N, (mono G c).Adj m y := fun y hy => ⟨((hN y).mpr hy).1, ((hN y).mpr hy).2.symm⟩
  refine comp_of_closed m (fun x hx => ?_) (fun x hx y hxy => ?_) ?_
  · rcases Finset.mem_insert.mp hx with e | hx
    · rw [e]
    · exact (hadj x hx).reachable
  · rcases Finset.mem_insert.mp hx with e | hx
    · rw [e] at hxy
      exact Finset.mem_insert_of_mem ((hN y).mp ⟨hxy.1, hxy.2.symm⟩)
    · have hxY : x ∈ Y := hb.1 m hmX x (hadj x hx).1
      rw [hm y (hb.2 x hxY y hxy.1) (hxy.2.symm.trans (hadj x hx).2.symm)]
      exact Finset.mem_insert_self _ _
  · rw [Finset.card_insert_of_notMem (fun h => (hadj m h).1.ne rfl), hn]

/-- **A whole colour class.** Let no edge of `G` leave `H`.  If `S` is the set of all vertices of `H` of colour
`e`, and `S` is connected in `mono G c`, then `S` is a component. -/
theorem comp_class {G : SimpleGraph V} {c : V → Bool} {H S : Finset V} {e : Bool} {n : ℕ} (a : V)
    (hH : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H) (hS : ∀ x, x ∈ S ↔ x ∈ H ∧ c x = e)
    (hconn : ∀ x ∈ S, (mono G c).Reachable a x) (hn : S.card = n) : Comp (mono G c) S n :=
  comp_of_closed a hconn (fun x hx y hxy =>
    (hS y).mpr ⟨hH x ((hS x).mp hx).1 y hxy.1, hxy.2.symm.trans ((hS x).mp hx).2⟩) hn

section Sizes

variable [DecidableEq V] {K : SimpleGraph V} {n : ℕ}

omit [DecidableEq V] in
theorem Comp.size1 {x : V} (h : Comp K {x} n) : sz K x = n := h.size (Finset.mem_singleton_self x)

theorem Comp.size2 {x y : V} (h : Comp K {x, y} n) : sz K x = n ∧ sz K y = n :=
  ⟨h.size (by simp), h.size (by simp)⟩

theorem Comp.size3 {x y z : V} (h : Comp K {x, y, z} n) : sz K x = n ∧ sz K y = n ∧ sz K z = n :=
  ⟨h.size (by simp), h.size (by simp), h.size (by simp)⟩

theorem Comp.size4 {x y z w : V} (h : Comp K {x, y, z, w} n) :
    sz K x = n ∧ sz K y = n ∧ sz K z = n ∧ sz K w = n :=
  ⟨h.size (by simp), h.size (by simp), h.size (by simp), h.size (by simp)⟩

theorem card_four {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) : ({x, y, z, w} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxw]),
    Finset.card_eq_three.mpr ⟨y, z, w, hyz, hyw, hzw, rfl⟩]

end Sizes

/-! ### Adding an edge -/

/-- Reachability after adding the edge `uv`. -/
theorem reachable_add_edge {K K' : SimpleGraph V} {u v : V}
    (hK' : ∀ x y, K'.Adj x y ↔ K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (a b : V) :
    K'.Reachable a b ↔ K.Reachable a b ∨ (K.Reachable a u ∧ K.Reachable v b) ∨
      (K.Reachable a v ∧ K.Reachable u b) := by
  have hle : K ≤ K' := fun x y h => (hK' x y).mpr (Or.inl h)
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a x b hadj p ih =>
      rcases (hK' a x).mp hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨h.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h.reachable.trans h1, h2⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨Reachable.refl _, h1⟩)
        · exact Or.inl (h1.symm.trans h2)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inl (h1.symm.trans h2)
  · have huv : K'.Adj u v := (hK' u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact (h1.mono hle).trans (huv.reachable.trans (h2.mono hle))
    · exact (h1.mono hle).trans (huv.symm.reachable.trans (h2.mono hle))

open Classical in
/-- Component sizes after adding the edge `uv`: if `u` and `v` were in different components, these two merge and
their sizes add up; nothing else changes. -/
theorem sz_add_edge [Finite V] {K K' : SimpleGraph V} {u v : V}
    (hK' : ∀ x y, K'.Adj x y ↔ K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (a : V) :
    sz K' a = if ¬ K.Reachable u v ∧ (K.Reachable u a ∨ K.Reachable v a) then sz K u + sz K v
      else sz K a := by
  have hr := reachable_add_edge hK'
  split_ifs with h
  · obtain ⟨huv, ha⟩ := h
    -- the new component of `u` is the union of the old components of `u` and `v`
    have hset : {b | K'.Reachable u b} = {b | K.Reachable u b} ∪ {b | K.Reachable v b} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_union, hr]
      exact ⟨fun h => h.elim Or.inl fun h => h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2),
        fun h => h.elim Or.inl fun h => Or.inr (Or.inl ⟨Reachable.refl _, h⟩)⟩
    have hd : Disjoint {b | K.Reachable u b} {b | K.Reachable v b} := by
      rw [Set.disjoint_left]
      intro b hb1 hb2
      exact huv (hb1.trans hb2.symm)
    have hu : sz K' u = sz K u + sz K v := by
      unfold sz
      rw [hset, Set.ncard_union_eq hd]
    -- and `a` lies in it
    have hau : K'.Reachable u a :=
      ha.elim (fun h => (hr u a).mpr (Or.inl h)) fun h => (hr u a).mpr (Or.inr (Or.inl ⟨Reachable.refl _, h⟩))
    rw [← sz_congr hau, hu]
  · -- a path through the new edge can be replaced by an old one
    have huv : K.Reachable u a ∨ K.Reachable v a → K.Reachable u v := fun ha => by
      by_contra hc; exact h ⟨hc, ha⟩
    unfold sz
    congr 1
    ext b
    simp only [Set.mem_ofPred_eq, hr]
    refine ⟨fun hb => ?_, Or.inl⟩
    rcases hb with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [h1, h1.trans ((huv (Or.inl h1.symm)).trans h2), h1.trans ((huv (Or.inr h1.symm)).symm.trans h2)]

/-! ### Counting odd components -/

/-- the weight that makes every component with an odd number of vertices count 1 in total -/
def q (s : ℕ) : ℚ := if s % 2 = 1 then 1 / s else 0

theorem q_nonneg (s : ℕ) : 0 ≤ q s := by
  unfold q; split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg s)
  · exact le_rfl

theorem mul_q (s : ℕ) : (s : ℚ) * q s = if s % 2 = 1 then 1 else 0 := by
  unfold q
  split_ifs with h
  · have h0 : (s : ℚ) ≠ 0 := by
      have : s ≠ 0 := by rintro rfl; simp at h
      exact_mod_cast this
    field_simp
  · simp

theorem q1 : q 1 = 1 := by norm_num [q]
theorem q2 : q 2 = 0 := by norm_num [q]
theorem q3 : q 3 = 1 / 3 := by norm_num [q]
theorem q4 : q 4 = 0 := by norm_num [q]

/-- Every vertex of `H` with colour `d` that lies in an odd component with `s` vertices counts `1/s`.
If `H` is a union of whole components, this is the number of odd components of colour `d` inside `H`. -/
noncomputable def oddOn (K : SimpleGraph V) (c : V → Bool) (d : Bool) (H : Finset V) : ℚ :=
  ∑ a ∈ H, if c a = d then q (sz K a) else 0

theorem oddOn_nonneg (K : SimpleGraph V) (c : V → Bool) (d : Bool) (H : Finset V) :
    0 ≤ oddOn K c d H :=
  Finset.sum_nonneg fun a _ => by split_ifs; exacts [q_nonneg _, le_rfl]

/-- the sum over two disjoint sets of vertices splits -/
theorem oddOn_union [DecidableEq V] (K : SimpleGraph V) (c : V → Bool) (d : Bool) {H₁ H₂ : Finset V}
    (h : Disjoint H₁ H₂) : oddOn K c d (H₁ ∪ H₂) = oddOn K c d H₁ + oddOn K c d H₂ :=
  Finset.sum_union h

theorem sum_reachable [Fintype V] (K : SimpleGraph V) (u : V) (x : ℚ) [DecidablePred (K.Reachable u)] :
    ∑ a, (if K.Reachable u a then x else 0) = sz K u * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold sz
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  simp

open Classical in
/-- **Merge lemma.**  Let `K` have no edge between the two colours, and let `K'` be `K` with one more edge `uv`
inside a colour.  If `u` and `v` were in two different components of `K` and both had an odd number of vertices,
then the colour of `u` loses two odd components.  In every other case no count changes. -/
theorem odd_add_edge [Fintype V] {K K' : SimpleGraph V} {c : V → Bool} {u v : V}
    (hK : ∀ x y, K.Reachable x y → c x = c y) (hc : c u = c v)
    (hK' : ∀ x y, K'.Adj x y ↔ K.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (d : Bool) :
    oddOn K' c d Finset.univ = oddOn K c d Finset.univ -
      if c u = d ∧ ¬ K.Reachable u v ∧ sz K u % 2 = 1 ∧ sz K v % 2 = 1 then 2 else 0 := by
  by_cases huv : K.Reachable u v
  · -- `u` and `v` are already in one component: nothing changes
    have hsz : ∀ a, sz K' a = sz K a := fun a => by
      rw [sz_add_edge hK' a]; simp only [huv, not_true_eq_false, false_and, ite_false]
    simp [oddOn, hsz, huv]
  · -- the components of `u` and `v` merge; every vertex of them changes its weight
    have key : ∀ a, (if c a = d then q (sz K' a) else 0) = (if c a = d then q (sz K a) else 0) +
        ((if K.Reachable u a then (if c u = d then q (sz K u + sz K v) - q (sz K u) else 0) else 0) +
         (if K.Reachable v a then (if c u = d then q (sz K u + sz K v) - q (sz K v) else 0) else 0)) := by
      intro a
      rw [sz_add_edge hK' a]
      by_cases h1 : K.Reachable u a
      · have h2 : ¬ K.Reachable v a := fun h2 => huv (h1.trans h2.symm)
        have h3 : c a = c u := (hK _ _ h1).symm
        have e : sz K a = sz K u := (sz_congr h1).symm
        simp only [h1, h2, huv, h3, e, not_false_eq_true, true_and, true_or, ite_true, ite_false]
        split_ifs <;> ring
      · by_cases h2 : K.Reachable v a
        · have h3 : c a = c u := ((hK _ _ h2).symm).trans hc.symm
          have e : sz K a = sz K v := (sz_congr h2).symm
          simp only [h1, h2, huv, h3, e, not_false_eq_true, true_and, or_true, ite_true, ite_false]
          split_ifs <;> ring
        · simp only [h1, h2, or_self, and_false, ite_false, add_zero]
    unfold oddOn
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_reachable, sum_reachable]
    by_cases hd : c u = d
    · simp only [hd, ite_true, huv, not_false_eq_true, true_and]
      have e1 := mul_q (sz K u)
      have e2 := mul_q (sz K v)
      have e3 := mul_q (sz K u + sz K v)
      push_cast at e3
      rcases Nat.mod_two_eq_zero_or_one (sz K u) with hm | hm <;>
        rcases Nat.mod_two_eq_zero_or_one (sz K v) with hn | hn <;>
        split_ifs at e1 e2 e3 ⊢ <;> first | (exfalso; omega) | linarith
    · simp [hd]

/-- the colour classes after adding the edge `uv` to `G`: the edge is added if `u` and `v` have the same colour -/
theorem mono_add_adj {G G' : SimpleGraph V} {c : V → Bool} {u v : V}
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (x y : V) :
    (mono G' c).Adj x y ↔ (mono G c).Adj x y ∨ (c u = c v ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases (hG' x y).mp h1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨h, h2⟩, Or.inr ⟨h2, Or.inl ⟨rfl, rfl⟩⟩, Or.inr ⟨h2.symm, Or.inr ⟨rfl, rfl⟩⟩]
  · rintro (⟨h1, h2⟩ | ⟨hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [⟨(hG' x y).mpr (Or.inl h1), h2⟩, ⟨(hG' _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hc⟩,
      ⟨(hG' _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hc.symm⟩]

theorem mono_add_eq {G G' : SimpleGraph V} {c : V → Bool} {u v : V}
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (hc : c u ≠ c v) :
    mono G' c = mono G c := by
  ext x y
  rw [mono_add_adj hG']
  simp [hc]

open Classical in
/-- **The merge lemma for a link `uv` added to `G`.**  A link between different colours changes nothing.  A link
inside a colour lowers the number of odd components of that colour by 2 if it joins two different odd components,
and changes nothing otherwise. -/
theorem odd_mono_add [Fintype V] {G G' : SimpleGraph V} {c : V → Bool} {u v : V}
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (d : Bool) :
    oddOn (mono G' c) c d Finset.univ = oddOn (mono G c) c d Finset.univ -
      if c u = c v ∧ c u = d ∧ ¬ (mono G c).Reachable u v ∧ sz (mono G c) u % 2 = 1 ∧
        sz (mono G c) v % 2 = 1 then 2 else 0 := by
  by_cases hc : c u = c v
  · rw [odd_add_edge (K := mono G c) (K' := mono G' c) (fun x y h => reachable_colour h) hc
      (fun x y => by rw [mono_add_adj hG', and_iff_right hc]) d]
    simp only [hc, true_and]
  · rw [mono_add_eq hG' hc]
    simp only [hc, false_and, ite_false, sub_zero]

/-- a link that is not inside the colour of `a` does not change the component of `a` -/
theorem sz_mono_add_of_ne [Finite V] {G G' : SimpleGraph V} {c : V → Bool} {u v : V}
    (hG' : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) (a : V)
    (ha : c u = c v → c a ≠ c u) : sz (mono G' c) a = sz (mono G c) a := by
  classical
  by_cases hc : c u = c v
  · rw [sz_add_edge (K := mono G c) (K' := mono G' c) (u := u) (v := v)
      (fun x y => by rw [mono_add_adj hG', and_iff_right hc]) a]
    have h1 : ¬ (mono G c).Reachable u a := fun h => ha hc (reachable_colour h).symm
    have h2 : ¬ (mono G c).Reachable v a := fun h => ha hc ((reachable_colour h).symm.trans hc.symm)
    simp only [h1, h2, or_self, and_false, ite_false]
  · rw [mono_add_eq hG' hc]

/-! ### Back to the weighted sum of `Basic.lean` -/

theorem wt_eq_q {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 11) : (wt s : ℚ) = 3465 * q s := by
  interval_cases s <;> norm_num [wt, q]

/-- If colour `A` has `σ` more odd components than the other colour, the weighted sum is `± σ * 3465`.
(On at most 11 vertices every odd component size divides `3465`.) -/
theorem sum_of_surplus [Fintype V] (hV : Fintype.card V ≤ 11) (K : SimpleGraph V) (c : V → Bool) (A : Bool)
    (σ : ℤ) (e : oddOn K c A Finset.univ = oddOn K c (!A) Finset.univ + σ) :
    ∑ a, sgn (c a) * wt (sz K a) = sgn A * σ * 3465 := by
  have key : ((∑ a, sgn (c a) * wt (sz K a) : ℤ) : ℚ) =
      3465 * (oddOn K c true Finset.univ - oddOn K c false Finset.univ) := by
    unfold oddOn
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [wt_eq_q (sz_pos K a) ((sz_le K a).trans hV)]
    cases c a <;> simp [sgn]
  apply Int.cast_injective (α := ℚ)
  rw [key]
  cases A <;> simp [sgn] at e ⊢ <;> linarith

/-! ### Three vertices with two colours -/

theorem eq_not_of_ne {x d : Bool} (h : x ≠ d) : x = !d := by cases x <;> cases d <;> simp_all

theorem eq_of_ne_not {x d : Bool} (h : x ≠ !d) : x = d := by cases x <;> cases d <;> simp_all

section Three

variable [DecidableEq V]

/-- `p` is the only vertex of `{p, p'}` with its colour, if `p'` has the other colour -/
theorem pair_only {c : V → Bool} {X : Finset V} {p p' : V} (hX : X = {p, p'}) (hne : c p' ≠ c p) :
    ∀ x ∈ X, c x = c p → x = p := by
  intro x hx hc
  rw [hX] at hx
  rcases Finset.mem_insert.mp hx with e | e
  · exact e
  · rw [Finset.mem_singleton.mp e] at hc
    exact absurd hc hne

/-- The three vertices of `T` are `u`, `v`, `w`; `u` and `v` have colour `d` and `w` has the other colour. -/
structure Split (c : V → Bool) (T : Finset V) (u v w : V) (d : Bool) : Prop where
  eq : T = {u, v, w}
  uv : u ≠ v
  uw : u ≠ w
  vw : v ≠ w
  cu : c u = d
  cv : c v = d
  cw : c w = !d

namespace Split

variable {c : V → Bool} {T : Finset V} {u v w x : V} {d : Bool}

theorem mu (h : Split c T u v w d) : u ∈ T := by rw [h.eq]; simp
theorem mv (h : Split c T u v w d) : v ∈ T := by rw [h.eq]; simp
theorem mw (h : Split c T u v w d) : w ∈ T := by rw [h.eq]; simp

theorem swap (h : Split c T u v w d) : Split c T v u w d :=
  ⟨by rw [h.eq, Finset.insert_comm], h.uv.symm, h.vw, h.uw, h.cv, h.cu, h.cw⟩

theorem cases (h : Split c T u v w d) (hx : x ∈ T) : x = u ∨ x = v ∨ x = w := by
  rw [h.eq] at hx
  simpa using hx

theorem sum {α : Type*} [AddCommMonoid α] (h : Split c T u v w d) (f : V → α) :
    ∑ a ∈ T, f a = f u + f v + f w := by
  rw [h.eq, Finset.sum_insert (by simp [h.uv, h.uw]), Finset.sum_pair h.vw, add_assoc]

/-- a vertex of `T` with colour `d` is `u` or `v` -/
theorem of_col (h : Split c T u v w d) (hx : x ∈ T) (hc : c x = d) : x = u ∨ x = v := by
  rcases h.cases hx with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · rw [e, h.cw] at hc; simp at hc

/-- a vertex of `T` other than `w` has colour `d` -/
theorem col_of_ne (h : Split c T u v w d) (hx : x ∈ T) (hne : x ≠ w) : c x = d := by
  rcases h.cases hx with e | e | e
  · rw [e, h.cu]
  · rw [e, h.cv]
  · exact absurd e hne

/-- `w` is the only vertex of `T` with its colour -/
theorem only (h : Split c T u v w d) (hx : x ∈ T) (hc : c x = c w) : x = w := by
  by_contra hne
  rw [h.col_of_ne hx hne, h.cw] at hc
  simp at hc

/-- the vertices of `T` with colour `d` are `u` and `v` -/
theorem maj (h : Split c T u v w d) : x ∈ T ∧ c x = d ↔ x ∈ ({u, v} : Finset V) := by
  constructor
  · rintro ⟨hx, hc⟩
    rcases h.of_col hx hc with e | e <;> simp [e]
  · intro hx
    rcases Finset.mem_insert.mp hx with e | e
    · rw [e]; exact ⟨h.mu, h.cu⟩
    · rw [Finset.mem_singleton.mp e]; exact ⟨h.mv, h.cv⟩

/-- the only vertex of `T` with the colour of `w` is `w` -/
theorem min (h : Split c T u v w d) : x ∈ T ∧ c x = c w ↔ x ∈ ({w} : Finset V) := by
  constructor
  · rintro ⟨hx, hc⟩
    exact Finset.mem_singleton.mpr (h.only hx hc)
  · intro hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨h.mw, rfl⟩

end Split

/-- Pigeonhole: three vertices have one colour, or two of them agree and the third differs. -/
theorem split3 (c : V → Bool) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∃ d, c x = d ∧ c y = d ∧ c z = d) ∨ ∃ u v w d, Split c {x, y, z} u v w d := by
  by_cases h1 : c x = c y
  · by_cases h2 : c y = c z
    · exact Or.inl ⟨c x, rfl, h1.symm, (h1.trans h2).symm⟩
    · exact Or.inr ⟨x, y, z, c x, rfl, hxy, hxz, hyz, rfl, h1.symm,
        eq_not_of_ne fun e => h2 (h1.symm.trans e.symm)⟩
  · by_cases h2 : c y = c z
    · exact Or.inr ⟨y, z, x, c y, by rw [Finset.insert_comm x y, Finset.pair_comm x z], hyz, hxy.symm,
        hxz.symm, rfl, h2.symm, eq_not_of_ne h1⟩
    · refine Or.inr ⟨x, z, y, c x, by rw [Finset.pair_comm y z], hxz, hxy, hyz.symm, rfl, ?_,
        eq_not_of_ne fun e => h1 e.symm⟩
      rw [eq_not_of_ne h1, eq_not_of_ne (Ne.symm h2)]

/-- The number of pairs of different colours between two such triples: `2·1 + 1·2 = 4` if the same colour has two
vertices in both, and `2·2 + 1·1 = 5` otherwise. -/
theorem two_splits {c : V → Bool} {X Y : Finset V} {u₁ v₁ w₁ u₂ v₂ w₂ : V} {d d₂ : Bool}
    (h1 : Split c X u₁ v₁ w₁ d) (h2 : Split c Y u₂ v₂ w₂ d₂) :
    ∑ x ∈ X, ∑ y ∈ Y, (if c x ≠ c y then 1 else 0 : ℕ) = if d₂ = d then 4 else 5 := by
  simp only [h2.sum]
  rw [h1.sum]
  simp only [h1.cu, h1.cv, h1.cw, h2.cu, h2.cv, h2.cw]
  cases d <;> cases d₂ <;> simp

end Three

end PartA

end StrongWormald.Family
