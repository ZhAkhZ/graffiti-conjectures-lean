import StrongWormaldFamily.Block
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

/-!
# From bit masks to graphs

`block_surplus`: in every block the weighted surplus of one colour is `±3465` (one odd component more).
`block_plain`: if all 11 vertices pick an edge, the root picks the outside edge and the surplus belongs to the other colour.
-/

open SimpleGraph

namespace StrongWormald.Family

theorem testBit_mask (c : Fin 11 → Bool) (a : Fin 11) : (mask c).testBit a = c a := by
  have h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool, ∀ a : Fin 11,
      (mask ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]).testBit a =
        ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] a := by decide +kernel
  have hc : c = ![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10] := by
    funext a; fin_cases a <;> rfl
  have := h (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) a
  rwa [← hc] at this

theorem mask_lt (c : Fin 11 → Bool) : mask c < 2048 := by
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have := h (c 0); have := h (c 1); have := h (c 2); have := h (c 3); have := h (c 4)
  have := h (c 5); have := h (c 6); have := h (c 7); have := h (c 8); have := h (c 9)
  have := h (c 10)
  unfold mask; omega

theorem testBit_nbM : ∀ a b : Fin 11, (nbM a).testBit b = true ↔ QG.Adj a b := by decide +kernel

theorem nbM_lt : ∀ a b : ℕ, a < 11 → (nbM a).testBit b = true → b < 11 := by
  intro a b ha hb
  by_contra h
  have h1 : nbM a < 2 ^ 11 := by interval_cases a <;> decide
  have h2 : nbM a < 2 ^ b := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow h2] at hb
  exact Bool.false_ne_true hb

theorem testBit_colM (c : Fin 11 → Bool) (a b : Fin 11) :
    (colM (mask c) a).testBit b = true ↔ c a = c b := by
  unfold colM
  rw [testBit_mask]
  cases ha : c a
  · have : 2047 - mask c = 2 ^ 11 - (mask c + 1) := by omega
    simp only [Bool.false_eq_true, ite_false]
    rw [this, Nat.testBit_two_pow_sub_succ (mask_lt c), testBit_mask]
    have hb : (b : ℕ) < 11 := b.2
    cases c b <;> simp
  · simp only [ite_true]
    rw [testBit_mask]
    cases c b <;> simp

theorem testBit_stepL (D R b : ℕ) (l : List ℕ) : ∀ s, (stepL D R l s).testBit b = true ↔
    s.testBit b = true ∨ ∃ a ∈ l, R.testBit a = true ∧ (nbM a).testBit b = true ∧
      D.testBit b = true := by
  induction l with
  | nil => intro s; simp [stepL]
  | cons a l ih =>
    intro s
    have h : stepL D R (a :: l) s = stepL D R l (if R.testBit a then s ||| (nbM a &&& D) else s) :=
      rfl
    rw [h, ih]
    by_cases hR : R.testBit a = true
    · simp only [hR, ite_true, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true,
        Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨a', h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, hR, h⟩
        · exact Or.inr ⟨a', Or.inr h1, h2⟩
      · rintro (h | ⟨a', rfl | h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h2.2)
        · exact Or.inr ⟨a', h1, h2⟩
    · simp only [hR, ite_false, List.mem_cons, Bool.false_eq_true]
      constructor
      · rintro (h | ⟨a', h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a', Or.inr h1, h2⟩
      · rintro (h | ⟨a', rfl | h1, h2⟩)
        · exact Or.inl h
        · exact absurd h2.1 hR
        · exact Or.inr ⟨a', h1, h2⟩

theorem testBit_step (D R b : ℕ) : (step D R).testBit b = true ↔
    R.testBit b = true ∨ ∃ a < 11, R.testBit a = true ∧ (nbM a).testBit b = true ∧
      D.testBit b = true := by
  unfold step
  rw [testBit_stepL]
  simp only [List.mem_range]

/-- every bit of `R` is a vertex reachable from `a` -/
def Sound (c : Fin 11 → Bool) (a : Fin 11) (R : ℕ) : Prop :=
  ∀ b, R.testBit b = true → ∃ h : b < 11, (mono QG c).Reachable a ⟨b, h⟩

theorem sound_step (c : Fin 11 → Bool) (a : Fin 11) (R : ℕ) (h : Sound c a R) :
    Sound c a (step (colM (mask c) a) R) := by
  intro b hb
  rcases (testBit_step _ _ _).mp hb with h1 | ⟨u, hu, h1, h2, h3⟩
  · exact h b h1
  · have hb' := nbM_lt u b hu h2
    obtain ⟨_, hr⟩ := h u h1
    refine ⟨hb', hr.trans (Adj.reachable ?_)⟩
    have h2' := (testBit_nbM ⟨u, hu⟩ ⟨b, hb'⟩).mp h2
    have h3' := (testBit_colM c a ⟨b, hb'⟩).mp h3
    exact ⟨h2', (reachable_colour hr).symm.trans h3'⟩

theorem sound_grow (c : Fin 11 → Bool) (a : Fin 11) : ∀ n R, Sound c a R →
    Sound c a (grow (colM (mask c) a) n R)
  | 0, _, h => h
  | n + 1, R, h => sound_grow c a n _ (sound_step c a R h)

theorem grow_mono (D b : ℕ) : ∀ n R, R.testBit b = true → (grow D n R).testBit b = true
  | 0, _, h => h
  | n + 1, R, h => grow_mono D b n _ ((testBit_step _ _ _).mpr (Or.inl h))

theorem compM_spec (c : Fin 11 → Bool) (h : closedM (mask c) = true) (a b : Fin 11) :
    (compM (mask c) a).testBit b = true ↔ (mono QG c).Reachable a b := by
  constructor
  · intro hb
    have h0 : Sound c a (2 ^ (a : ℕ)) := by
      intro b hb
      rw [Nat.testBit_two_pow] at hb
      have : (a : ℕ) = b := by simpa using hb
      subst this
      exact ⟨a.2, Reachable.refl _⟩
    exact (sound_grow c a 7 _ h0 b hb).2
  · rintro ⟨p⟩
    have hcl : step (colM (mask c) a) (compM (mask c) a) = compM (mask c) a := by
      have := List.all_eq_true.mp h a (List.mem_range.mpr a.2)
      exact beq_iff_eq.mp this
    have key : ∀ {u v : Fin 11} (_ : (mono QG c).Walk u v), c a = c u →
        (compM (mask c) a).testBit u = true → (compM (mask c) a).testBit v = true := by
      intro u v p
      induction p with
      | nil => exact fun _ h => h
      | @cons u w v hadj p ih =>
        intro hc hu
        refine ih (hc.trans hadj.2) ?_
        rw [← hcl, testBit_step]
        exact Or.inr ⟨u, u.2, hu, (testBit_nbM u w).mpr hadj.1,
          (testBit_colM c a w).mpr (hc.trans hadj.2)⟩
    refine key p rfl ?_
    exact grow_mono _ _ 7 _ (by rw [Nat.testBit_two_pow]; simp)

theorem pop_eq (R : ℕ) : pop R = ∑ a : Fin 11, (R.testBit a).toNat := by
  simp [pop, List.range_succ, Fin.sum_univ_succ, add_assoc]

theorem pop_compM (c : Fin 11 → Bool) (h : closedM (mask c) = true) (a : Fin 11) :
    pop (compM (mask c) a) = sz (mono QG c) a := by
  classical
  have hs : {u | (mono QG c).Reachable a u} =
      ((Finset.univ.filter fun b : Fin 11 => (compM (mask c) a).testBit b = true : Finset _) :
        Set (Fin 11)) := by
    ext b; simp [compM_spec c h a b]
  unfold sz
  rw [hs, Set.ncard_coe_finset, Finset.card_filter, pop_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases (compM (mask c) a).testBit b <;> rfl

theorem sumM_eq (c : Fin 11 → Bool) (h : closedM (mask c) = true) :
    sumM (mask c) = ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) := by
  have h1 : sumM (mask c) =
      ∑ a : Fin 11, sgn ((mask c).testBit a) * wt (pop (compM (mask c) a)) := by
    simp [sumM, List.range_succ, Fin.sum_univ_succ, add_assoc]
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [testBit_mask, pop_compM c h]

/-! ### The conditions -/

/-- the conditions satisfied by the colouring of any block -/
structure BlockOK (c : Fin 11 → Bool) : Prop where
  opp : ∀ a, a ≠ 9 → ∃ b, QG.Adj a b ∧ c a ≠ c b
  no_c4 : ∀ a b d e, QG.Adj a b → QG.Adj b d → QG.Adj d e → QG.Adj e a → a ≠ d → b ≠ e →
    ¬ (c a = c b ∧ c b = c d ∧ c d = c e)
  no_k23 : ∀ p q r s t, p ≠ q → r ≠ s → r ≠ t → s ≠ t → QG.Adj p r → QG.Adj p s → QG.Adj p t →
    QG.Adj q r → QG.Adj q s → QG.Adj q t → ¬ (c p = c q ∧ c r = c s ∧ c s = c t ∧ c p ≠ c r)

theorem mono4_false {c : Fin 11 → Bool} (h : BlockOK c) (a b d e : Fin 11)
    (h1 : QG.Adj a b) (h2 : QG.Adj b d) (h3 : QG.Adj d e) (h4 : QG.Adj e a) (h5 : a ≠ d)
    (h6 : b ≠ e) : mono4 (mask c) a b d e = false := by
  rw [Bool.eq_false_iff]
  intro hm
  simp only [mono4, testBit_mask, Bool.and_eq_true, beq_iff_eq] at hm
  exact h.no_c4 a b d e h1 h2 h3 h4 h5 h6 ⟨hm.1.1, hm.1.2, hm.2⟩

theorem k23_false {c : Fin 11 → Bool} (h : BlockOK c) (p q r s t : Fin 11) (h1 : p ≠ q)
    (h2 : r ≠ s) (h3 : r ≠ t) (h4 : s ≠ t) (h5 : QG.Adj p r) (h6 : QG.Adj p s) (h7 : QG.Adj p t)
    (h8 : QG.Adj q r) (h9 : QG.Adj q s) (h10 : QG.Adj q t) :
    k23 (mask c) p q r s t = false := by
  rw [Bool.eq_false_iff]
  intro hm
  simp only [k23, testBit_mask, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
  exact h.no_k23 p q r s t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⟨hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩

theorem opp_mask {c : Fin 11 → Bool} (h : BlockOK c) (a : Fin 11) (ha : a ≠ 9) :
    (nbM a &&& (2047 - colM (mask c) a)) ≠ 0 := by
  obtain ⟨b, hb, hc⟩ := h.opp a ha
  intro h0
  have h1 : (nbM a &&& (2047 - colM (mask c) a)).testBit b = true := by
    rw [Nat.testBit_land, (testBit_nbM a b).mpr hb, Bool.true_and]
    have hlt : colM (mask c) a < 2 ^ 11 := by
      have := mask_lt c
      unfold colM; split <;> omega
    have : 2047 - colM (mask c) a = 2 ^ 11 - (colM (mask c) a + 1) := by omega
    rw [this, Nat.testBit_two_pow_sub_succ hlt]
    have h2 : (colM (mask c) a).testBit b = false := by
      rw [Bool.eq_false_iff]; intro h3; exact hc ((testBit_colM c a b).mp h3)
    have hb' : (b : ℕ) < 11 := b.2
    simp [h2]
  rw [h0] at h1
  simp at h1

theorem baseM_true {c : Fin 11 → Bool} (h : BlockOK c) : baseM (mask c) = true := by
  have h1 : ((List.range 11).all fun a => a == 9 ||
      (nbM a &&& (2047 - colM (mask c) a)) != 0) = true := by
    rw [List.all_eq_true]
    intro a ha
    have ha' := List.mem_range.mp ha
    by_cases h9 : a = 9
    · simp [h9]
    · have := opp_mask h ⟨a, ha'⟩ (fun hh => h9 (congrArg Fin.val hh))
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact Or.inr this
  have m1 := mono4_false h 0 4 1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m2 := mono4_false h 0 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m3 := mono4_false h 1 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m4 := mono4_false h 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m5 := mono4_false h 1 3 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m6 := mono4_false h 6 8 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m7 := mono4_false h 6 8 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m8 := mono4_false h 6 9 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k1 := k23_false h 4 5 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2 := k23_false h 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3 := k23_false h 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold baseM
  rw [h1]
  simp only [show ((0 : Fin 11) : ℕ) = 0 from rfl, show ((1 : Fin 11) : ℕ) = 1 from rfl,
    show ((2 : Fin 11) : ℕ) = 2 from rfl, show ((3 : Fin 11) : ℕ) = 3 from rfl,
    show ((4 : Fin 11) : ℕ) = 4 from rfl, show ((5 : Fin 11) : ℕ) = 5 from rfl,
    show ((6 : Fin 11) : ℕ) = 6 from rfl, show ((7 : Fin 11) : ℕ) = 7 from rfl,
    show ((8 : Fin 11) : ℕ) = 8 from rfl, show ((9 : Fin 11) : ℕ) = 9 from rfl,
    show ((10 : Fin 11) : ℕ) = 10 from rfl] at m1 m2 m3 m4 m5 m6 m7 m8 k1 k2 k3
  simp [m1, m2, m3, m4, m5, m6, m7, m8, k1, k2, k3]

theorem chk_mask (c : Fin 11 → Bool) : chk (mask c) = true :=
  List.all_eq_true.mp chk_all _ (List.mem_range.mpr (mask_lt c))

/-- Lemma 3: in every block one colour has exactly one odd component more. -/
theorem block_surplus {c : Fin 11 → Bool} (h : BlockOK c) :
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = 3465 ∨
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = -3465 := by
  have hk := chk_mask c
  simp only [chk, baseM_true h, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hk
  rw [← sumM_eq c hk.1.1]
  exact hk.1.2

/-! ### Plain blocks -/

theorem bi_iff (c : Fin 11 → Bool) (e : Fin 16) :
    biM (mask c) e = true ↔ c (qa e) ≠ c (qb e) := by
  simp only [biM, testBit_mask, bne_iff_ne]

/-- `R a e` means: vertex `a` of the block picks edge `e` of the block. -/
structure Picks (c : Fin 11 → Bool) (R : Fin 11 → Fin 16 → Prop) : Prop where
  bi : ∀ a e, R a e → c (qa e) ≠ c (qb e)
  mem : ∀ a e, R a e → a = qa e ∨ a = qb e
  uniq : ∀ a e e', R a e → R a e' → e = e'
  inj : ∀ a b e, R a e → R b e → a = b
  cover : ∀ e, c (qa e) ≠ c (qb e) → ∃ a, R a e
  ex : ∀ a, a ≠ 9 → ∃ e, R a e

/-- edges inside `S` are picked by different vertices of `S` -/
theorem in_le {c : Fin 11 → Bool} {R : Fin 11 → Fin 16 → Prop} (h : Picks c R) (S : ℕ) :
    inM (mask c) S ≤ (Finset.univ.filter fun a : Fin 11 => S.testBit a = true).card := by
  classical
  have h1 : inM (mask c) S = (Finset.univ.filter fun e : Fin 16 =>
      (biM (mask c) e && S.testBit (qa e) && S.testBit (qb e)) = true).card := by
    rfl
  rw [h1]
  have hc : ∀ e : Fin 16, ∃ a, c (qa e) ≠ c (qb e) → R a e := by
    intro e
    by_cases hb : c (qa e) ≠ c (qb e)
    · obtain ⟨a, ha⟩ := h.cover e hb; exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hh => absurd hh hb⟩
  choose f hf using hc
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bool.and_eq_true] at he ⊢
    have := hf e ((bi_iff c e).mp he.1.1)
    rcases h.mem _ _ this with h2 | h2 <;> rw [h2]
    · exact he.1.2
    · exact he.2
  · intro e he e' he' hee
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bool.and_eq_true] at he he'
    have h2 := hf e ((bi_iff c e).mp he.1.1)
    have h3 := hf e' ((bi_iff c e').mp he'.1.1)
    rw [← hee] at h3
    exact h.uniq _ _ _ h2 h3

/-- vertices of `S` pick different edges, all touching `S` -/
theorem le_touch {c : Fin 11 → Bool} {R : Fin 11 → Fin 16 → Prop} (h : Picks c R) (S : ℕ)
    (hS : ∀ a : Fin 11, S.testBit a = true → ∃ e, R a e) :
    (Finset.univ.filter fun a : Fin 11 => S.testBit a = true).card ≤ touchM (mask c) S := by
  classical
  have h1 : touchM (mask c) S = (Finset.univ.filter fun e : Fin 16 =>
      (biM (mask c) e && (S.testBit (qa e) || S.testBit (qb e))) = true).card := by
    rfl
  rw [h1]
  have hc : ∀ a : Fin 11, ∃ e, S.testBit a = true → R a e := by
    intro a
    by_cases hb : S.testBit a = true
    · obtain ⟨e, he⟩ := hS a hb; exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun hh => absurd hh hb⟩
  choose f hf using hc
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Bool.and_eq_true, Bool.or_eq_true] at ha ⊢
    have h2 := hf a ha
    refine ⟨(bi_iff c _).mpr (h.bi _ _ h2), ?_⟩
    rcases h.mem _ _ h2 with h3 | h3
    · left; rw [← h3]; exact ha
    · right; rw [← h3]; exact ha
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have h2 := hf a ha
    have h3 := hf b hb
    rw [← hab] at h3
    exact h.inj _ _ _ h2 h3

/-- Lemma 4: in a plain block the root picks no edge of the block, and the surplus belongs to the
colour opposite to the colour of the root. -/
theorem block_plain {c : Fin 11 → Bool} (h : BlockOK c) {R : Fin 11 → Fin 16 → Prop}
    (hR : Picks c R) : (¬ ∃ e, R 9 e) ∧
    ∑ a : Fin 11, sgn (c a) * wt (sz (mono QG c) a) = -(sgn (c 9) * 3465) := by
  have a1 := in_le hR 2047
  have a2 := in_le hR 1535
  have a3 := le_touch hR 1535 (fun a ha => hR.ex a (by rintro rfl; exact absurd ha (by decide)))
  have a4 := le_touch hR 319 (fun a ha => hR.ex a (by rintro rfl; exact absurd ha (by decide)))
  have a5 := le_touch hR 1087 (fun a ha => hR.ex a (by rintro rfl; exact absurd ha (by decide)))
  rw [show (Finset.univ.filter fun a : Fin 11 => (2047 : ℕ).testBit a = true).card = 11 by decide] at a1
  rw [show (Finset.univ.filter fun a : Fin 11 => (1535 : ℕ).testBit a = true).card = 10 by decide] at a2 a3
  rw [show (Finset.univ.filter fun a : Fin 11 => (319 : ℕ).testBit a = true).card = 7 by decide] at a4
  rw [show (Finset.univ.filter fun a : Fin 11 => (1087 : ℕ).testBit a = true).card = 7 by decide] at a5
  have hp : plainM (mask c) = true := by simp [plainM, a1, a2, a3, a4, a5]
  have hk := chk_mask c
  simp only [chk, baseM_true h, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hk
  have h9 : (mask c).testBit 9 = c 9 := testBit_mask c 9
  rw [h9] at hk
  refine ⟨fun h9 => ?_, by rw [← sumM_eq c hk.1.1]; exact hk.2.1⟩
  have a6 := le_touch hR 2047 (fun a _ => by
    by_cases ha : a = 9
    · rw [ha]; exact h9
    · exact hR.ex a ha)
  rw [show (Finset.univ.filter fun a : Fin 11 => (2047 : ℕ).testBit a = true).card = 11 by decide,
    hk.2.2] at a6
  omega

end StrongWormald.Family
