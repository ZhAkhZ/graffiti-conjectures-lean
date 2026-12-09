/-
The bicirculant `B(m; R, S, T)` of Bonvicini, Pisanski and Žitnik and a lifting
criterion for Hamilton cycles.

Reference for the definition: S. Bonvicini, T. Pisanski, A. Žitnik,
"Hamilton cycles in bicirculants with non-coprime connection sets",
arXiv:2611.05531v1, Section 1.
-/
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open SimpleGraph

namespace Bicirculant

/-! ## The graph `B(m; R, S, T)` -/

/-- The vertex set `{u_0, …, u_{m-1}, v_0, …, v_{m-1}}`:
`Sum.inl i` is the outer vertex `u_i`, `Sum.inr i` is the inner vertex `v_i`. -/
abbrev Vertex (m : ℕ) := ZMod m ⊕ ZMod m

/-- The edge set of `B(m; R, S, T)`, transcribed from the paper:
`{u_i u_{i+j} | j ∈ R} ∪ {v_i v_{i+j} | j ∈ T} ∪ {u_i v_{i+j} | j ∈ S}`. -/
def edges (m : ℕ) (R S T : Set (ZMod m)) : Set (Sym2 (Vertex m)) :=
  {e | ∃ i : ZMod m, ∃ j ∈ R, e = s(Sum.inl i, Sum.inl (i + j))} ∪
  {e | ∃ i : ZMod m, ∃ j ∈ T, e = s(Sum.inr i, Sum.inr (i + j))} ∪
  {e | ∃ i : ZMod m, ∃ j ∈ S, e = s(Sum.inl i, Sum.inr (i + j))}

/-- The bicirculant `B(m; R, S, T)` as a simple graph. -/
def B (m : ℕ) (R S T : Set (ZMod m)) : SimpleGraph (Vertex m) :=
  SimpleGraph.fromEdgeSet (edges m R S T)

variable {m : ℕ} {R S T : Set (ZMod m)}

/-- Outer edge of type `j`: `u_i ~ u_{i+j}` for `j ∈ R`, `j ≠ 0`. -/
theorem adj_outer (i : ZMod m) {j : ZMod m} (hj : j ∈ R) (h0 : j ≠ 0) :
    (B m R S T).Adj (Sum.inl i) (Sum.inl (i + j)) := by
  refine (fromEdgeSet_adj _).2 ⟨Or.inl (Or.inl ⟨i, j, hj, rfl⟩), ?_⟩
  intro h
  exact h0 (by simpa using Sum.inl.inj h)

/-- Inner edge of type `j`: `v_i ~ v_{i+j}` for `j ∈ T`, `j ≠ 0`. -/
theorem adj_inner (i : ZMod m) {j : ZMod m} (hj : j ∈ T) (h0 : j ≠ 0) :
    (B m R S T).Adj (Sum.inr i) (Sum.inr (i + j)) := by
  refine (fromEdgeSet_adj _).2 ⟨Or.inl (Or.inr ⟨i, j, hj, rfl⟩), ?_⟩
  intro h
  exact h0 (by simpa using Sum.inr.inj h)

/-- Spoke of type `j`: `u_i ~ v_{i+j}` for `j ∈ S`. -/
theorem adj_spoke (i : ZMod m) {j : ZMod m} (hj : j ∈ S) :
    (B m R S T).Adj (Sum.inl i) (Sum.inr (i + j)) :=
  (fromEdgeSet_adj _).2 ⟨Or.inr ⟨i, j, hj, rfl⟩, Sum.inl_ne_inr⟩

/-! ### Exact description of adjacency

The following three lemmas show that `B m R S T` has exactly the edges listed in the paper
(and no others); they are not needed for the Hamiltonicity proof. -/

theorem adj_inl_inl_iff {i k : ZMod m} :
    (B m R S T).Adj (Sum.inl i) (Sum.inl k) ↔ i ≠ k ∧ (k - i ∈ R ∨ i - k ∈ R) := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨fun h' => hne (by rw [h']), ?_⟩
    rcases h with (⟨i', j, hj, he⟩ | ⟨i', j, hj, he⟩) | ⟨i', j, hj, he⟩
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [Sum.inl.inj h1, Sum.inl.inj h2]
        simpa using hj
      · right
        rw [Sum.inl.inj h1, Sum.inl.inj h2]
        simpa using hj
    · simp at he
    · simp at he
  · rintro ⟨hne, h | h⟩
    · exact ⟨Or.inl (Or.inl ⟨i, k - i, h, by simp⟩), by simpa using hne⟩
    · exact ⟨Or.inl (Or.inl ⟨k, i - k, h, by rw [Sym2.eq_swap]; simp⟩), by simpa using hne⟩

theorem adj_inr_inr_iff {i k : ZMod m} :
    (B m R S T).Adj (Sum.inr i) (Sum.inr k) ↔ i ≠ k ∧ (k - i ∈ T ∨ i - k ∈ T) := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨fun h' => hne (by rw [h']), ?_⟩
    rcases h with (⟨i', j, hj, he⟩ | ⟨i', j, hj, he⟩) | ⟨i', j, hj, he⟩
    · simp at he
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [Sum.inr.inj h1, Sum.inr.inj h2]
        simpa using hj
      · right
        rw [Sum.inr.inj h1, Sum.inr.inj h2]
        simpa using hj
    · simp at he
  · rintro ⟨hne, h | h⟩
    · exact ⟨Or.inl (Or.inr ⟨i, k - i, h, by simp⟩), by simpa using hne⟩
    · exact ⟨Or.inl (Or.inr ⟨k, i - k, h, by rw [Sym2.eq_swap]; simp⟩), by simpa using hne⟩

theorem adj_inl_inr_iff {i k : ZMod m} :
    (B m R S T).Adj (Sum.inl i) (Sum.inr k) ↔ k - i ∈ S := by
  constructor
  · rintro ⟨h, -⟩
    rcases h with (⟨i', j, hj, he⟩ | ⟨i', j, hj, he⟩) | ⟨i', j, hj, he⟩
    · simp at he
    · simp at he
    · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Sum.inl.inj h1, Sum.inr.inj h2]
        simpa using hj
      · exact absurd h1 Sum.inl_ne_inr
  · intro h
    exact ⟨Or.inr ⟨i, k - i, h, by simp⟩, Sum.inl_ne_inr⟩

/-! ## From a cyclic enumeration to `IsHamiltonian` -/

section Enumeration

variable {V : Type*} {G : SimpleGraph V}

/-- The walk `f 0, f 1, …, f n` along a sequence of consecutively adjacent vertices. -/
def walkTo (f : ℕ → V) (hadj : ∀ n, G.Adj (f n) (f (n + 1))) : (n : ℕ) → G.Walk (f 0) (f n)
  | 0 => Walk.nil
  | n + 1 => (walkTo f hadj n).concat (hadj n)

theorem support_walkTo (f : ℕ → V) (hadj : ∀ n, G.Adj (f n) (f (n + 1))) (n : ℕ) :
    (walkTo f hadj n).support = (List.range (n + 1)).map f := by
  induction n with
  | zero => simp [walkTo]
  | succ n ih => rw [walkTo, Walk.support_concat, ih, List.range_succ (n := n + 1), List.map_append]; rfl

theorem length_walkTo (f : ℕ → V) (hadj : ∀ n, G.Adj (f n) (f (n + 1))) (n : ℕ) :
    (walkTo f hadj n).length = n := by
  induction n with
  | zero => simp [walkTo]
  | succ n ih => rw [walkTo, Walk.length_concat, ih]

/-- If `f 0, f 1, …, f (N-1)` are pairwise distinct, consecutive terms are adjacent,
`f N = f 0`, and `N = |V| ≥ 3`, then `G` is Hamiltonian
(in the sense of Mathlib's `SimpleGraph.IsHamiltonian`). -/
theorem isHamiltonian_of_cyclic_enumeration [Fintype V] [DecidableEq V]
    (f : ℕ → V) (N : ℕ) (hN : 3 ≤ N) (hcard : Fintype.card V = N)
    (hadj : ∀ n, G.Adj (f n) (f (n + 1)))
    (hclose : f N = f 0)
    (hinj : ∀ i < N, ∀ j < N, f i = f j → i = j) :
    G.IsHamiltonian := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hpath : (walkTo f hadj M).IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_length_eq]
    refine ⟨?_, by rw [length_walkTo, hcard]; rfl⟩
    rw [Walk.isPath_def, support_walkTo]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy hxy
    exact hinj x (List.mem_range.1 hx) y (List.mem_range.1 hy) hxy
  have hback : G.Adj (f 0) (f M) := by
    have := hadj M
    rw [hclose] at this
    exact this.symm
  exact hpath.isHamiltonian_of_adj hback (by rw [length_walkTo]; omega)

end Enumeration

/-! ## Lifting a periodic pattern -/

/-- The vertex in layer `l` (`false` = outer `u`, `true` = inner `v`) with index `x`. -/
def vtx (l : Bool) (x : ZMod m) : Vertex m :=
  match l with
  | false => Sum.inl x
  | true => Sum.inr x

theorem vtx_injective {l l' : Bool} {x x' : ZMod m} (h : (vtx l x : Vertex m) = vtx l' x') :
    l = l' ∧ x = x' := by
  cases l <;> cases l' <;> simp_all [vtx]

/-- `Step R S T l l' δ` says that moving from layer `l`, index `x`, to layer `l'`,
index `x + δ`, is along an edge of `B(m; R, S, T)`:
an outer edge of type `δ ∈ R`, an inner edge of type `δ ∈ T`,
a spoke of type `δ ∈ S` traversed from `u` to `v`,
or a spoke of type `-δ ∈ S` traversed from `v` to `u`. -/
def Step (R S T : Set (ZMod m)) : Bool → Bool → ZMod m → Prop
  | false, false, δ => δ ∈ R ∧ δ ≠ 0
  | true, true, δ => δ ∈ T ∧ δ ≠ 0
  | false, true, δ => δ ∈ S
  | true, false, δ => -δ ∈ S

instance Step.decidable (R S T : Set (ZMod m)) [DecidablePred (· ∈ R)] [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ T)] (l l' : Bool) (δ : ZMod m) : Decidable (Step R S T l l' δ) := by
  cases l <;> cases l' <;> unfold Step <;> infer_instance

theorem adj_of_step {l l' : Bool} {δ : ZMod m} (h : Step R S T l l' δ) (x : ZMod m) :
    (B m R S T).Adj (vtx l x) (vtx l' (x + δ)) := by
  cases l <;> cases l'
  · exact adj_outer x h.1 h.2
  · exact adj_spoke x h
  · have := (adj_spoke (R := R) (S := S) (T := T) (x + δ) h).symm
    simpa [vtx] using this
  · exact adj_inner x h.1 h.2

/-- Positions along the periodic walk: `pos k step n` is the sum of the first `n` steps,
the steps being repeated with period `k`. -/
def pos (k : ℕ) (step : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => pos k step n + step (n % k)

theorem pos_add_period (k : ℕ) (step : ℕ → ℤ) (n : ℕ) :
    pos k step (n + k) = pos k step n + pos k step k := by
  induction n with
  | zero => simp [pos]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega, pos, ih, pos, Nat.add_mod_right]
    ring

theorem pos_add_mul_period (k : ℕ) (step : ℕ → ℤ) (r q : ℕ) :
    pos k step (r + q * k) = pos k step r + q * pos k step k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + (q + 1) * k = (r + q * k) + k by ring, pos_add_period, ih]
    push_cast
    ring

theorem pos_eq (k : ℕ) (step : ℕ → ℤ) (n : ℕ) :
    pos k step n = pos k step (n % k) + (n / k : ℕ) * pos k step k := by
  conv_lhs => rw [← Nat.mod_add_div' n k]
  exact pos_add_mul_period k step (n % k) (n / k)

/-- The periodic sequence of vertices obtained from a pattern of `k` layers and steps. -/
def seq (m k : ℕ) (lay : ℕ → Bool) (step : ℕ → ℤ) (n : ℕ) : Vertex m :=
  vtx (lay (n % k)) ((pos k step n : ℤ) : ZMod m)

/-- **Lifting criterion.**  Let `g ∣ m` and suppose we are given a closed pattern of `k`
steps in `B(m; R, S, T)` (layers `lay i`, integer steps `step i`, `i < k`) such that

* each step is along an edge, including the step from the last vertex of the pattern to
  the first vertex of the next translated copy (`hstep`);
* the `k` vertices of the pattern are pairwise distinct modulo `g` (`hdist`);
* the total displacement `D = pos k step k` satisfies `gcd(m, D) = g` (`hgcd`);
* `k * (m / g) = 2 * m`, i.e. the `m / g` translates of the pattern have the right
  total size (`hsize`).

Then `B(m; R, S, T)` is Hamiltonian. -/
theorem isHamiltonian_of_pattern [NeZero m] (R S T : Set (ZMod m))
    (k g : ℕ) (lay : ℕ → Bool) (step : ℕ → ℤ)
    (hm : 2 ≤ m) (hk : 0 < k)
    (hgcd : Int.gcd (m : ℤ) (pos k step k) = g)
    (hsize : k * (m / g) = 2 * m)
    (hstep : ∀ i < k, Step R S T (lay i) (lay ((i + 1) % k)) ((step i : ℤ) : ZMod m))
    (hdist : ∀ i < k, ∀ j < k, lay i = lay j →
      pos k step i ≡ pos k step j [ZMOD (g : ℤ)] → i = j) :
    (B m R S T).IsHamiltonian := by
  have hmpos : 0 < m := by omega
  have hgm : (g : ℤ) ∣ (m : ℤ) := hgcd ▸ Int.gcd_dvd_left _ _
  have hgD : (g : ℤ) ∣ pos k step k := hgcd ▸ Int.gcd_dvd_right _ _
  have hgm' : g ∣ m := Int.natCast_dvd_natCast.1 hgm
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm' hmpos
  refine isHamiltonian_of_cyclic_enumeration (seq m k lay step) (k * (m / g))
    (by omega) (by rw [hsize, Fintype.card_sum, ZMod.card]; omega) ?_ ?_ ?_
  · -- consecutive vertices are adjacent
    intro n
    have h := adj_of_step (hstep (n % k) (Nat.mod_lt _ hk)) ((pos k step n : ℤ) : ZMod m)
    rw [Nat.mod_add_mod] at h
    simpa [seq, pos] using h
  · -- the sequence closes up after `k * (m / g)` steps
    have h1 : pos k step (k * (m / g)) = ((m / g : ℕ) : ℤ) * pos k step k := by
      have := pos_add_mul_period k step 0 (m / g)
      simpa [pos, mul_comm] using this
    have h2 : ((pos k step (k * (m / g)) : ℤ) : ZMod m) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h1]
      obtain ⟨d, hd⟩ := hgD
      have hmg : ((m / g : ℕ) : ℤ) * (g : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel hgm'
      exact ⟨d, by rw [hd]; linear_combination d * hmg⟩
    simp [seq, h2, pos]
  · -- injectivity on one period
    intro n hn n' hn' h
    obtain ⟨hl, hx⟩ := vtx_injective h
    rw [ZMod.intCast_eq_intCast_iff] at hx
    have hmod : n % k = n' % k := by
      refine hdist _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk) hl ?_
      have hx' : pos k step n ≡ pos k step n' [ZMOD (g : ℤ)] := hx.of_dvd hgm
      rw [pos_eq k step n, pos_eq k step n'] at hx'
      have hz : ∀ q : ℕ, pos k step (q % k) + (q / k : ℕ) * pos k step k
          ≡ pos k step (q % k) [ZMOD (g : ℤ)] := by
        intro q
        have : ((q / k : ℕ) : ℤ) * pos k step k ≡ 0 [ZMOD (g : ℤ)] :=
          Int.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_left hgD _)
        simpa using (Int.ModEq.refl (pos k step (q % k))).add this
      exact ((hz n).symm.trans hx').trans (hz n')
    have hdiv : n / k = n' / k := by
      rw [pos_eq k step n, pos_eq k step n', hmod] at hx
      have hx' : ((n / k : ℕ) : ℤ) * pos k step k ≡ ((n' / k : ℕ) : ℤ) * pos k step k
          [ZMOD (m : ℤ)] := Int.ModEq.add_left_cancel' _ hx
      have hc := Int.ModEq.cancel_right_div_gcd (by exact_mod_cast hmpos) hx'
      rw [hgcd, ← Int.natCast_div, Int.natCast_modEq_iff] at hc
      refine hc.eq_of_lt_of_lt ?_ ?_
      · exact Nat.div_lt_of_lt_mul hn
      · exact Nat.div_lt_of_lt_mul hn'
    rw [← Nat.mod_add_div n k, ← Nat.mod_add_div n' k, hmod, hdiv]

end Bicirculant
