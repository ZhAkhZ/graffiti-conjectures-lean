/-
A Hamilton cycle in `B(15015; 2310, {0, 455, 3575, 1001}, 1155)`.

The graph is the example named in Section 5 of
S. Bonvicini, T. Pisanski, A. Žitnik, "Hamilton cycles in bicirculants with
non-coprime connection sets", arXiv:2611.05531v1, where
`B(m; a, S, b)` abbreviates `B(m; {a, -a}, S, {b, -b})`.

The 26-step pattern below is the witness produced by an earlier AI session
(file `bicirculant_15015_certificate.py`); here it is only data.  The proof that it
yields a Hamilton cycle is `Bicirculant.isHamiltonian_of_pattern`.
-/
import Bicirculant.Basic
import Mathlib.Tactic.NormNum

namespace Bicirculant

/-- `B(15015; 2310, {0, 455, 3575, 1001}, 1155)`: outer rim `R = {±2310}`,
spokes `S = {0, 455, 3575, 1001}`, inner rim `T = {±1155}`. -/
def B15015 : SimpleGraph (Vertex 15015) :=
  B 15015 {2310, -2310} {0, 455, 3575, 1001} {1155, -1155}

/-- The standing assumptions of the paper on the connection sets hold:
`R = -R`, `T = -T`, `0 ∉ R ∪ T` and `0 ∈ S`. -/
theorem B15015_connection_sets :
    (∀ x ∈ ({2310, -2310} : Set (ZMod 15015)), -x ∈ ({2310, -2310} : Set (ZMod 15015))) ∧
    (∀ x ∈ ({1155, -1155} : Set (ZMod 15015)), -x ∈ ({1155, -1155} : Set (ZMod 15015))) ∧
    (0 : ZMod 15015) ∉ ({2310, -2310} : Set (ZMod 15015)) ∧
    (0 : ZMod 15015) ∉ ({1155, -1155} : Set (ZMod 15015)) ∧
    (0 : ZMod 15015) ∈ ({0, 455, 3575, 1001} : Set (ZMod 15015)) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · rintro x (rfl | rfl) <;> simp
  · rintro x (rfl | rfl) <;> simp

/-- Layer of the `i`-th vertex of the pattern (`false` = outer `u`, `true` = inner `v`). -/
def layers : List Bool :=
  [false, false, true, true, false, false, false, true, true, true, false, false, false,
   true, true, false, false, true, true, true, false, false, false, true, true, true]

/-- Index increment of the edge leaving the `i`-th vertex of the pattern. -/
def steps : List ℤ :=
  [-2310, 455, 1155, -3575, 2310, 2310, 3575, 1155, 1155, 0, 2310, 2310, 455,
   1155, 0, -2310, 3575, -1155, -1155, -1001, -2310, -2310, 3575, -1155, -1155, -455]

def lay (i : ℕ) : Bool := layers.getD i false

def step (i : ℕ) : ℤ := steps.getD i 0

/-- The total index displacement of the 26-step pattern. -/
theorem total_displacement : pos 26 step 26 = 6604 := by decide

/-- Each of the 26 steps of the pattern is along an edge type of the graph. -/
theorem pattern_steps : ∀ i < 26,
    Step ({2310, -2310} : Set (ZMod 15015)) {0, 455, 3575, 1001} {1155, -1155}
      (lay i) (lay ((i + 1) % 26)) ((step i : ℤ) : ZMod 15015) := by
  decide

/-- The 26 vertices of the pattern are pairwise distinct modulo 13. -/
theorem pattern_distinct : ∀ i < 26, ∀ j < 26, lay i = lay j →
    pos 26 step i ≡ pos 26 step j [ZMOD ((13 : ℕ) : ℤ)] → i = j := by
  decide

/-- **Main theorem.** The bicirculant `B(15015; 2310, {0, 455, 3575, 1001}, 1155)`
is Hamiltonian, in the sense of Mathlib's `SimpleGraph.IsHamiltonian`. -/
theorem B15015_isHamiltonian : B15015.IsHamiltonian := by
  refine isHamiltonian_of_pattern _ _ _ 26 13 lay step (by norm_num) (by norm_num) ?_ ?_
    pattern_steps pattern_distinct
  · rw [total_displacement]; decide
  · norm_num

/-- In particular the graph is connected. -/
theorem B15015_connected : B15015.Connected := B15015_isHamiltonian.connected

/-- The graph has `30030` vertices. -/
theorem B15015_card : Fintype.card (Vertex 15015) = 30030 := by
  rw [Fintype.card_sum, ZMod.card]

end Bicirculant

#print axioms Bicirculant.B15015_isHamiltonian
#print axioms Bicirculant.isHamiltonian_of_pattern
