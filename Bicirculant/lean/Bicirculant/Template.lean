/-
Template: how to certify another graph with `isHamiltonian_of_pattern`.

The example is deliberately tiny: the cyclic Haar graph `H(3; {0, 1})`, which is a 6-cycle
`u_0 v_1 u_1 v_2 u_2 v_0`.  A cyclic Haar graph is a bicirculant with `R = T = ∅`.

To certify a different graph, change the graph, the two lists, and the three numbers
`k` (pattern length), `g` (the modulus, `g = gcd(m, D)`) and `D` (total displacement).
-/
import Bicirculant.Basic
import Mathlib.Tactic.NormNum

namespace Bicirculant.Template

/-- `H(3; {0, 1})`. -/
def H3 : SimpleGraph (Vertex 3) := B 3 ∅ {0, 1} ∅

def layers : List Bool := [false, true]

def steps : List ℤ := [1, 0]

def lay (i : ℕ) : Bool := layers.getD i false

def step (i : ℕ) : ℤ := steps.getD i 0

theorem total_displacement : pos 2 step 2 = 1 := by decide

theorem H3_isHamiltonian : H3.IsHamiltonian := by
  refine isHamiltonian_of_pattern _ _ _ 2 1 lay step (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
  · rw [total_displacement]; decide          -- gcd(m, D) = g
  · norm_num                                 -- k * (m / g) = 2 * m
  · decide                                   -- every step is an edge
  · decide                                   -- pattern vertices distinct mod g

end Bicirculant.Template

#print axioms Bicirculant.Template.H3_isHamiltonian
