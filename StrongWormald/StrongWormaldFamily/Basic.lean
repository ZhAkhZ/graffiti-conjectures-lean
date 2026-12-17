import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Component sizes and weights

`mono G c` keeps the edges of `G` whose ends have the same colour.  `sz K v` is the size of the component of `v`.
Giving a vertex the weight `wt (sz K v)` makes every component with an odd number of vertices count `3465` in total
and every other one `0`, as long as the size divides `3465` (true for 1, 3, 5, 7, 9, 11).
-/

open SimpleGraph

namespace StrongWormald.Family

variable {V V' : Type*}

/-- the graph formed by the edges joining two vertices of the same colour -/
def mono (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- number of vertices in the component of `v` -/
noncomputable def sz (K : SimpleGraph V) (v : V) : ℕ := {u | K.Reachable v u}.ncard

def wt (s : ℕ) : ℤ := if s % 2 = 1 then (3465 / s : ℕ) else 0

def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- component sizes do not change under an embedding whose image is closed under adjacency -/
theorem sz_map {K : SimpleGraph V} {K' : SimpleGraph V'} (f : V' → V) (hf : Function.Injective f)
    (hadj : ∀ a b, K'.Adj a b ↔ K.Adj (f a) (f b))
    (hcl : ∀ a v, K.Adj (f a) v → ∃ b, f b = v) (a : V') : sz K (f a) = sz K' a := by
  have key : ∀ {s u : V} (_ : K.Walk s u) (a : V'), f a = s → ∃ b, f b = u ∧ K'.Reachable a b := by
    intro s u p
    induction p with
    | nil => intro a ha; exact ⟨a, ha, Reachable.refl _⟩
    | @cons s t u h p ih =>
      intro a ha
      subst ha
      obtain ⟨b, rfl⟩ := hcl a t h
      obtain ⟨d, hd, hr⟩ := ih b rfl
      exact ⟨d, hd, ((hadj a b).mpr h).reachable.trans hr⟩
  have hset : {u | K.Reachable (f a) u} = f '' {b | K'.Reachable a b} := by
    ext u
    constructor
    · rintro ⟨p⟩
      obtain ⟨b, hb, hr⟩ := key p a rfl
      exact ⟨b, hr, hb⟩
    · rintro ⟨b, hb, rfl⟩
      let φ : K' →g K := ⟨f, fun {a b} h => (hadj a b).mp h⟩
      exact Reachable.map φ hb
  unfold sz
  rw [hset, Set.ncard_image_of_injective _ hf]

theorem reachable_colour {G : SimpleGraph V} {c : V → Bool} {u v : V}
    (h : (mono G c).Reachable u v) : c u = c v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.2.trans ih

end StrongWormald.Family
