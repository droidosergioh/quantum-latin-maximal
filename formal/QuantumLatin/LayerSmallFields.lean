module

public import QuantumLatin.LayerDirections

/-!
# The exceptional directions at orders 11 and 13

All tests below are finite tests in the kernel. They concern only
one field at a time, independently of the orders of the first and
middle squares.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers

namespace SmallFields

def slope (k : ℕ) (j : Fin 2 × Bool) : ZMod k :=
  if j.1 = 0 then (if j.2 then 18 else 8) else (if j.2 then 9 else 4)

/-- The square test includes zero, where either choice has value zero. -/
def f (k : ℕ) [NeZero k] (t : ZMod k) : ZMod k :=
  if ∃ x : ZMod k, x * x = t then t else 3 * t

def bend (k : ℕ) [NeZero k] (i : Fin 2) (t : ZMod k) : ZMod k :=
  if i = 0 then f k t else 2 * f k t

def eleven : Directions 11 where
  slope := slope 11
  bend := bend 11
  regular := by decide +kernel
  distinct := by decide +kernel
  origin := by decide +kernel
  perm := by decide +kernel
  shifted := by decide +kernel
  triangle := by decide +kernel

def thirteen : Directions 13 where
  slope := slope 13
  bend := bend 13
  regular := by decide +kernel
  distinct := by decide +kernel
  origin := by decide +kernel
  perm := by decide +kernel
  shifted := by decide +kernel
  triangle := by decide +kernel

theorem available {k : ℕ} (hk : k = 11 ∨ k = 13) : Nonempty (Directions k) := by
  rcases hk with rfl | rfl
  · exact ⟨eleven⟩
  · exact ⟨thirteen⟩

end SmallFields
end QuantumLatin.Layers
