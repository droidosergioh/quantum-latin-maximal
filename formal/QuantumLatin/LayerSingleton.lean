module

public import QuantumLatin.LayerDirections

/-!
# The modified packet for a singleton middle block

Only coordinate zero encodes the opposite first symbol. When this
symbol is fixed, the character sum over the last factor applies without
a correction, including on the opposite output's two symbol classes.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers.Directions
open ThreeFactors

variable {u k : ℕ} [NeZero u] [NeZero k] (D : Directions k)

def singleton (i : Fin 2) (Y : ZMod u) (x : Point k) : ZMod 1 × ZMod k → ℂ :=
  scale k • fun a => pulse Y (D.exponent i x) a.2

lemma singleton_dot (i : Fin 2) (Y : ZMod u) (x y : Point k) :
    bracket (D.singleton i Y x) (D.singleton i Y y) =
      star (scale k) * (scale k * ∑ t, ZMod.stdAddChar (D.exponent i (y - x) t)) := by
  rw [singleton, singleton, bracket_smul_left, bracket_smul_right]
  congr 2
  have H := pulse_dot Y Y (D.exponent_origin i x) (D.exponent_origin i y)
  rw [char_unit, sub_self, zero_add] at H
  refine Eq.trans (b := bracket (pulse Y (D.exponent i x)) (pulse Y (D.exponent i y))) ?_ ?_
  · simp [bracket, Fintype.sum_prod_type]
  rw [H]
  apply Finset.sum_congr rfl
  intro t _
  rw [star_char, ← AddChar.map_add_eq_mul, exponent_sub, sub_eq_neg_add]

lemma singleton_unit (i : Fin 2) (Y : ZMod u) (x : Point k) :
    bracket (D.singleton i Y x) (D.singleton i Y x) = 1 := by
  rw [singleton_dot, sub_self]
  simpa [exponent, ZMod.card] using scale_unit k

lemma singleton_ray (hk : 4 ≤ k) (i : Fin 2) {Y Y' : ZMod u} {x y : Point k} (c : ℂ)
    (h : ∀ t, D.singleton i Y x t = c * D.singleton i Y' y t) :
    Y = Y' ∧ x = y := by
  let : Fact (1 < k) := ⟨by omega⟩
  have H (t : ZMod k) : pulse Y (D.exponent i x) t = c * pulse Y' (D.exponent i y) t := by
    apply mul_left_cancel₀ (scale_ne k)
    rw [mul_left_comm _ c]
    exact h (0,t)
  have he := D.read_cell hk i x y c (fun t ht => by simpa [pulse, ht] using H t)
  subst y
  have hc : c = 1 := mul_right_cancel₀ (pulse_ne Y' (D.exponent i x) 1)
    ((H 1).symm.trans (by simp [pulse]))
  subst c
  exact ⟨ZMod.injective_stdAddChar (by simpa [pulse] using H 0),rfl⟩

/-- A change of both last symbols with fixed opposite first symbol
forces a change of both *other* last symbols and both line labels. -/
lemma singleton_switch (i : Fin 2) {Y : ZMod u} {x y : Point k}
    (h : bracket (D.singleton i Y x) (D.singleton i Y y) ≠ 0)
    (hm : Miss D.squares i x y) :
    Miss D.squares i.rev x y ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  rw [singleton_dot] at h
  exact D.opposite i x y (fun e => hm false (congrArg (D.squares.sym (i,false)) e))
    (right_ne_zero_of_mul (right_ne_zero_of_mul h))

/-- The extra symbol is unique. The recovered last cell replaces the
second last-factor symbol that a regular packet would read at b = 1. -/
def packet (u : ℕ) [NeZero u] (hk : 4 ≤ k) :
    Packet u (ZMod 1) D.squares (fun _ => True) where
  vec i _ := D.singleton i
  unit i _ := D.singleton_unit i
  ray i _ _ _ _ _ _ c h := ⟨Subsingleton.elim _ _,D.singleton_ray hk i c h⟩
  middle _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  switch i _ _ _ _ _ _ h hm he := by
    subst_vars
    exact ⟨trivial,D.singleton_switch i h hm⟩

end QuantumLatin.Layers.Directions
