module

public import QuantumLatin.SwitchCompanion
public import QuantumLatin.LayerFourier

/-!
# The exceptional order eight

Bits are least significant first. We combine the signs and cube roots
into powers of the standard sixth root. To check orthogonality we pair
terms of the *row* inner product directly. A binary translation of the
coordinate increases the relative exponent by three.
-/

@[expose] public section

namespace QuantumLatin.Switch.Eight

abbrev Bit := ZMod 2
abbrev Word := Bit × Bit × Bit
abbrev Site := Word × Word

def dot (x y : Word) : Bit := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

/-- Multiplication by z modulo z^3 + z + 1. -/
def shift (t : Word) : Word := (t.2.2,t.1+t.2.2,t.2.1)

def mate (x : Site) := x.1 + x.2

def power (x : Site) (t : Word) : ZMod 6 :=
  3 * ((dot x.1 t + dot x.2 (shift t)).val : ZMod 6) +
  2 * ((x.2.1.val : ZMod 6) * ((t.1 + t.2.1 + t.2.2).val : ZMod 6) +
        (x.2.2.2.val : ZMod 6) * ((t.1 + t.2.2).val : ZMod 6) +
        (x.1.2.2.val : ZMod 6) * (t.2.1.val : ZMod 6))

lemma origin : ∀ x, power x 0 = 0 := by decide +kernel

lemma separates : ∀ x y, (∀ t, power x t = power y t) → x = y := by decide +kernel

set_option synthInstance.maxSize 512 in
lemma pair_terms : ∀ x y, x ≠ y → x.1 = y.1 ∨ x.2 = y.2 ∨ mate x = mate y →
    ∃ m : Word, ∀ t, power y (t + m) - power x (t + m) = power y t - power x t + 3 := by
  decide +kernel

noncomputable section
open ThreeFactors Layers

lemma antipode : ZMod.stdAddChar (3 : ZMod 6) = -1 := by
  have sq : ZMod.stdAddChar (3 : ZMod 6) ^ 2 = 1 := by
    rw [sq, ← AddChar.map_add_eq_mul, show (3 : ZMod 6) + 3 = 0 by decide,
      AddChar.map_zero_eq_one]
  refine (sq_eq_one_iff.mp sq).resolve_left fun h => ?_
  exact (by decide : (3 : ZMod 6) ≠ 0)
    (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))

lemma cancel (x y : Site) (h : x ≠ y) (e : x.1 = y.1 ∨ x.2 = y.2 ∨ mate x = mate y) :
    ∑ t, ZMod.stdAddChar (power y t - power x t) = 0 := by
  obtain ⟨m,hm⟩ := pair_terms x y h e
  let f (t : Word) := ZMod.stdAddChar (power y t - power x t)
  have he (t : Word) : f (Equiv.addRight m t) = -f t := by
    change ZMod.stdAddChar (power y (t+m) - power x (t+m)) = -f t
    rw [hm, AddChar.map_add_eq_mul, antipode, mul_neg_one]
  have hs := Equiv.sum_comp (Equiv.addRight m) f
  simp_rw [he, Finset.sum_neg_distrib] at hs
  change ∑ t, f t = 0
  linear_combination -hs / 2

def entry (x : Site) : Word → ℂ :=
  scale 8 • fun t => ZMod.stdAddChar (power x t)

lemma card : Fintype.card Word = 8 := by
  simp [Word, Bit, Fintype.card_prod, ZMod.card]

lemma unit (x : Site) : bracket (entry x) (entry x) = 1 := by
  rw [entry, bracket_smul_left, bracket_smul_right]
  simp only [bracket, char_unit, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, mul_one]
  exact scale_unit 8

lemma ray (x y : Site) (c : ℂ) (h : ∀ t, entry x t = c * entry y t) : x = y := by
  have H (t : Word) : ZMod.stdAddChar (power x t) = c * ZMod.stdAddChar (power y t) := by
    apply mul_left_cancel₀ (scale_ne 8)
    rw [mul_left_comm _ c]
    exact h t
  have hc : c = 1 := by simpa [origin] using (H 0).symm
  subst c
  exact separates x y fun t => ZMod.injective_stdAddChar (by simpa using H t)

lemma detect (x y : Site) (e : x.1 = y.1 ∨ x.2 = y.2 ∨ mate x = mate y)
    (h : bracket (entry x) (entry y) ≠ 0) : x = y := by
  by_contra hn
  apply h
  rw [entry, entry, bracket_smul_left, bracket_smul_right, bracket]
  simp_rw [star_char, ← AddChar.map_add_eq_mul, ← sub_eq_neg_add]
  rw [cancel x y hn e, mul_zero, mul_zero]

def construct : CompanionSquare (Fin 1) Word where
  quantum := {
    vec := fun _ => entry
    unit := fun _ => unit
    ray := fun _ => ray
    row := fun _ x y e => detect x y (Or.inl e)
    col := fun _ x y e => detect x y (Or.inr (Or.inl e))
    pair := fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim }
  mates := {
    sym := fun _ => mate
    row := fun _ x y e h => by
      unfold mate at h
      rw [e] at h
      exact Prod.ext e (add_left_cancel h)
    col := fun _ x y e h => by
      unfold mate at h
      rw [e] at h
      exact Prod.ext (add_right_cancel h) e
    pair := fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim }
  orth _ x y e := detect x y (Or.inr (Or.inr e))

theorem eight : HasCompanions 1 8 := construct.certify card

end
end QuantumLatin.Switch.Eight
