module

public import QuantumLatin.LayerBlock

/-!
# Directions for a singleton middle block

The last factor uses exponents `t * r + f(t) * c`. On a common line,
or when the opposite output has a common classical symbol, the exponent
difference is a permutation of the Fourier coordinate times a constant.
Three nonzero frequencies suffice to recover the last cell from a ray.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers

/-- Finite conditions on the four slopes and the two exponent functions.
The first two conditions give Latin squares, the next three give the
required orthogonalities, and the last condition tests noncollinearity. -/
structure Directions (k : ℕ) where
  slope : Fin 2 × Bool → ZMod k
  bend : Fin 2 → ZMod k → ZMod k
  regular : ∀ j a, slope j * a = 0 → a = 0
  distinct : ∀ j l a, j ≠ l → slope j * a = slope l * a → a = 0
  origin : ∀ i, bend i 0 = 0
  perm : ∀ i a b, bend i a = bend i b → a = b
  shifted : ∀ (i : Fin 2) d a b,
    bend i a - slope (i.rev,d) * a = bend i b - slope (i.rev,d) * b → a = b
  triangle : ∀ i r c,
    1 * r + bend i 1 * c = 2 * r + bend i 2 * c →
    1 * r + bend i 1 * c = 3 * r + bend i 3 * c → r = 0 ∧ c = 0

namespace Directions

variable {k : ℕ} (D : Directions k)

/-- The four classical squares have entry `r + d*c`. -/
def squares : Last k where
  sym j x := x.1 + D.slope j * x.2
  row j x y h e := by
    rw [h] at e
    refine Prod.ext h (sub_eq_zero.mp (D.regular j _ ?_))
    rw [mul_sub, add_left_cancel e, sub_self]
  col j x y h e := by
    rw [h] at e
    exact Prod.ext (add_right_cancel e) h
  pair j l x y h e f := by
    have hc : x.2 = y.2 := by
      apply sub_eq_zero.mp
      apply D.distinct j l _ h
      rw [mul_sub, mul_sub]
      linear_combination e - f
    rw [hc] at e
    exact Prod.ext (add_right_cancel e) hc

def exponent (i : Fin 2) (x : Point k) (t : ZMod k) : ZMod k :=
  t * x.1 + D.bend i t * x.2

lemma exponent_sub (i : Fin 2) (x y : Point k) (t : ZMod k) :
    D.exponent i (x - y) t = D.exponent i x t - D.exponent i y t := by
  simp only [exponent, Prod.fst_sub, Prod.snd_sub, mul_sub]
  ring

lemma exponent_origin (i : Fin 2) (x : Point k) : D.exponent i x 0 = 0 := by
  simp [exponent, D.origin]

variable [NeZero k]

/-- Recover both last cell coordinates when the phase ratio is
constant away from frequency zero. -/
lemma read_cell (hk : 4 ≤ k) (i : Fin 2) (x y : Point k) (c : ℂ)
    (h : ∀ t : ZMod k, t ≠ 0 →
      ZMod.stdAddChar (D.exponent i x t) = c * ZMod.stdAddChar (D.exponent i y t)) : x = y := by
  let : Fact (1 < k) := ⟨by omega⟩
  have hn : (3 : ZMod k) ≠ 0 := by
    have h₃ : (3 : ZMod k).val = 3 := by
      simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (show 3 < k from hk)
    intro e
    rw [e, ZMod.val_zero] at h₃
    contradiction
  have H (t : ZMod k) (ht : t ≠ 0) : ZMod.stdAddChar (D.exponent i (x - y) t) = c := by
    apply mul_right_cancel₀ (ThreeFactors.char_ne_zero (D.exponent i y t))
    rw [← AddChar.map_add_eq_mul, exponent_sub, sub_add_cancel, h t ht]
  have h₁ := H 1 one_ne_zero
  have h₂ := H 2 (two_ne (by omega : 3 ≤ k)).1
  have h₃ := H 3 hn
  obtain ⟨hr,hc⟩ := D.triangle i (x - y).1 (x - y).2
    (ZMod.injective_stdAddChar (h₁.trans h₂.symm)) (ZMod.injective_stdAddChar (h₁.trans h₃.symm))
  exact sub_eq_zero.mp (Prod.ext hr hc)

private lemma fourier_permutation (f : ZMod k → ZMod k) (hf : Function.Injective f)
    (a : ZMod k) (h : ∑ t, ZMod.stdAddChar (f t * a) ≠ 0) : a = 0 := by
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
  by_contra hn
  apply h
  refine (e.sum_comp (fun t => ZMod.stdAddChar (t * a))).trans ?_
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k)]
  simp [hn]

/-- A nonzero unmodified character sum detects equality on the two grid
lines and on the two symbol classes of the opposite output. -/
lemma collapse (i : Fin 2) (p : Point k)
    (h : ∑ t, ZMod.stdAddChar (D.exponent i p t) ≠ 0)
    (e : p.1 = 0 ∨ p.2 = 0 ∨ ∃ d, p.1 + D.slope (i.rev,d) * p.2 = 0) : p = 0 := by
  rcases e with hr|hc|⟨d,hd⟩
  · have hc : p.2 = 0 := fourier_permutation (D.bend i) (fun _ _ => D.perm i _ _) p.2
      (by simpa [exponent, hr] using h)
    exact Prod.ext hr hc
  · have hr : p.1 = 0 := fourier_permutation id Function.injective_id p.1
      (by simpa [exponent, hc] using h)
    exact Prod.ext hr hc
  · have e' (t : ZMod k) :
        D.exponent i p t = (D.bend i t - D.slope (i.rev,d) * t) * p.2 := by
      rw [exponent, eq_neg_of_add_eq_zero_left hd]
      ring
    simp_rw [e'] at h
    have hc := fourier_permutation (fun t => D.bend i t - D.slope (i.rev,d) * t)
      (fun _ _ => D.shifted i d _ _) p.2 h
    exact Prod.ext (by simpa [hc] using hd) hc

lemma opposite (i : Fin 2) (x y : Point k) (hne : x ≠ y)
    (h : ∑ t, ZMod.stdAddChar (D.exponent i (y - x) t) ≠ 0) :
    Miss D.squares i.rev x y ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  have H := mt (D.collapse i (y - x) h) (sub_ne_zero.mpr hne.symm)
  refine ⟨fun d e => H (Or.inr (Or.inr ⟨d,?_⟩)),
    fun hr => H (Or.inl (sub_eq_zero.mpr hr.symm)),
    fun hc => H (Or.inr (Or.inl (sub_eq_zero.mpr hc.symm)))⟩
  change x.1 + D.slope (i.rev,d) * x.2 = y.1 + D.slope (i.rev,d) * y.2 at e
  rw [Prod.fst_sub, Prod.snd_sub, mul_sub]
  linear_combination -e

end Directions
end QuantumLatin.Layers
