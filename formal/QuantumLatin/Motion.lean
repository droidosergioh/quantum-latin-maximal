module

public import QuantumLatin.Core
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Order

/-!
# Unitary maps in coordinates

Only rank-one perturbations of the identity are needed. These maps both
align the deleted corner and provide a one-parameter family of rotations.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
open scoped ComplexOrder
variable {A : Type} [Fintype A]

theorem bracket_self {v : A → ℂ} : bracket v v = 0 ↔ v = 0 :=
  dotProduct_star_self_eq_zero

theorem bracket_star (v w : A → ℂ) : star (bracket v w) = bracket w v := by
  simp [bracket, star_sum, mul_comm]

theorem bracket_add_right (x y z : A → ℂ) :
    bracket x (y + z) = bracket x y + bracket x z := by
  simp [bracket, mul_add, Finset.sum_add_distrib]

theorem bracket_sub_right (x y z : A → ℂ) :
    bracket x (y - z) = bracket x y - bracket x z := by
  simp [bracket, mul_sub, Finset.sum_sub_distrib]

theorem bracket_sub_left (x y z : A → ℂ) :
    bracket (x - y) z = bracket x z - bracket y z := by
  simp [bracket, sub_mul, Finset.sum_sub_distrib]

theorem bracket_add_left (x y z : A → ℂ) :
    bracket (x + y) z = bracket x z + bracket y z := by
  simp [bracket, add_mul, Finset.sum_add_distrib]

theorem bracket_smul_right (x y : A → ℂ) (z : ℂ) :
    bracket x (z • y) = z * bracket x y := by
  simp only [bracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem bracket_smul_left (x y : A → ℂ) (z : ℂ) :
    bracket (z • x) y = star z * bracket x y := by
  rw [← bracket_star, bracket_smul_right, star_mul, bracket_star, mul_comm]

@[simp] theorem bracket_zero (y : A → ℂ) : bracket 0 y = 0 := by simp [bracket]
@[simp] theorem bracket_zero_right (y : A → ℂ) : bracket y 0 = 0 := by simp [bracket]

structure Motion (A : Type) [Fintype A] where
  act : (A → ℂ) → (A → ℂ)
  isom : ∀ x y, bracket (act x) (act y) = bracket x y
  homogeneous : ∀ (z : ℂ) x, act (z • x) = z • act x

namespace Motion

def identity : Motion A where
  act x := x
  isom _ _ := rfl
  homogeneous _ _ := rfl

theorem injective (U : Motion A) : Function.Injective U.act := by
  intro x y h
  apply sub_eq_zero.mp
  rw [← bracket_self, bracket_sub_left, bracket_sub_right, bracket_sub_right,
      ← U.isom x x, ← U.isom x y, ← U.isom y x, ← U.isom y y, h, sub_self]

@[simp] theorem zero (U : Motion A) : U.act 0 = 0 := by
  simpa using U.homogeneous 0 0

theorem cancel (U : Motion A) (x y : A → ℂ) (z : ℂ)
    (h : ∀ a, U.act x a = z * U.act y a) : ∀ a, x a = z * y a := by
  have H : x = z • y := U.injective ((funext h).trans (U.homogeneous z y).symm)
  exact fun a => congrFun H a

/-- A rank-one perturbation satisfying the unitary equation. -/
def turn (w : A → ℂ) (t : ℂ) (ht : t + star t + star t * t * bracket w w = 0) :
    Motion A where
  act x := x + (t * bracket w x) • w
  isom x y := by
    rw [bracket_add_left, bracket_add_right, bracket_smul_left, bracket_add_right,
        bracket_smul_right, bracket_smul_right, star_mul, bracket_star]
    linear_combination bracket x w * bracket w y * ht
  homogeneous z x := by
    rw [bracket_smul_right]
    ext a : 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring

/-- A unitary carrying one prescribed unit vector to another. -/
theorem align (x y : A → ℂ) (hx : bracket x x = 1) (hy : bracket y y = 1) :
    ∃ U : Motion A, U.act x = y := by
  by_cases h : x = y
  · exact ⟨identity, h⟩
  let w := x - y
  let d := bracket w x
  have H : bracket w w = d + star d := by
    unfold d w
    rw [bracket_star, bracket_sub_right, bracket_sub_left x y y,
        bracket_sub_right x x y, hx, hy]
    ring
  have hd : d ≠ 0 := by
    intro e
    have := bracket_self.mp (show bracket w w = 0 by rw [H, e, star_zero, add_zero])
    exact h (sub_eq_zero.mp this)
  have hc : star d ≠ 0 := star_ne_zero.mpr hd
  have ht : -d⁻¹ + star (-d⁻¹) + star (-d⁻¹) * -d⁻¹ * bracket w w = 0 := by
    rw [H, star_neg, star_inv₀]
    field_simp
    ring
  refine ⟨turn w (-d⁻¹) ht, ?_⟩
  change x + ((-d⁻¹) * d) • (x - y) = y
  rw [neg_mul, inv_mul_cancel₀ hd, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]

/-- Rotate only the complex line spanned by the nonzero vector `w`. -/
def phase (w : A → ℂ) (hw : w ≠ 0) (z : Circle) : Motion A :=
  turn w (((z : ℂ) - 1) / bracket w w) (by
    have hn := mt bracket_self.mp hw
    have hz : star (z : ℂ) * (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
      norm_num
    rw [star_div₀, star_sub, star_one, bracket_star]
    field_simp
    linear_combination hz)

end Motion
end QuantumLatin
