module

public import QuantumLatin.Core
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The usual Hilbert space formulation

The coordinate conditions imply genuine orthonormal bases in the complex
Euclidean space on an alphabet and in its tensor square.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
open scoped TensorProduct

variable {R A : Type} [Fintype A]

abbrev Space (A : Type) := EuclideanSpace ℂ A

def IsBasis {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : I → V) : Prop := ∃ B : OrthonormalBasis I ℂ V, ⇑B = v

/-- The basis and ray conditions, with tensor products in the Hilbert space. -/
def IsFamily (v : R → A × A → Space A) : Prop :=
  (∀ i r, IsBasis (fun c => v i (r,c))) ∧
  (∀ i c, IsBasis (fun r => v i (r,c))) ∧
  (∀ i j, i ≠ j → IsBasis (fun x => v i x ⊗ₜ[ℂ] v j x)) ∧
  (∀ i x y (z : ℂ), v i x = z • v i y → x = y)

private theorem basis_of_full_size {I V : Type} [Fintype I] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {v : I → V}
    (size : Fintype.card I = Module.finrank ℂ V)
    (diag : ∀ i, inner ℂ (v i) (v i) = 1)
    (off : ∀ i j, inner ℂ (v i) (v j) ≠ 0 → i = j) : IsBasis v := by
  classical
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    split
    · subst j
      exact diag i
    · exact not_ne_iff.mp (mt (off i j) (by assumption))
  have top := hon.linearIndependent.span_eq_top_of_card_eq_finrank' size
  exact ⟨OrthonormalBasis.mk hon top.ge, OrthonormalBasis.coe_mk hon top.ge⟩

namespace Maximal

variable (Q : Maximal R A)

def state (i : R) (x : A × A) : Space A := WithLp.toLp 2 (Q.vec i x)

theorem inner_state (i : R) (x y : A × A) :
    inner ℂ (Q.state i x) (Q.state i y) = bracket (Q.vec i x) (Q.vec i y) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [RCLike.inner_apply, mul_comm]
  rfl

theorem as_family : IsFamily Q.state := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i r
    apply basis_of_full_size (by simp [Space])
    · intro c
      rw [inner_state, unit]
    · intro c d h
      rw [inner_state] at h
      exact congrArg Prod.snd (Q.row i (r,c) (r,d) rfl h)
  · intro i c
    apply basis_of_full_size (by simp [Space])
    · intro r
      rw [inner_state, unit]
    · intro r s h
      rw [inner_state] at h
      exact congrArg Prod.fst (Q.col i (r,c) (s,c) rfl h)
  · intro i j hij
    apply basis_of_full_size (by rw [Module.finrank_tensorProduct]; simp [Space])
    · intro x
      rw [TensorProduct.inner_tmul, inner_state, inner_state, unit, unit, one_mul]
    · intro x y h
      rw [TensorProduct.inner_tmul, inner_state, inner_state, mul_ne_zero_iff] at h
      exact Q.pair i j x y hij h.1 h.2
  · intro i x y z h
    exact Q.ray i x y z (fun a => congrArg (fun v : Space A => v a) h)

end Maximal
end QuantumLatin
