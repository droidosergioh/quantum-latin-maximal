module

public import QuantumLatin.Hilbert

/-!
# Energy supplied by the other squares and the two grid lines
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset
open scoped TensorProduct

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

def wt (a x : Space A) : ℝ := ‖inner ℂ a x‖ ^ 2

lemma wt_nonneg (a x : Space A) : 0 ≤ wt a x := sq_nonneg _

lemma wt_comm (a x : Space A) : wt a x = wt x a := by
  unfold wt
  rw [norm_inner_symm]

lemma wt_zero {a x : Space A} (hz : inner ℂ a x = 0) : wt a x = 0 := by
  simp [wt, hz]

lemma wt_le {x : Space A} (hx : ‖x‖ = 1) (a : Space A) : wt a x ≤ ‖a‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [hx, mul_one] using (norm_inner_le_norm (𝕜 := ℂ) a x)

lemma wt_self {a : Space A} (ha : ‖a‖ = 1) : wt a a = 1 := by
  simp [wt, inner_self_eq_norm_sq_to_K, ha]

lemma basis_sum {u : A → Space A} (hu : IsBasis u) (a : Space A) :
    ∑ d, wt a (u d) = ‖a‖ ^ 2 := by
  obtain ⟨B,hB⟩ := hu
  simpa only [hB, wt] using B.sum_sq_norm_inner_left a

lemma norm_entry (h : IsFamily v) (i : R) (s : A × A) : ‖v i s‖ = 1 := by
  obtain ⟨B,hB⟩ := h.1 i s.1
  simpa only [hB] using B.orthonormal.norm_eq_one s.2

lemma entry_ne (h : IsFamily v) (i : R) (s : A × A) : v i s ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_entry h i s).trans_ne one_ne_zero)

lemma row_orth (h : IsFamily v) (i : R) {s t : A × A}
    (hne : s ≠ t) (he : s.1 = t.1) : inner ℂ (v i s) (v i t) = 0 := by
  obtain ⟨B,hB⟩ := h.1 i s.1
  have H := B.orthonormal.inner_eq_zero
    (show s.2 ≠ t.2 from fun e => hne (Prod.ext he e))
  rw [hB] at H
  exact (show (s.1,t.2) = t from Prod.ext he rfl) ▸ H

lemma col_orth (h : IsFamily v) (i : R) {s t : A × A}
    (hne : s ≠ t) (he : s.2 = t.2) : inner ℂ (v i s) (v i t) = 0 := by
  obtain ⟨B,hB⟩ := h.2.1 i s.2
  have H := B.orthonormal.inner_eq_zero
    (show s.1 ≠ t.1 from fun e => hne (Prod.ext e he))
  rw [hB] at H
  exact (show (t.1,s.2) = t from Prod.ext rfl he) ▸ H

lemma pair_orth (h : IsFamily v) {i j : R} (hij : i ≠ j) {s t : A × A}
    (hne : s ≠ t) (hz : inner ℂ (v i s) (v i t) ≠ 0) :
    inner ℂ (v j s) (v j t) = 0 := by
  obtain ⟨B,hB⟩ := h.2.2.1 i j hij
  have H := B.orthonormal.inner_eq_zero hne
  rw [hB, TensorProduct.inner_tmul] at H
  exact (mul_eq_zero.mp H).resolve_left hz

lemma grid_sum (h : IsFamily v) (i : R) (a : Space A) :
    ∑ t, wt a (v i t) = Fintype.card A * ‖a‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ r, ∑ c, wt a (v i (r,c)) = ‖a‖ ^ 2 from
    fun r => basis_sum (h.1 i r) a]
  rw [sum_const, card_univ, nsmul_eq_mul]

lemma product_sum (h : IsFamily v) {i j : R} (hij : i ≠ j) (a b : Space A) :
    ∑ t, wt a (v i t) * wt b (v j t) = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  obtain ⟨B,hB⟩ := h.2.2.1 i j hij
  simpa only [wt, hB, TensorProduct.inner_tmul, TensorProduct.norm_tmul, norm_mul, mul_pow]
    using B.sum_sq_norm_inner_left (a ⊗ₜ[ℂ] b)


private lemma other_le (h : IsFamily v) {s t : A × A} (hst : s ≠ t)
    (J : Finset R) : ∑ j ∈ J, wt (v j s) (v j t) ≤ 1 := by
  by_cases H : ∃ j ∈ J, inner ℂ (v j s) (v j t) ≠ 0
  · obtain ⟨j,hj,hz⟩ := H
    rw [sum_eq_single_of_mem j hj (fun k _ hk => wt_zero (pair_orth h hk.symm hst hz))]
    simpa only [norm_entry h, one_pow] using wt_le (norm_entry h j t) (v j s)
  · push Not at H
    rw [sum_eq_zero (fun j hj => wt_zero (H j hj))]
    exact zero_le_one

variable [Fintype R]

private lemma cell_energy [DecidableEq A] [DecidableEq R]
    (h : IsFamily v) (i : R) (s t : A × A) (f : Space A)
    (hf : inner ℂ f (v i s) = 0) :
    (if s.1 = t.1 then wt f (v i t) else 0) +
      (if s.2 = t.2 then wt f (v i t) else 0) +
      ∑ j ∈ univ.erase i, wt f (v i t) * wt (v j s) (v j t) ≤
      if inner ℂ (v i s) (v i t) = 0 then wt f (v i t) else 0 := by
  by_cases hst : s = t
  · subst t
    simp [wt_zero hf]
  rw [← mul_sum]
  by_cases hr : s.1 = t.1
  · have hc : s.2 ≠ t.2 := fun e => hst (Prod.ext hr e)
    simp [hr, hc, row_orth h _ hst hr, wt_zero (row_orth h _ hst hr)]
  by_cases hc : s.2 = t.2
  · simp [hr, hc, col_orth h _ hst hc, wt_zero (col_orth h _ hst hc)]
  rw [ite_eq_right hr, ite_eq_right hc, zero_add, zero_add]
  split
  · exact mul_le_of_le_one_right (wt_nonneg _ _) (other_le h hst _)
  · rename_i hz
    rw [sum_eq_zero (fun j hj => wt_zero
      (pair_orth h (mem_erase.mp hj).1.symm hst hz)), mul_zero]

/-- Equation (upper-energy), homogeneous in the test vector. -/
theorem energy (h : IsFamily v) (i : R) (s : A × A) (f : Space A)
    (hf : inner ℂ f (v i s) = 0) :
    (Fintype.card R + 1 : ℝ) * ‖f‖ ^ 2 ≤
      ∑ t with inner ℂ (v i s) (v i t) = 0, wt f (v i t) := by
  classical
  have H := sum_le_sum (s := univ) (fun t _ => cell_energy h i s t f hf)
  rw [sum_add_distrib, sum_add_distrib] at H
  have row : (∑ t : A × A, if s.1 = t.1 then wt f (v i t) else 0) = ‖f‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact basis_sum (h.1 i s.1) f
  have col : (∑ t : A × A, if s.2 = t.2 then wt f (v i t) else 0) = ‖f‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact basis_sum (h.2.1 i s.2) f
  have oth : (∑ t, ∑ j ∈ univ.erase i, wt f (v i t) * wt (v j s) (v j t)) =
      (Fintype.card R - 1 : ℝ) * ‖f‖ ^ 2 := by
    rw [sum_comm]
    have hn : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [sum_eq_card_nsmul (b := ‖f‖ ^ 2), card_erase_of_mem (mem_univ i), card_univ,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    intro j hj
    rw [product_sum h (mem_erase.mp hj).1.symm, norm_entry h, one_pow, mul_one]
  rw [row,col,oth] at H
  rw [sum_filter]
  convert H using 1
  ring

end QuantumLatin.Rank
