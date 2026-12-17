module

public import QuantumLatin.RankDensity
public import QuantumLatin.RankMass

/-!
# Projection weights on a row and the leverage condition
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module
open scoped InnerProductSpace

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

def leverage (x : A × A → Space A) (e : A) (V : Submodule ℂ (Space A)) (S : Finset A) :=
  ∑ a ∈ S, ‖V.starProjection (x (e,a))‖ ^ 2

lemma leverage_row (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A)) :
    leverage (v i) e V univ = (finrank ℂ V : ℝ) := by
  let B := stdOrthonormalBasis ℂ V
  have H (a) : ‖V.starProjection (v i (e,a))‖ ^ 2 =
      ∑ j, wt (B j : Space A) (v i (e,a)) := by
    have H' := B.sum_sq_norm_inner_right (V.orthogonalProjectionOnto (v i (e,a)))
    simp_rw [inner_orthogonalProjectionOnto_eq_of_mem_left] at H'
    exact H'.symm
  unfold leverage
  simp_rw [H]
  rw [sum_comm]
  have hw (j) : ‖(B j : Space A)‖ = 1 := B.orthonormal.norm_eq_one j
  simp_rw [basis_sum (h.1 i e), hw, one_pow]
  simp

lemma leverage_le (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A)) (S : Finset A) :
    leverage (v i) e V S ≤ S.card := by
  have H (a) (_ : a ∈ S) : ‖V.starProjection (v i (e,a))‖ ^ 2 ≤ 1 := by
    have h1 := V.norm_starProjection_apply_le (v i (e,a))
    rw [norm_entry h] at h1
    exact pow_le_one₀ (norm_nonneg _) h1
  simpa only [leverage, sum_const, nsmul_eq_mul, mul_one] using sum_le_sum H

lemma card_in_space (h : IsFamily v) (i : R) {V : Submodule ℂ (Space A)}
    {U : Finset (A × A)} (hu : ∀ s ∈ U, v i s ∈ V) :
    (U.card : ℝ) ≤ (Fintype.card A : ℝ) * finrank ℂ V := by
  have h1 (s) (hs : s ∈ U) : ‖V.starProjection (v i s)‖ ^ 2 = 1 := by
    rw [starProjection_eq_self_iff.mpr (hu s hs), norm_entry h, one_pow]
  calc
    (U.card : ℝ) = ∑ s ∈ U, ‖V.starProjection (v i s)‖ ^ 2 := by
      rw [sum_eq_card_nsmul h1, nsmul_eq_mul, mul_one]
    _ ≤ ∑ s, ‖V.starProjection (v i s)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change ∑ e, leverage (v i) e V univ = _
      rw [sum_eq_card_nsmul (b := (finrank ℂ V : ℝ))
        (fun e _ => leverage_row h i e V), card_univ, nsmul_eq_mul]

/-- Trace bound for the part of the span that is lost under projection. -/
theorem dim_le_projected_add_leverage (h : IsFamily v) (i : R) (e : A)
    (V : Submodule ℂ (Space A)) (U : Finset (A × A)) (S : Finset A)
    (hs : ∀ s ∈ U, supp (v i) e s ⊆ S) :
    (finrank ℂ (cellSpan (v i) U) : ℝ) ≤
      projectedDim (v i) V U + leverage (v i) e V S := by
  let W := V ⊓ cellSpan (v i) U
  have he (a) (ha : a ∉ S) : W.starProjection (v i (e,a)) = 0 := by
    have hl : cellSpan (v i) U ≤ (ℂ ∙ v i (e,a))ᗮ := by
      apply span_le.mpr
      rintro _ ⟨s,hsm,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_right.mpr
        (not_ne_iff.mp fun hn => ha (hs s hsm (mem_supp.mpr hn)))
    rw [starProjection_apply_eq_zero_iff, mem_orthogonal']
    exact fun _ hz => mem_orthogonal_singleton_iff_inner_right.mp (hl hz.2)
  rw [← projectedDim_add (v i) V U, Nat.cast_add]
  apply add_le_add_right
  calc
    (finrank ℂ W : ℝ) = leverage (v i) e W univ := (leverage_row h i e W).symm
    _ = leverage (v i) e W S := by
      symm
      exact sum_subset (subset_univ _) (fun a _ ha => by simp [he a ha])
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      have ht := W.norm_orthogonalProjectionOnto_apply_le (V.starProjection (v i (e,a)))
      rw [orthogonalProjectionOnto_starProjection_of_le (show W ≤ V from inf_le_left)] at ht
      exact pow_le_pow_left₀ (norm_nonneg _) ht _

/-- Heavy coordinates are defined by the reverse change of basis. -/
def heavy (x : A × A → Space A) (e : A) (p : ℝ) (s : A × A) :=
  (supp x e s).filter fun a => 2 * p < ((supp x s.1 (e,a)).card : ℝ)

def light (x : A × A → Space A) (e : A) (p : ℝ) (s : A × A) :=
  (supp x e s).filter fun a => ¬ 2 * p < ((supp x s.1 (e,a)).card : ℝ)

def good (x : A × A → Space A) (e : A) (p : ℝ) (s : A × A) :=
  ((heavy x e p s).card : ℝ) ≤ 4 * p / 5

lemma supp_symm {x : A × A → Space A} {e f a b : A} :
    a ∈ supp x e (f,b) ↔ b ∈ supp x f (e,a) := by
  rw [mem_supp,mem_supp]
  exact not_congr inner_eq_zero_symm

lemma leverage_good (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    (p : ℝ) (s : A × A) (hg : good (v i) e p s) :
    leverage (v i) e V (supp (v i) e s) ≤
      4 * p / 5 + leverage (v i) e V (light (v i) e p s) := by
  have H : leverage (v i) e V (heavy (v i) e p s) +
      leverage (v i) e V (light (v i) e p s) = leverage (v i) e V (supp (v i) e s) :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← H]
  exact add_le_add_left ((leverage_le h _ _ _ _).trans hg) _

variable [DecidableEq A]

private lemma light_row (x : A × A → Space A) (e f a : A) {p : ℝ} (hp : 0 ≤ p) :
    (∑ b, if a ∈ light x e p (f,b) then (1 : ℝ) else 0) ≤ 2 * p := by
  by_cases h : 2 * p < ((supp x f (e,a)).card : ℝ)
  · simp only [light, mem_filter, h, not_true_eq_false, and_false, ite_false, sum_const_zero]
    positivity
  have he (b) : a ∈ light x e p (f,b) ↔ b ∈ supp x f (e,a) := by
    simp only [light, mem_filter, h, not_false_eq_true, and_true, supp_symm (e := e)]
  simp_rw [he]
  rw [sum_boole,filter_mem_eq_inter,univ_inter]
  exact le_of_not_gt h

private lemma light_total (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    {p : ℝ} (hp : 0 ≤ p) (S : Finset (A × A)) :
    ∑ s ∈ S, leverage (v i) e V (light (v i) e p s) ≤
      (Fintype.card A : ℝ) * (2 * p) * finrank ℂ V := by
  have H (s : A × A) : leverage (v i) e V (light (v i) e p s) =
      ∑ a, (if a ∈ light (v i) e p s then (1 : ℝ) else 0) *
        ‖V.starProjection (v i (e,a))‖ ^ 2 := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, leverage]
  have hb (a) : (∑ s ∈ S, if a ∈ light (v i) e p s then (1 : ℝ) else 0) ≤
      (Fintype.card A : ℝ) * (2 * p) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => ite_nonneg zero_le_one le_rfl)) ?_
    rw [Fintype.sum_prod_type]
    have ht := sum_le_sum (s := univ) (fun f _ => light_row (v i) e f a hp)
    rwa [sum_const, card_univ, nsmul_eq_mul] at ht
  simp_rw [H]
  rw [sum_comm, ← leverage_row h i e V]
  unfold leverage
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hb a) (sq_nonneg _)

/-- The two discard steps of the simultaneous dimension argument. -/
theorem retain_cells (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    {p : ℝ} (hp : 0 < p) (S : Finset (A × A))
    (hg : ∀ s ∈ S, good (v i) e p s)
    (hd : 128 * (Fintype.card A : ℝ) * finrank ℂ V ≤ S.card) :
    ∃ U ⊆ S, (S.card : ℝ) ≤ 2 * U.card ∧
      (∀ s ∈ U, v i s ∉ V) ∧ (∀ s ∈ U, leverage (v i) e V (supp (v i) e s) ≤ 9 * p / 10) := by
  classical
  let T := S.filter fun s => v i s ∈ V
  let B := S.filter fun s => 9 * p / 10 < leverage (v i) e V (supp (v i) e s)
  let U := S \ (T ∪ B)
  have ht : (T.card : ℝ) ≤ (Fintype.card A : ℝ) * finrank ℂ V :=
    card_in_space h i (fun _ hs => (mem_filter.mp hs).2)
  have hb : (B.card : ℝ) ≤ 20 * (Fintype.card A : ℝ) * finrank ℂ V := by
    have H (s) (hs : s ∈ B) : p / 10 ≤ leverage (v i) e V (light (v i) e p s) := by
      obtain ⟨hm,hj⟩ := mem_filter.mp hs
      linarith only [hj,leverage_good h i e V p s (hg s hm)]
    have hl := (sum_le_sum H).trans (light_total h i e V hp.le B)
    rw [sum_const,nsmul_eq_mul] at hl
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hl]
  have hsub : T ∪ B ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : (S.card : ℝ) ≤ U.card + (T.card : ℝ) + B.card := by
    have he : U.card + (T ∪ B).card = S.card := by
      rw [show U = S \ (T ∪ B) from rfl, card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
    have hl := card_union_le T B
    exact_mod_cast (show S.card ≤ U.card + T.card + B.card by omega)
  refine ⟨U, sdiff_subset, by linarith, ?_, ?_⟩
  · intro s hs hi
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hm,hi⟩))
  · intro s hs
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
    exact le_of_not_gt fun hgt => hn (mem_union_right _ (mem_filter.mpr ⟨hm,hgt⟩))

end QuantumLatin.Rank
