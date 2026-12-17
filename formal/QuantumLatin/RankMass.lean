module

public import QuantumLatin.RankEnergy

/-!
# Mass and entry counts in arbitrary subspaces

The statements allow any subset of the cells in a given subspace. This
avoids a decidability requirement on membership in a subspace and also
allows direct applications to sets selected by their supports.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Module Submodule
open scoped InnerProductSpace

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

lemma proj_mem (W : Submodule ℂ (Space A)) (x : Space A) : W.starProjection x ∈ W :=
  (W.orthogonalProjectionOnto x).property

lemma inner_proj {W : Submodule ℂ (Space A)} {a : Space A} (ha : a ∈ W) (x : Space A) :
    inner ℂ a (W.starProjection x) = inner ℂ a x := by
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr ha]

private lemma proj_sq_sum (W : Submodule ℂ (Space A)) (x : Space A) :
    ∑ j, wt (stdOrthonormalBasis ℂ W j : Space A) x = ‖W.starProjection x‖ ^ 2 := by
  have H := (stdOrthonormalBasis ℂ W).sum_sq_norm_inner_right (W.orthogonalProjectionOnto x)
  simp_rw [inner_orthogonalProjectionOnto_eq_of_mem_left] at H
  exact H

private lemma proj_sum_grid (h : IsFamily v) (i : R) (W : Submodule ℂ (Space A)) :
    ∑ t, ‖W.starProjection (v i t)‖ ^ 2 = (finrank ℂ W : ℝ) * Fintype.card A := by
  simp_rw [← proj_sq_sum W]
  rw [sum_comm]
  have hw (j) : ‖(stdOrthonormalBasis ℂ W j : Space A)‖ = 1 :=
    (stdOrthonormalBasis ℂ W).orthonormal.norm_eq_one j
  simp_rw [grid_sum h, hw, one_pow, mul_one]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

private lemma line_sq (u a : Space A) :
    ‖u‖ ^ 2 * ‖(ℂ ∙ u).starProjection a‖ ^ 2 = wt a u := by
  have hu : u ∈ ℂ ∙ u := mem_span_singleton_self u
  obtain ⟨z,hz⟩ := mem_span_singleton.mp (proj_mem (ℂ ∙ u) a)
  rw [wt_comm, wt, ← inner_proj hu, ← hz, inner_smul_right, norm_smul,
    inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_of_nonneg (norm_nonneg _)]
  ring

/-- Removing the line through the projection of `x` kills its inner product
with `a` and gives the exact difference in the induction. -/
private lemma remove_line {W : Submodule ℂ (Space A)} {a : Space A} (ha : a ∈ W)
    (x : Space A) :
    let u := W.starProjection x
    let L := ℂ ∙ u
    Lᗮ.starProjection a ∈ (Lᗮ ⊓ W : Submodule ℂ (Space A)) ∧
      ‖u‖ ^ 2 * ‖Lᗮ.starProjection a‖ ^ 2 = ‖u‖ ^ 2 * ‖a‖ ^ 2 - wt a x := by
  intro u L
  have hl : L ≤ W := (span_singleton_le_iff_mem _ _).mpr (proj_mem W x)
  refine ⟨⟨proj_mem _ _, ?_⟩, ?_⟩
  · rw [starProjection_orthogonal_val]
    exact W.sub_mem ha (hl (proj_mem L a))
  · have hw : ‖u‖ ^ 2 * ‖L.starProjection a‖ ^ 2 = wt a x := by
      rw [line_sq, wt, wt, inner_proj ha]
    rw [← hw, norm_sq_eq_add_norm_sq_starProjection a L]
    ring

private lemma line_mass (h : IsFamily v) (i : R)
    {W : Submodule ℂ (Space A)} (hw : finrank ℂ W = 1)
    (a : Space A) (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) :
    ∑ s ∈ S, wt a (v i s) ≤ ‖a‖ ^ 2 := by
  rcases S.eq_empty_or_nonempty with h0|⟨s,hsm⟩
  · rw [h0,sum_empty]
    exact sq_nonneg _
  have one := eq_span_singleton_of_mem_of_finrank_eq_one hw (hs s hsm) (entry_ne h i s)
  rw [sum_eq_single_of_mem s hsm]
  · exact wt_le (norm_entry h _ _) _
  intro t ht hne
  obtain ⟨z,hz⟩ := mem_span_singleton.mp (one ▸ hs t ht : v i t ∈ ℂ ∙ v i s)
  exact (hne (h.2.2.2 i t s z hz.symm)).elim

variable [Fintype R]

private lemma space_energy (h : IsFamily v) (i : R)
    {W : Submodule ℂ (Space A)} {d : ℕ} (hw : finrank ℂ W = d + 1)
    (s : A × A) (hs : v i s ∈ W) :
    (d : ℝ) * (Fintype.card R + 1 : ℝ) ≤
      ∑ t with inner ℂ (v i s) (v i t) = 0, ‖W.starProjection (v i t)‖ ^ 2 := by
  let H := (ℂ ∙ v i s)ᗮ ⊓ W
  have hsle := (span_singleton_le_iff_mem _ _).mpr hs
  have hd : finrank ℂ H = d := finrank_add_inf_finrank_orthogonal' hsle (by
    rw [finrank_span_singleton (entry_ne h _ _),hw,Nat.add_comm])
  let B := stdOrthonormalBasis ℂ H
  have en (j) : (Fintype.card R + 1 : ℝ) ≤
      ∑ t with inner ℂ (v i s) (v i t) = 0, wt (B j : Space A) (v i t) := by
    have hz : inner ℂ (B j : Space A) (v i s) = 0 :=
      mem_orthogonal_singleton_iff_inner_left.mp (B j).property.1
    have hn : ‖(B j : Space A)‖ = 1 := B.orthonormal.norm_eq_one j
    simpa only [hn,one_pow,mul_one] using energy h i s (B j) hz
  have E := sum_le_sum (s := univ) (fun j _ => en j)
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, sum_comm] at E
  rw [← hd]
  refine E.trans (sum_le_sum (fun t _ => ?_))
  rw [proj_sq_sum]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have ht := H.norm_orthogonalProjectionOnto_apply_le (W.starProjection (v i t))
  rw [orthogonalProjectionOnto_starProjection_of_le (show H ≤ W from inf_le_right)] at ht
  exact ht

/-- Reverse the two sums after applying the energy inequality. -/
private lemma reverse_sum (h : IsFamily v) (i : R)
    {W : Submodule ℂ (Space A)} {d : ℕ} (hw : finrank ℂ W = d + 1)
    (a : Space A) (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) :
    (d : ℝ) * (Fintype.card R + 1 : ℝ) * (∑ s ∈ S, wt a (v i s)) ≤
      ∑ t, ‖W.starProjection (v i t)‖ ^ 2 *
        ∑ s ∈ S with inner ℂ (v i s) (v i t) = 0, wt a (v i s) := by
  have E := sum_le_sum (s := S) (fun s hsm =>
    mul_le_mul_of_nonneg_right (space_energy h i hw s (hs s hsm)) (wt_nonneg a (v i s)))
  rw [← mul_sum] at E
  refine E.trans_eq ?_
  simp only [sum_filter, sum_mul, mul_sum, ite_mul, mul_ite, mul_zero, zero_mul]
  exact sum_comm

private lemma cut_mass {x : A × A → Space A}
    {d : ℕ} {b : ℝ} (ih : ∀ U : Submodule ℂ (Space A), finrank ℂ U = d →
      ∀ a ∈ U, ∀ T : Finset (A × A), (∀ s ∈ T, x s ∈ U) →
      ∑ s ∈ T, wt a (x s) ≤ b * ‖a‖ ^ 2)
    {W : Submodule ℂ (Space A)} (hw : finrank ℂ W = d + 1)
    {a : Space A} (ha : a ∈ W) (S : Finset (A × A)) (hs : ∀ s ∈ S, x s ∈ W)
    (t : A × A) :
    ‖W.starProjection (x t)‖ ^ 2 * (∑ s ∈ S with inner ℂ (x s) (x t) = 0, wt a (x s)) ≤
      b * (‖W.starProjection (x t)‖ ^ 2 * ‖a‖ ^ 2 - wt a (x t)) := by
  by_cases hz : W.starProjection (x t) = 0
  · have hn := inner_proj ha (x t)
    rw [hz,inner_zero_right] at hn
    simp [hz, wt_zero hn.symm]
  let u := W.starProjection (x t)
  let L := ℂ ∙ u
  let T := S.filter fun s => inner ℂ (x s) (x t) = 0
  have hl : L ≤ W := (span_singleton_le_iff_mem _ _).mpr (proj_mem W _)
  have hd : finrank ℂ (Lᗮ ⊓ W : Submodule ℂ (Space A)) = d :=
    finrank_add_inf_finrank_orthogonal' hl (by
      rw [finrank_span_singleton hz, hw, Nat.add_comm])
  have ht (s) (hst : s ∈ T) : x s ∈ (Lᗮ ⊓ W : Submodule ℂ (Space A)) := by
    obtain ⟨hsm,hso⟩ := mem_filter.mp hst
    exact ⟨mem_orthogonal_singleton_iff_inner_left.mpr ((inner_proj (hs s hsm) _).trans hso),
      hs s hsm⟩
  have hwt (s) (hst : s ∈ T) : wt (Lᗮ.starProjection a) (x s) = wt a (x s) := by
    rw [wt, wt, inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr (ht s hst).1]
  obtain ⟨hm,he⟩ := remove_line ha (x t)
  have H := ih _ hd _ hm T ht
  rw [sum_congr rfl hwt] at H
  rw [← he, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left H (sq_nonneg _)

/-- Subspace mass in dimension `d + 1`. -/
theorem mass_succ (h : IsFamily v) (i : R) (d : ℕ)
    (W : Submodule ℂ (Space A)) (hw : finrank ℂ W = d + 1)
    (a : Space A) (ha : a ∈ W) (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) :
    ∑ s ∈ S, wt a (v i s) ≤
      ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ d * ‖a‖ ^ 2 := by
  induction d generalizing W a S with
  | zero =>
    rw [pow_zero, one_mul]
    exact line_mass h i hw a S hs
  | succ d ih =>
    have step := (reverse_sum h i hw a S hs).trans
      (sum_le_sum (fun t _ => cut_mass ih hw ha S hs t))
    rw [← mul_sum, sum_sub_distrib, ← sum_mul, grid_sum h, proj_sum_grid h, hw,
      Nat.cast_succ, Nat.cast_succ] at step
    apply (mul_le_mul_iff_right₀ (show 0 < (d + 1 : ℝ) *
      (Fintype.card R + 1 : ℝ) by positivity)).mp
    refine step.trans_eq ?_
    rw [pow_succ]
    have hn : (Fintype.card R : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one]
    have he := div_mul_cancel₀ (Fintype.card A : ℝ) hn
    generalize (Fintype.card A : ℝ) / (Fintype.card R + 1) = q at he ⊢
    rw [← he]
    ring

/-- Equation (upper-mass) for any selected set of entries in `W`. -/
theorem upper_mass (h : IsFamily v) (i : R) {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule ℂ (Space A)) (hw : finrank ℂ W = d)
    (a : Space A) (ha : a ∈ W) (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) :
    ∑ s ∈ S, ‖inner ℂ a (v i s)‖ ^ 2 ≤
      ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ (d - 1) * ‖a‖ ^ 2 :=
  mass_succ h i (d - 1) W (hw.trans (Nat.sub_add_cancel hd).symm) a ha S hs

/-- The counting conclusion of the subspace mass lemma. -/
theorem upper_count (h : IsFamily v) (i : R) {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule ℂ (Space A)) (hw : finrank ℂ W = d)
    (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) :
    (S.card : ℝ) ≤ d * ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ (d - 1) := by
  let B := stdOrthonormalBasis ℂ W
  have hwj (j) : (∑ s ∈ S, wt (B j : Space A) (v i s)) ≤
      ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ (d - 1) := by
    have hn : ‖(B j : Space A)‖ = 1 := B.orthonormal.norm_eq_one j
    simpa only [wt, hn, one_pow, mul_one] using upper_mass h i hd W hw _ (B j).property S hs
  have H := sum_le_sum (s := univ) (fun j _ => hwj j)
  rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  have one (s) (hm : s ∈ S) : ∑ j, wt (B j : Space A) (v i s) = 1 := by
    rw [proj_sq_sum, norm_starProjection_apply _ (hs s hm), norm_entry h, one_pow]
  simpa only [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one, hw] using H

/-- For the two-coordinate argument only the plane case is needed. -/
theorem plane_count (h : IsFamily v) (i : R)
    (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) < 3)
    (W : Submodule ℂ (Space A)) (hw : finrank ℂ W = 2)
    (S : Finset (A × A)) (hs : ∀ s ∈ S, v i s ∈ W) : S.card ≤ 5 := by
  have H := upper_count h i (d := 2) (by decide) W hw S hs
  norm_num at H
  have H' : (S.card : ℝ) < 6 := by linarith
  have : S.card < 6 := by exact_mod_cast H'
  omega

end QuantumLatin.Rank
