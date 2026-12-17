module

public import QuantumLatin.RankLeverage
public import QuantumLatin.RankEstimate

/-!
# Choosing a large set of cells with controlled projected dimension
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module

variable {A R : Type} [Fintype A] [DecidableEq A] {v : R → A × A → Space A}

lemma sum_dim_hits (h : IsFamily v) (i : R) (e : A) (k : ℕ) (hk : 1 ≤ k)
    {U : Finset (A × A)} (hu : U ⊆ small (v i) e k) :
    ∑ a, finrank ℂ (cellSpan (v i) (hits (v i) e a U)) ≤ k * (projectors (v i) e).rank := by
  let S := small (v i) e k
  have H (a) : finrank ℂ (cellSpan (v i) (hits (v i) e a U)) ≤
      growth (v i) e a S + 1 := by
    rw [← dim_coordSpace h]
    apply cellSpan_dim_le
    intro s hs
    obtain ⟨hm,ha⟩ := mem_filter.mp hs
    exact hit_mem (mem_filter.mpr ⟨hu hm,ha⟩)
  have he : k * ((projectors (v i) e).rank - Fintype.card A) + k * Fintype.card A =
      k * (projectors (v i) e).rank := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (rank_ge h i e)]
  have hs := sum_le_sum (s := univ) (fun a _ => H a)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hs
  exact hs.trans ((Nat.add_le_add (growth_budget h i e k)
    (Nat.le_mul_of_pos_left _ hk)).trans_eq he)

omit [DecidableEq A] in
lemma mass_cells_le_card (h : IsFamily v) (i : R) (e a : A) (T : Finset (A × A)) :
    ∑ s ∈ T, wt (v i (e,a)) (v i s) ≤ (T.card : ℝ) := by
  have H (s) (_ : s ∈ T) : wt (v i (e,a)) (v i s) ≤ 1 := by
    simpa only [norm_entry h,one_pow] using wt_le (norm_entry h i s) (v i (e,a))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum H

private lemma hit_selection (h : IsFamily v) (i : R) (e : A)
    {k : ℕ} (hk : 1 ≤ k) {H : ℝ} (hh : 0 < H)
    {U : Finset (A × A)} (hu : U ⊆ small (v i) e k) (hpos : 0 < (U.card : ℝ))
    (hd : (Fintype.card A : ℝ) * (projectors (v i) e).rank ≤ H * U.card) :
    ∃ a : A, (Fintype.card A : ℝ) ≤ k * H * (hits (v i) e a U).card ∧
      (finrank ℂ (cellSpan (v i) (hits (v i) e a U)) : ℝ) ≤ k * H := by
  let b (a) := coordMass (v i) e a U
  let g (a) := finrank ℂ (cellSpan (v i) (hits (v i) e a U))
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hg : (∑ a, (g a : ℝ)) ≤ k * ((projectors (v i) e).rank : ℝ) := by
    unfold g
    exact_mod_cast sum_dim_hits h i e k hk hu
  have hb : ∑ a, b a = (U.card : ℝ) := coordMass_sum h i e U
  have ht : (Fintype.card A : ℝ) * (∑ a, (g a : ℝ)) ≤ (k * H) * ∑ a, b a := by
    rw [hb]
    linarith only [mul_le_mul_of_nonneg_left hg hn.le, mul_le_mul_of_nonneg_left hd hk'.le]
  obtain ⟨a,ha,hle⟩ := pick_coordinate b g (fun _ => coordMass_nonneg _ _ _ _)
    hn.le (hb.symm ▸ hpos) ht
  have hl : b a ≤ ((hits (v i) e a U).card : ℝ) := mass_cells_le_card h i e a _
  have ht' : (hits (v i) e a U).Nonempty := card_pos.mp (by exact_mod_cast ha.trans_le hl)
  obtain ⟨s,hs⟩ := ht'
  have hg' := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (cell_mem (x := v i) hs))
  rw [finrank_span_singleton (entry_ne h i s)] at hg'
  have hg1 : 1 ≤ (g a : ℝ) := by unfold g; exact_mod_cast hg'
  have hb' : b a ≤ Fintype.card A := by
    have H' : b a ≤ ∑ t, wt (v i (e,a)) (v i t) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => wt_nonneg _ _)
    rwa [grid_sum h, norm_entry h, one_pow, mul_one] at H'
  refine ⟨a, ?_, ?_⟩
  · exact (le_mul_of_one_le_right hn.le hg1).trans
      (hle.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_comm _ ((k : ℝ) * H)]
  exact hle.trans (mul_le_mul_of_nonneg_left hb' (by positivity))

/-- The selected set `T` has size at least `n / (k H)` and projected
dimension at most `k H`. The simultaneous bound is retained for every
subsequent stage. -/
theorem starting_set (h : IsFamily v) (i : R) (e : A) {p H : ℝ} (hp : 0 < p) (hh : 0 < H)
    {k : ℕ} (hk : 1 ≤ k) (S : Finset (A × A)) (hs : S ⊆ small (v i) e k)
    (hpos : 0 < (S.card : ℝ)) (hg : ∀ s ∈ S, good (v i) e p s)
    (hd : 128 * (Fintype.card A : ℝ) * (projectors (v i) e).rank ≤ H * S.card) :
    ∃ (V : Submodule ℂ (Space A)) (T : Finset (A × A)), T ⊆ S ∧ T.Nonempty ∧
      (Fintype.card A : ℝ) ≤ k * H * T.card ∧ (projectedDim (v i) V T : ℝ) ≤ k * H ∧
      (∀ s ∈ T, v i s ∉ V) ∧ (∀ s ∈ T, leverage (v i) e V (supp (v i) e s) ≤ 9 * p / 10) ∧
      ∀ U, (matrixIncrement (v i) e V U : ℝ) ≤ H * projectedDim (v i) V U := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  obtain ⟨V,hV,hall⟩ := hereditary h i e H
  have hdim : 128 * (Fintype.card A : ℝ) * finrank ℂ V ≤ S.card := by
    apply (mul_le_mul_iff_right₀ hh).mp
    linarith only [hd, mul_le_mul_of_nonneg_left hV hn.le]
  obtain ⟨U,hu,hc,hnv,hl⟩ := retain_cells h i e V hp S hg hdim
  have hd' : (Fintype.card A : ℝ) * (projectors (v i) e).rank ≤ H * U.card := by
    linarith only [hd, mul_le_mul_of_nonneg_left hc hh.le,
      mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) U.card)]
  obtain ⟨a,ha,hg'⟩ := hit_selection h i e hk hh (hu.trans hs) (by linarith) hd'
  have ht : hits (v i) e a U ⊆ U := filter_subset _ _
  have ht' : (hits (v i) e a U).Nonempty := by
    by_contra ht0
    rw [not_nonempty_iff_eq_empty.mp ht0, card_empty, Nat.cast_zero, mul_zero] at ha
    exact hn.not_ge ha
  exact ⟨V,_,ht.trans hu,ht',ha,(Nat.cast_le.mpr (projectedDim_le _ _ _)).trans hg',
    fun s hm => hnv s (ht hm),fun s hm => hl s (ht hm),hall⟩

end QuantumLatin.Rank
