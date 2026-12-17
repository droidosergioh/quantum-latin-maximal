module

public import QuantumLatin.RankFibers

/-!
# Explicit logarithmic costs for the support tail estimate
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Real

private lemma log_sq {p : ℝ} (hp : 1 ≤ p) : log p ^ 2 ≤ 4 * p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have H := log_le_self (sqrt_nonneg p)
  rw [log_sqrt hp0.le] at H
  have hsq := pow_le_pow_left₀ (log_nonneg hp) (show log p ≤ 2 * √p by linarith) 2
  rwa [mul_pow, sq_sqrt hp0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq

private lemma log_power_two (n : ℕ) : log ((2 : ℝ) ^ n) ≤ n := by
  rw [log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) log_two_le

private lemma overhead {k H p : ℝ} (hp : 2 ≤ p) (hk : 2 ≤ k) (hk' : k ≤ 2 * p)
    (hh : k ≤ H) (hh' : H ≤ 256 * p ^ 2) : reductionCost k H ≤ 800 * p := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hh0 : 0 < H := by linarith
  have hkH : 1 ≤ k * H := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hc : log (k * H) ≤ 9 + 3 * log p := by
    have H₀ : k * H ≤ 2 ^ 9 * p ^ 3 := by
      exact (mul_le_mul hk' hh' hh0.le (by positivity)).trans_eq (by ring)
    have h := log_le_log (by positivity) H₀
    rw [log_mul (by positivity : (2 : ℝ) ^ 9 ≠ 0) (by positivity), log_pow p] at h
    have h' := log_power_two 9
    norm_num at h h'
    linarith
  have hd : log H ≤ 8 + 2 * log p := by
    have ht : H ≤ 2 ^ 8 * p ^ 2 := by norm_num; exact hh'
    have h := log_le_log hh0 ht
    rw [log_mul (by positivity) (by positivity), log_pow p] at h
    have h' := log_power_two 8
    norm_num at h h'
    linarith
  have hl : log (1 + H * (k * H)) ≤ 18 + 5 * log p := by
    have H₀ : 1 ≤ H * (k * H) := one_le_mul_of_one_le_of_one_le (by linarith) hkH
    have h := log_le_log (by positivity)
      (show 1 + H * (k * H) ≤ 2 * (H * (k * H)) by linarith)
    rw [log_mul (by positivity) (by positivity), log_mul hh0.ne' (by positivity)] at h
    linarith only [h,hd,hc,log_two_le]
  have h0 := log_nonneg hp1
  have hmul := mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hl (le_refl 1)) (by norm_num : (0 : ℝ) ≤ 2))
    (le_refl 1)) hc (log_nonneg hkH) (by positivity)
  unfold reductionCost
  linarith only [hmul,hl,log_sq hp1,log_le_self hp0.le,hk',hp]

private lemma family_H {p α H k : ℝ} (hp : 2 ≤ p) (ha : 0 < α) (ha' : α ≤ 1)
    (hpa : 1 ≤ p * α) (he : H * α = 256 * p) (hk' : k ≤ 2 * p) :
    k ≤ H ∧ H ≤ 256 * p ^ 2 := by
  have hp0 : 0 < p := by linarith
  constructor
  · apply (mul_le_mul_iff_left₀ ha).mp
    have h := mul_le_mul_of_nonneg_right hk' ha.le
    linarith only [he,h,mul_le_mul_of_nonneg_left ha' hp0.le,hp0]
  · apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [he,mul_le_mul_of_nonneg_left hpa hp0.le]

private lemma log_large {p α H d : ℝ} (hp : 2 ≤ p) (ha : 0 < α) (ha' : α ≤ 1)
    (he : H * α = 256 * p) (hh : 0 < H) (hd : p / 20 ≤ d) :
    log (1 + 4096 * H / d) ≤ 25 - log α := by
  have hd0 : 0 < d := by linarith
  have h : 1 + 4096 * H / d ≤ 2 ^ 25 / α := by
    rw [le_div_iff₀ ha, add_mul, one_mul, div_mul_eq_mul_div, mul_assoc, he]
    have h' : (4096 * (256 * p)) / d ≤ 20971520 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith
  have hb := log_le_log (by positivity) h
  rw [log_div (by positivity) ha.ne'] at hb
  have ht := log_power_two 25
  norm_num at hb ht
  linarith

private lemma log_small {p α H d : ℝ} (hp : 2 ≤ p) (ha : 0 < α) (ha' : α ≤ 1)
    (he : H * α = 256 * p) (hh : 0 < H) (hd : 1 ≤ d) :
    log (1 + 4096 * H / d) ≤ 21 + log p - log α := by
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  have h : 1 + 4096 * H / d ≤ 2 ^ 21 * p / α := by
    rw [le_div_iff₀ ha, add_mul, one_mul, div_mul_eq_mul_div, mul_assoc, he]
    have h' := div_le_self (by positivity : 0 ≤ 4096 * (256 * p)) hd
    linarith
  have hb := log_le_log (by positivity) h
  rw [log_div (by positivity) ha.ne', log_mul (by positivity) hp0.ne'] at hb
  have ht := log_power_two 21
  norm_num at hb ht
  linarith

private lemma tail_cost {p α H d k w : ℝ} (hp : 2 ≤ p) (ha : 0 < α) (ha' : α ≤ 1)
    (he : H * α = 256 * p) (hk : 2 ≤ k) (hk' : k ≤ 2 * p)
    (hh : k ≤ H) (hh' : H ≤ 256 * p ^ 2) (hd : 1 ≤ d) (hw : p * log p ≤ w)
    (h : w ≤ p + k * (21 - log α) + min k (d + 9 * p / 10) * log p +
      reductionCost k H + k / 256 * log (1 + 4096 * H / d)) :
    w ≤ k * log p + 22000 * p * (1 - log α) := by
  have hp0 : 0 < p := by linarith
  have hh0 : 0 < H := by linarith
  have hk0 : 0 < k := by linarith
  have hl := log_nonneg (show 1 ≤ p by linarith)
  have hl' := log_nonpos ha.le ha'
  have hu := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 21 - log α by linarith)
  have hc := overhead hp hk hk' hh hh'
  have hn := mul_nonpos_of_nonneg_of_nonpos hp0.le hl'
  by_cases hd' : p / 20 ≤ d
  · have hs := mul_le_mul_of_nonneg_right (min_le_left k (d + 9 * p / 10)) hl
    have H₀ := mul_le_mul (div_le_div_of_nonneg_right hk' (by norm_num : (0 : ℝ) ≤ 256))
      (log_large hp ha ha' he hh0 hd')
      (log_nonneg (by simp; positivity)) (by positivity)
    linarith only [h,hu,hc,hn,hs,H₀,hp0]
  have hs := mul_le_mul_of_nonneg_right
    ((min_le_right k (d + 9 * p / 10)).trans (by linarith : d + 9 * p / 10 ≤ 19 * p / 20)) hl
  have H₀ := mul_le_mul (div_le_div_of_nonneg_right hk' (by norm_num : (0 : ℝ) ≤ 256))
    (log_small hp ha ha' he hh0 hd)
    (log_nonneg (by simp; positivity)) (by positivity)
  have hlower : w ≤ 24 / 25 * (p * log p) + 850 * p * (1 - log α) := by
    linarith only [h,hu,hc,hn,hs,H₀,hp0,mul_nonneg hp0.le hl]
  linarith only [hlower,hw,hn,hp0,mul_nonneg hk0.le hl]

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
  {v : R → A × A → Space A}

/-- Tail bound from a single square and row with sufficiently many
good small entries per projector dimension. The threshold `p α ≥ 1`
also covers the range `α ≥ 1 / log p` from the paper. -/
theorem local_tail (h : IsFamily v) (i : R) (e : A)
    {p α H : ℝ} (hp : 2 ≤ p)
    (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) ≤ p)
    (hw : p * log p ≤ log (Fintype.card A))
    (ha : 0 < α) (ha' : α ≤ 1) (hpa : 1 ≤ p * α) (he : H * α = 256 * p)
    {k : ℕ} (hk : 2 ≤ k) (hk' : (k : ℝ) ≤ 2 * p)
    (S : Finset (A × A)) (hs : S ⊆ small (v i) e k)
    (hpos : 0 < (S.card : ℝ)) (hg : ∀ s ∈ S, good (v i) e p s)
    (hd : 128 * (Fintype.card A : ℝ) * (projectors (v i) e).rank ≤ H * S.card) :
    log (Fintype.card A) ≤ k * log p + 22000 * p * (1 - log α) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hh,hh'⟩ := family_H hp ha ha' hpa he hk'
  obtain ⟨V,T,ht,ht',hsize,hm,hx,hl,hr⟩ := starting_set h i e (by linarith : 0 < p)
    (by linarith : 0 < H) (by omega : 1 ≤ k) S hs hpos hg hd
  have hs' (s) (hst : s ∈ T) := (mem_small.mp (hs (ht hst))).2
  obtain ⟨Z,hz,hn,hc,hred⟩ := reduce_coords h i e V (by omega : 0 < k)
    hh T ht' hx hs' hsize hm hr
  have H₁ := reduced_count h i e V Z hn (fun s hu => hs' s (hz hu)) ha ha' he hq
    (by linarith) hc (fun s hu => hl s (hz hu))
  have hd' : (1 : ℝ) ≤ projectedDim (v i) V Z := by
    exact_mod_cast (show 1 ≤ projectedDim (v i) V Z from
      projectedDim_pos hn (fun s hm => hx s (hz hm)))
  exact tail_cost hp ha ha' he hk2 hk' hh hh' hd' hw (hred.trans
    (add_le_add (add_le_add H₁ le_rfl) le_rfl))

end QuantumLatin.Rank
