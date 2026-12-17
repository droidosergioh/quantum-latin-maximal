module

public import QuantumLatin.RankAverages
public import QuantumLatin.RankMaximum

/-!
# Quantitative asymptotic upper bound

We give a concrete absolute constant in the final parenthesis. The
constant and the threshold are chosen for ease of verification.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin
open Rank Real Filter

variable {A R : Type} [Fintype A] [Fintype R] {v : R → A × A → Space A}

/-- Equation (plogp) with an explicit constant and threshold. -/
theorem upper_plogp [Nontrivial A] [Nonempty R] (h : IsFamily v)
    (hl : 1000000 ≤ log (((Fintype.card A : ℝ) - 1) / Fintype.card R)) :
    let p := ((Fintype.card A : ℝ) - 1) / Fintype.card R
    log (Fintype.card A) ≤ p * log p + 300000 * p := by
  classical
  intro p
  obtain ⟨hp,_,hq⟩ := parameters h
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp
  by_cases hw : p * log p ≤ log (Fintype.card A)
  · have hr : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have hpr : p * Fintype.card R = Fintype.card A - (1 : ℝ) := div_mul_cancel₀ _ hr.ne'
    obtain ⟨hs,hb,hd⟩ := reverse_bounds h hpr
    apply average_tail (tests R A) (testGood v p) (testSize v) tests_pos hp hl hw hs hb hd
    intro t ht _ hk ha
    exact rank_tail h hp hpr hq.le hw (testSize v t) (testSize_min h t ht) hk ha
  exact (le_of_not_ge hw).trans (le_add_of_nonneg_right (by positivity))

/-- Version of (plogp) for the released coordinate existence predicate. -/
theorem upper_plogp_M [Nonempty R] {n : ℕ} (hn : 2 ≤ n) (h : M R n)
    (hl : 1000000 ≤ log (((n : ℝ) - 1) / Fintype.card R)) :
    let p := ((n : ℝ) - 1) / Fintype.card R
    log (n : ℝ) ≤ p * log p + 300000 * p := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
  simpa only [Fintype.card_fin] using upper_plogp h.some.as_family
    (by simpa only [Fintype.card_fin] using hl)

namespace Rank

private lemma half_bound {L : ℝ} (hl : 16 ≤ L) : log L ≤ L / 2 := by
  have h0 : 0 ≤ L := by linarith
  have H := log_le_self (sqrt_nonneg L)
  rw [log_sqrt h0] at H
  have hs := sq_nonneg (√L - 4)
  rw [sub_sq, sq_sqrt h0] at hs
  linarith

private lemma solve_log {w p : ℝ} (hw : 0 < w) (hl : 16 ≤ log w) (hp : 0 < p)
    (h : w ≤ p * log p + 300000 * p) :
    w ≤ p * (log w - log (log w) + 300001) := by
  have hl0 : 0 < log w := by linarith
  by_cases hsmall : p ≤ 2 * w / log w
  · have H := log_le_log hp hsmall
    rw [log_div (by positivity) hl0.ne',log_mul (by positivity) hw.ne'] at H
    have ht : log p + 300000 ≤ log w - log (log w) + 300001 := by
      linarith only [H,log_two_le]
    linarith only [h, mul_le_mul_of_nonneg_left ht hp.le]
  have H := (div_lt_iff₀ hl0).mp (lt_of_not_ge hsmall)
  have he := mul_le_mul_of_nonneg_left (half_bound hl) hp.le
  linarith only [H,he,hp]

/-- At every sufficiently large order, the bound in Theorem 3 holds
with an absolute constant of 300001 in the parenthesis. -/
theorem qmax_asymptotic :
    ∀ᶠ n : ℕ in atTop, (qmax n : ℝ) ≤ (n : ℝ) / log n *
      (log (log n) - log (log (log n)) + 300001) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (exp 1000000))
  obtain ⟨hk0,hk1⟩ := max_lt_iff.mp hk
  have hk2 : 2 ≤ k := by exact_mod_cast hk0.le
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp 16))
  filter_upwards [eventually_ge_atTop (max N (max 2 (cutoff k)))] with n hn
  obtain ⟨hnN,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn2,hc⟩ := max_le_iff.mp hn'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 := hN.trans_le (Nat.cast_le.mpr hnN)
  have h2 := log_lt_log (exp_pos _) h1
  rw [log_exp] at h2
  have hw := (exp_pos _).trans h2
  have hl := log_lt_log (exp_pos _) h2
  rw [log_exp] at hl
  have hfac : 0 ≤ log (log n) - log (log (log n)) + 300001 := by
    linarith only [hl, half_bound hl.le]
  rcases Nat.eq_zero_or_pos (qmax n) with he|hr
  · rw [he,Nat.cast_zero]
    positivity
  have hq : M (Fin (qmax n)) n := (qmax_greatest hn2).1
  have : Nonempty (Fin (qmax n)) := ⟨⟨0,hr⟩⟩
  have hr' : (0 : ℝ) < qmax n := Nat.cast_pos.mpr hr
  let p := ((n : ℝ) - 1) / qmax n
  have hk' : (k : ℝ) < p := by
    apply (lt_div_iff₀ hr').mpr
    rw [← Nat.cast_pred (show 0 < n by omega)]
    exact_mod_cast qmax_cutoff hn2 k hk2 hc
  have hp0 : 0 < p := (exp_pos _).trans (hk1.trans hk')
  have hp := log_le_log (exp_pos _) (hk1.trans hk').le
  rw [log_exp] at hp
  have H : log (n : ℝ) ≤ p * log p + 300000 * p := by
    simpa only [Fintype.card_fin] using upper_plogp_M hn2 hq
      (by simpa only [Fintype.card_fin] using hp)
  have he : (qmax n : ℝ) * p = (n : ℝ) - 1 := mul_div_cancel₀ _ hr'.ne'
  have hu := mul_le_mul_of_nonneg_left (solve_log hw hl.le hp0 H) hr'.le
  rw [← mul_assoc,he] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  exact hu.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hfac)

end Rank
end QuantumLatin
