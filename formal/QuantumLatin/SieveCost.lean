module

public import QuantumLatin.SieveBlock
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multiplicative costs of one sieve block

We keep separate the propagated error from the smaller primes
and the tail from stopping the recursion at a prescribed depth.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

open Real

variable {R : ℕ → Finset ℕ} {S : Finset ℕ} {p : ℕ} {c : ℝ}

/-- The product dominating the absolute coefficients with a cost c
for each newly imposed congruence. -/
def cost (R : ℕ → Finset ℕ) (c : ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 + c * weight R p)

lemma cost_ge_one (R : ℕ → Finset ℕ) (hc : 0 ≤ c) (S : Finset ℕ) :
    1 ≤ cost R c S := by
  apply one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (mul_nonneg hc (weight_nonneg _ _))

private lemma first_factor {x w : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/5) (hw : w ≤ 2*x) :
    1 + 1*w ≤ exp (9/2*x)*(1-w) := by
  have ht := sum_le_exp_of_nonneg (by positivity : 0 ≤ (9:ℝ)/2*x) 4
  norm_num [sum_range_succ, Nat.factorial] at ht
  have hcube := pow_le_pow_left₀ hx h 3
  have ha := mul_nonneg hx (by linarith : 0 ≤ 1/2 - 243/8*x^3)
  have hb := mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 9/8 - 81/16*x)
  exact le_trans (by linarith) (mul_le_mul ht
    (by linarith : 1-2*x ≤ 1-w) (by linarith) (exp_pos _).le)

private lemma fourth_factor {x w : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/5) (hw : w ≤ 2*x) :
    1 + 4*w ≤ exp (10*x)*(1-w) := by
  have ht := sum_le_exp_of_nonneg (by positivity : 0 ≤ (10:ℝ)*x) 3
  norm_num [sum_range_succ, Nat.factorial] at ht
  have ha := mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 30 - 100*x)
  exact le_trans (by linarith) (mul_le_mul ht
    (by linarith : 1-2*x ≤ 1-w) (by linarith) (exp_pos _).le)

private lemma exp_six : exp 6 ≤ 405 := by
  have h : exp 1 ≤ 2.719 := by linarith [exp_one_lt_d9]
  have h6 := pow_le_pow_left₀ (exp_pos _).le h 6
  rw [← exp_natCast_mul] at h6
  norm_num at h6
  linarith

private lemma exp_large : exp (40/3) ≤ 620000 := by
  have h : exp 1 ≤ 2.7183 := by linarith [exp_one_lt_d9]
  have h40 := pow_le_pow_left₀ (exp_pos _).le h 40
  rw [← exp_natCast_mul] at h40
  by_contra! hbad
  have hb := pow_lt_pow_left₀ hbad (by norm_num) (by decide : (3:ℕ) ≠ 0)
  rw [← exp_natCast_mul] at hb
  norm_num at h40 hb
  linarith

private lemma upper_weight (hp : Valid R p) :
    weight R p ≤ 2 * (1/(p:ℝ)) := by
  have hcard : ((R p).card:ℝ) ≤ 2 := by exact_mod_cast hp.2.2.1
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hcard (by positivity)

private lemma cost_exp {z : ℕ} (hz : 1 < z)
    (h : ∀ p ∈ S, Valid R p ∧ z.sqrt < p ∧ p ≤ z) (lo : ∀ p ∈ S, 5 ≤ p)
    (hc : 0 ≤ c) {b M : ℝ} (hb : 0 ≤ b) (hM : exp (b*(4/3)) ≤ M)
    (factor : ∀ {x w : ℝ}, 0 ≤ x → x ≤ 1/5 → w ≤ 2*x → 1 + c*w ≤ exp (b*x)*(1-w)) :
    cost R c S ≤ M * density R S := by
  have hs := reciprocal hz (S := S) (fun p hp => ⟨(h p hp).1.1,(h p hp).2⟩) lo
  calc
    _ ≤ ∏ p ∈ S, exp (b*(1/(p:ℝ))) * (1-weight R p) := by
      apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (mul_nonneg hc (weight_nonneg _ _)))
      intro p hp
      have h5 : (5:ℝ) ≤ p := by exact_mod_cast lo p hp
      apply factor (by positivity) _ (upper_weight (h p hp).1)
      exact one_div_le_one_div_of_le (by norm_num) h5
    _ ≤ _ := by
      rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_right
        ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hb)).trans hM)
        (density_pos (fun p hp => (h p hp).1)).le

private lemma cost_small (h : ∀ p ∈ S, Valid R p) (hS : S.card ≤ 3) (hc : 0 ≤ c) :
    cost R c S ≤ (3+2*c)^3 * density R S := by
  calc
    _ ≤ ∏ p ∈ S, (3+2*c) * (1-weight R p) := by
      apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (mul_nonneg hc (weight_nonneg _ _)))
      intro p hp
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast (h p hp).2.1
      have hw := (upper_weight (h p hp)).trans
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) h3) (by norm_num))
      nlinarith
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hS) (density_pos h).le

theorem two_costs {z : ℕ} (hz : 1 < z)
    (h : ∀ p ∈ S, Valid R p ∧ z.sqrt < p ∧ p ≤ z) :
    cost R 1 S ≤ 405 * density R S ∧ cost R 4 S ≤ 620000 * density R S := by
  by_cases hx : 9 ≤ z
  · have lo : ∀ p ∈ S, 5 ≤ p := by
      intro p hp
      have := (h p hp).2.1
      have h3 : 3 ≤ z.sqrt := Nat.le_sqrt.mpr hx
      have ho := (h p hp).1.1.eq_two_or_odd
      omega
    constructor
    · exact cost_exp hz h lo (by norm_num) (b := 9/2) (by norm_num)
        (by convert exp_six using 2; norm_num) first_factor
    · exact cost_exp hz h lo (by norm_num) (b := 10) (by norm_num)
        (by convert exp_large using 2; norm_num) fourth_factor
  · have hs : S ⊆ {3,5,7} := by
      intro p hp
      have := (h p hp).2.2
      have hp3 := (h p hp).1.2.1
      have ho := (h p hp).1.1.eq_two_or_odd
      simp only [mem_insert, mem_singleton]
      omega
    have hc : S.card ≤ 3 := (card_le_card hs).trans (by decide)
    have hv : ∀ p ∈ S, Valid R p := fun p hp => (h p hp).1
    have hd := density_pos hv
    constructor
    · exact (cost_small hv hc (show (0:ℝ) ≤ 1 by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hd.le)
    · exact (cost_small hv hc (show (0:ℝ) ≤ 4 by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hd.le)

end QuantumLatin.Brun
