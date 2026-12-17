module

public import QuantumLatin.SieveError

/-!
# Depth and initial estimates for the finite sieve

All lengths in the statements below are effective integer powers.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

variable {R : ℕ → Finset ℕ} {S : Finset ℕ} {z : ℕ}

/-- Tolerance for the different levels of the induction. -/
def tolerance (t : ℕ) : ℝ := (99/100)*((2:ℝ)^(10*t))⁻¹

/-- Required exponent of the length at level t. -/
def exponent (t : ℕ) : ℕ := 10*t+30

/-- Depth used for the block between the square root and the current bound. -/
def depth (t : ℕ) : ℕ := 5*t+10

lemma tolerance_pos (t : ℕ) : 0 < tolerance t := by
  unfold tolerance
  positivity

lemma block_budget (hz : 1 < z) (h : ∀ p ∈ S, Valid R p ∧ z.sqrt < p ∧ p ≤ z) (t : ℕ) :
    budget R S (tolerance (t+1)) (depth t) ≤ density R S * tolerance t := by
  obtain ⟨hb,hc⟩ := two_costs hz h
  have b := mul_le_mul_of_nonneg_left hb (tolerance_pos (t+1)).le
  have c := mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (4:ℝ)⁻¹ ^ depth t)
  refine (add_le_add b c).trans ?_
  have eq : (4:ℝ)⁻¹ ^ depth t = ((2:ℝ)^(10*t+20))⁻¹ := by
    rw [inv_pow, show (4:ℝ) = 2^2 by norm_num, ← pow_mul,
      show 2 * depth t = 10*t+20 from by unfold depth; omega]
  rw [eq]
  unfold tolerance
  rw [show 10*(t+1)=10*t+10 from by omega,
      pow_add _ _ 10, pow_add _ _ 20, mul_inv, mul_inv]
  have hv := density_pos (fun p hp => (h p hp).1)
  have he : 0 ≤ ((2:ℝ)^(10*t))⁻¹ * density R S := by positivity
  linarith

lemma depth_allocation (z t : ℕ) :
    z ^ depth t * z.sqrt ^ exponent (t+1) ≤ z ^ exponent t := by
  have he : exponent (t+1) = 2 * (5*t + 20) := by unfold exponent; omega
  rw [he, pow_mul]
  have hx : z.sqrt ^ 2 ≤ z := Nat.sqrt_le' _
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
  rw [← pow_add, show depth t + (5*t+20) = exponent t from by unfold depth exponent; omega]

private lemma no_primes (R : ℕ → Finset ℕ) {d : ℕ} (X a : ℕ) (hd : 0 < d) :
    |discrepancy R X d a ∅| ≤ 1 := by
  simpa [discrepancy, count, density] using progression hd X a

private lemma small_set {d : ℕ} (X a : ℕ) (hd : 0 < d)
    (cop : ∀ p ∈ S, d.Coprime p)
    (h : ∀ p ∈ S, Valid R p ∧ p ≤ 3) :
    |discrepancy R X d a S| ≤ 3 ∧ (1:ℝ)/3 ≤ density R S := by
  by_cases hn : 3 ∈ S
  · have hs : S = {3} := by
      ext p
      simp only [mem_singleton]
      exact ⟨fun hp => le_antisymm (h p hp).2 (h p hp).1.2.1, fun e => e.symm ▸ hn⟩
    have hc := cop 3 hn
    have hp := (h 3 hn).1
    have card : ((R 3).card : ℝ) ≤ 2 := by exact_mod_cast hp.2.2.1
    rw [hs]
    constructor
    · change |discrepancy R X d a (insert 3 ∅)| ≤ 3
      rw [discrepancy_insert hp hc _ _ (notMem_empty _)]
      refine (abs_sub _ _).trans (le_trans (add_le_add (no_primes R X a hd)
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
          (fun b _ => no_primes R X _ (Nat.mul_pos hd hp.1.pos))))) ?_)
      rw [sum_const, nsmul_eq_mul]
      linarith
    · simp only [density, prod_singleton, weight, Nat.cast_ofNat]
      linarith
  · have hs : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      exact hn ((le_antisymm (h p hp).2 (h p hp).1.2.1) ▸ hp)
    rw [hs]
    exact ⟨(no_primes R X a hd).trans (by norm_num), by norm_num [density]⟩

lemma initial (hz : 1 < z) (h : ∀ p ∈ S, Valid R p ∧ p ≤ 3) (t : ℕ) :
    Accurate R S (z ^ exponent t) (tolerance t) := by
  intro X d a hd cop hx
  obtain ⟨hdisc, hden⟩ := small_set X a hd cop h
  have hnum : 10 * 2 ^ (10*t) ≤ z ^ exponent t := by
    calc
      _ ≤ 2 ^ 4 * 2 ^ (10*t) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ z ^ exponent t := by
        rw [← pow_add]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 4+(10*t) ≤ exponent t from by unfold exponent; omega)).trans
            (Nat.pow_le_pow_left hz _)
  have he : 10 * (2:ℝ) ^ (10*t) ≤ length X d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
    exact_mod_cast (show 10 * 2^(10*t) * d ≤ X by
      rw [Nat.mul_comm _ d]
      exact (Nat.mul_le_mul_left d hnum).trans hx)
  apply le_trans hdisc
  unfold tolerance
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h := mul_le_mul he hden (by norm_num) (length_nonneg X d)
  linarith [show 0 < (2:ℝ)^(10*t) by positivity]

end QuantumLatin.Brun
