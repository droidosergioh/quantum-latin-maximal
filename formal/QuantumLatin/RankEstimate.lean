module

public import QuantumLatin.Core
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Numerical estimates for the finite upper bound
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset

/-- Monotonicity of the arithmetic mean of the first powers in the
form needed here, with denominators cleared. -/
lemma power_average {q : ℝ} (hq : 1 ≤ q) {g l : ℕ} (h : g ≤ l) :
    (l : ℝ) * (q ^ g - 1) ≤ g * (q ^ l - 1) := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih =>
    have H := sum_le_card_nsmul (range g) (fun j => q ^ j) (q ^ l)
      (fun j hj => pow_le_pow_right₀ hq ((mem_range.mp hj).le.trans hl))
    rw [card_range, nsmul_eq_mul] at H
    have H' := mul_le_mul_of_nonneg_right H (sub_nonneg.mpr hq)
    rw [geom_sum_mul] at H'
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma choose_factor {l g N : ℕ} (hl : 1 ≤ l) (hg : g - 1 ≤ N) :
    (l : ℝ) * g.choose l ≤ (g : ℝ) * N.choose (l - 1) := by
  have H := Nat.choose_mul (n := g) hl
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.mul_comm] at H
  exact_mod_cast (H.le.trans (Nat.mul_le_mul_left g (Nat.choose_le_choose (l - 1) hg)))

/-- The factor on the right works in both ranges of the coordinate
dimension. Here `l = k - 1` and `N = ⌈C⌉ - 2`. -/
private lemma two_ranges {q b : ℝ} {g l N : ℕ} (hq : 1 ≤ q)
    (hl : 1 ≤ l) (hn : l - 1 ≤ N) (hg : g - 1 ≤ N)
    (hsmall : b ≤ q ^ g - 1)
    (hlarge : l ≤ g → b ≤ (g.choose l : ℝ) * (q ^ l - 1)) :
    (l : ℝ) * b ≤ (g : ℝ) * N.choose (l - 1) * (q ^ l - 1) := by
  have hpow : 0 ≤ q ^ l - 1 := sub_nonneg.mpr (one_le_pow₀ hq)
  rcases le_total l g with h|h
  · have H := mul_le_mul_of_nonneg_left (hlarge h) (Nat.cast_nonneg (α := ℝ) l)
    rw [← mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_right (choose_factor hl hg) hpow)
  have hc : (1 : ℝ) ≤ N.choose (l - 1) := by exact_mod_cast Nat.choose_pos hn
  have H := (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) l)).trans
    (power_average hq h)
  exact H.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg g) hc) hpow)

/-- Arithmetic conclusion from a coordinate with sufficiently large mass.
The strict inequality `b < n` gives the needed integer cutoff `g < ⌈C⌉`. -/
theorem finite_estimate {q b n C : ℝ} {k g : ℕ} (hq : 1 ≤ q)
    (hk : 2 ≤ k) (hc : (k : ℝ) ≤ C)
    (hb : 0 < b) (hbn : b < n) (hlo : n * g ≤ C * b)
    (hsmall : b ≤ q ^ g - 1)
    (hlarge : k - 1 ≤ g → b ≤ (g.choose (k - 1) : ℝ) * (q ^ (k - 1) - 1)) :
    n ≤ C / (k - 1 : ℝ) * ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) * (q ^ (k - 1) - 1) := by
  have hn := hb.trans hbn
  have hc' : 0 < C := lt_of_lt_of_le (by exact_mod_cast (show 0 < k by omega)) hc
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,sub_self] at hsmall
    exact hb.not_ge hsmall
  have hg' : g < ⌈C⌉₊ := by
    apply Nat.lt_ceil.mpr
    apply lt_of_mul_lt_mul_left _ hn.le
    rw [mul_comm n C]
    exact hlo.trans_lt (mul_lt_mul_of_pos_left hbn hc')
  have hk' : k ≤ ⌈C⌉₊ := by exact_mod_cast hc.trans (Nat.le_ceil C)
  have ht := two_ranges hq (show 1 ≤ k - 1 by omega)
    (show k - 1 - 1 ≤ ⌈C⌉₊ - 2 by omega) (by omega : g - 1 ≤ ⌈C⌉₊ - 2) hsmall hlarge
  rw [Nat.cast_pred (show 0 < k by omega), show k - 1 - 1 = k - 2 by omega] at ht
  have hkp : 0 < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < k from hk))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hkp]
  apply (mul_le_mul_iff_left₀ (show 0 < (g : ℝ) by exact_mod_cast hg)).mp
  linarith only [mul_le_mul_of_nonneg_left ht hc'.le, mul_le_mul_of_nonneg_left hlo hkp.le]

/-- Convert the two global budgets to the mass-to-dimension comparison. -/
theorem totals {n m r k p B G : ℝ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hk : 1 < k) (hp : 2 ≤ p) (hpr : p * r = m) (hpk : p < k + 1)
    (hB : n * m * (r * (k + 1)) ≤ n * m * m + (k - 1) * B)
    (hG : G + k * (r * m) ≤ k * (m * m)) :
    let α := (k + 1 - p) / (k - 1)
    let C := k * (p - 1) / α
    k ≤ C ∧ 0 < B ∧ n * G ≤ C * B := by
  intro α C
  have hk' : 0 < k - 1 := sub_pos.mpr hk
  have ha : 0 < α := div_pos (sub_pos.mpr hpk) hk'
  have ha' : α ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
  have hc : k ≤ C := (le_div_iff₀ ha).mpr
    (mul_le_mul_of_nonneg_left (ha'.trans (by linarith)) (by linarith))
  have hk0 : 0 < k := by linarith
  have hl : α * (r * n * m) ≤ B := by
    apply (mul_le_mul_iff_left₀ hk').mp
    rw [mul_right_comm α, show α * (k - 1) = k + 1 - p from div_mul_cancel₀ _ hk'.ne']
    linarith only [hB, congrArg (fun z => z * (n * m)) hpr]
  have hu : G ≤ k * (p - 1) * (r * m) := by
    linarith only [hG, congrArg (fun z => z * (k * m)) hpr]
  refine ⟨hc, lt_of_lt_of_le (by positivity) hl, ?_⟩
  calc
    _ ≤ n * (k * (p - 1) * (r * m)) := mul_le_mul_of_nonneg_left hu hn.le
    _ = C * (α * (r * n * m)) := by
      rw [← mul_assoc C, show C * α = k * (p - 1) from div_mul_cancel₀ _ ha.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (hk0.le.trans hc)

/-- A positive-mass coordinate can be chosen even when some of the
other coordinates have dimension increment zero. -/
theorem pick_coordinate {I : Type} [Fintype I] (b : I → ℝ) (g : I → ℕ)
    (hb : ∀ i, 0 ≤ b i) {n C : ℝ} (hn : 0 ≤ n) (hpos : 0 < ∑ i, b i)
    (ht : n * (∑ i, (g i : ℝ)) ≤ C * (∑ i, b i)) :
    ∃ i, 0 < b i ∧ n * (g i : ℝ) ≤ C * b i := by
  by_contra! h
  obtain ⟨j,hj,hz⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hle (i : I) (_ : i ∈ univ) : C * b i ≤ n * (g i : ℝ) := by
    rcases (hb i).eq_or_lt with he|hp
    · rw [← he,mul_zero]
      exact mul_nonneg hn (Nat.cast_nonneg _)
    exact (h i hp).le
  have H := sum_lt_sum hle ⟨j,hj,h j (lt_of_le_of_ne (hb j) (Ne.symm hz))⟩
  rw [← mul_sum, ← mul_sum] at H
  exact H.not_ge ht

end QuantumLatin.Rank
