module

public import QuantumLatin.EffectiveHilbert
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real exponents and the inverse growth bound

This optional specialization accounts for rounding the length up to a
natural number and the family size down to a natural number. Its only
assumption about the distribution of residues is still `Avoid`.
-/

@[expose] public section

namespace QuantumLatin.Effective

variable {r z n r₀ : ℕ} {α : ℝ}

/-- The ceiling costs at most a factor of eight in the threshold. -/
theorem ceil_threshold (hz : 1 ≤ z) (hα : 0 ≤ α) :
    ((2 ^ 20 * z ^ 10 * ⌈(z : ℝ) ^ α⌉₊ ^ 3 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 23 * (z : ℝ) ^ (10 + 3 * α) := by
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := zero_lt_one.trans_le hz1
  have hx : 1 ≤ (z : ℝ) ^ α := Real.one_le_rpow hz1 hα
  have hL : (⌈(z : ℝ) ^ α⌉₊ : ℝ) ≤ 2 * (z : ℝ) ^ α := by
    calc
      _ ≤ (z : ℝ) ^ α + 1 := (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le
      _ ≤ _ := by rw [two_mul]; exact add_le_add_right hx _
  have hpow : (z : ℝ) ^ (10 + 3 * α) = (z : ℝ) ^ 10 * ((z : ℝ) ^ α) ^ 3 := by
    rw [Real.rpow_add hz0, mul_comm 3 α]
    exact congrArg₂ (· * ·) (by simp)
      (by simpa using Real.rpow_mul_natCast hz0.le α 3)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ 20 * (z : ℝ) ^ 10 * (2 * (z : ℝ) ^ α) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _) (by positivity)
    _ = (2 : ℝ) ^ 23 * (z : ℝ) ^ (10 + 3 * α) := by rw [hpow]; ring

/-- Real-power version for `L = ⌈z^α⌉₊` and any nonnegative exponent. -/
theorem of_ceil (hr : 2 ≤ r) (hz : 2 * r ≤ z) (hα : 0 ≤ α)
    (avoid : Avoid z ⌈(z : ℝ) ^ α⌉₊)
    (hn : (2 : ℝ) ^ 23 * (z : ℝ) ^ (10 + 3 * α) ≤ n) : M (Fin r) n := by
  have hz1 : 1 ≤ z := by omega
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hL := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hz0 α)
  apply of_avoid hr hz hL avoid
  exact Nat.cast_le.mp ((ceil_threshold hz1 hα).trans hn)

/-- If avoidance is available from family size `r₀` onward, this explicit
order threshold suffices for the inverse power law. In particular, the
lower bound on the rounded family size holds throughout that range. -/
theorem uniform (hr₀ : 2 ≤ r₀) (hα : 0 ≤ α)
    (avoid : ∀ r : ℕ, r₀ ≤ r → Avoid (2 * r + 1) ⌈((2 * r + 1 : ℕ) : ℝ) ^ α⌉₊)
    (hn : (2 : ℝ) ^ 23 * (3 * (r₀ : ℝ)) ^ (10 + 3 * α) ≤ n) :
    let x : ℝ := ((n : ℝ) / 2 ^ 23) ^ (10 + 3 * α)⁻¹
    let r := ⌊x / 3⌋₊
    r₀ ≤ r ∧ x / 6 ≤ (r : ℝ) ∧ M (Fin r) n := by
  intro x r
  have hb : 0 < 10 + 3 * α := by positivity
  have hc : (0 : ℝ) < 2 ^ 23 := by positivity
  have hn0 : (0 : ℝ) ≤ n / 2 ^ 23 := by positivity
  have hxr : 3 * (r₀ : ℝ) ≤ x :=
    (Real.le_rpow_inv_iff_of_pos (by positivity) hn0 hb).mpr ((le_div_iff₀' hc).mpr hn)
  have hr : r₀ ≤ r := Nat.le_floor ((le_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr hxr)
  have hr2 : 2 ≤ r := hr₀.trans hr
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hfloor : (r : ℝ) ≤ x / 3 := Nat.floor_le (by positivity)
  have hceil : x / 3 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz : ((2 * r + 1 : ℕ) : ℝ) ≤ x := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hfloor, hr2']
  refine ⟨hr, by linarith only [hceil, hr2'], of_ceil hr2 (Nat.le_succ _) hα (avoid r hr) ?_⟩
  exact (le_div_iff₀' hc).mp ((Real.le_rpow_inv_iff_of_pos (by positivity) hn0 hb).mp hz)

/-- At `α = 64/15`, the order exponent is `114/5`. This yields the
`5/114` lower growth exponent for families in complex Hilbert space. -/
theorem uniform_hilbert (hr₀ : 2 ≤ r₀)
    (avoid : ∀ r : ℕ, r₀ ≤ r →
      Avoid (2 * r + 1) ⌈((2 * r + 1 : ℕ) : ℝ) ^ (64 / 15 : ℝ)⌉₊)
    (hn : (2 : ℝ) ^ 23 * (3 * (r₀ : ℝ)) ^ (114 / 5 : ℝ) ≤ n) :
    let x : ℝ := ((n : ℝ) / 2 ^ 23) ^ (5 / 114 : ℝ)
    let r := ⌊x / 3⌋₊
    r₀ ≤ r ∧ x / 6 ≤ (r : ℝ) ∧
      ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v := by
  have exp : (10 : ℝ) + 3 * (64 / 15) = 114 / 5 := by norm_num
  have inv : ((114 / 5 : ℝ))⁻¹ = 5 / 114 := by norm_num
  have h := uniform hr₀ (by norm_num : (0 : ℝ) ≤ 64 / 15) avoid (n := n) (by rwa [exp])
  rw [exp, inv] at h
  obtain ⟨hr, hx, ⟨Q⟩⟩ := h
  exact ⟨hr, hx, Q.state, Q.as_family⟩

end QuantumLatin.Effective
