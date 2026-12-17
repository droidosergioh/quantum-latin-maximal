module

public import QuantumLatin.SieveFinite
public import QuantumLatin.EffectiveGrowth
public import QuantumLatin.RankMaximum

/-!
# An unconditional effective bound for maximal quantum Latin squares

The bound depends only on the family size. All constants, including
the order from which the inverse lower bound applies, are explicit.
-/

@[expose] public section

namespace QuantumLatin

theorem effective_bound {r n : ℕ} (hr : 2 ≤ r)
    (hn : 2^20 * (2*r)^100 ≤ n) : M (Fin r) n := by
  apply Effective.of_avoid hr (le_refl (2*r))
    (show 1 ≤ (2*r)^30 from Nat.pow_pos (by omega)) (Brun.avoid (by omega))
  rw [Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]
  exact hn

theorem effective_hilbert {r n : ℕ} (hr : 2 ≤ r)
    (hn : 2^20 * (2*r)^100 ≤ n) :
    ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v := by
  obtain ⟨Q⟩ := effective_bound hr hn
  exact ⟨Q.state, Q.as_family⟩

/-- In particular the maximum is at least a constant times n^(1/100). -/
theorem effective_lower {n : ℕ} (hn : 2^220 ≤ n) :
    let x := ((n : ℝ) / 2^20) ^ ((100:ℝ)⁻¹)
    x / 4 ≤ (Rank.qmax n : ℝ) := by
  intro x
  have hn0 : (0 : ℝ) ≤ n / 2^20 := by positivity
  have hc : (0 : ℝ) < 2 ^ 20 := by positivity
  have ha : (0 : ℝ) < 100 := by norm_num
  have h4 : 4 ≤ x := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) hn0 ha).mpr
    apply (le_div_iff₀' hc).mpr
    have H : (2 : ℝ)^220 ≤ n := by exact_mod_cast hn
    rw [show (100:ℝ) = ((100:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num at H ⊢
    exact H
  let r := ⌊x / 2⌋₊
  have hr : 2 ≤ r := Nat.le_floor (by push_cast; linarith)
  have hlo : (r:ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
  have hhi : x / 2 < (r:ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : ((2*r : ℕ):ℝ) ≤ x := by push_cast; linarith
  have h := (le_div_iff₀' hc).mp ((Real.le_rpow_inv_iff_of_pos (by positivity) hn0 ha).mp hs)
  rw [show (100:ℝ) = ((100:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hM := effective_bound (n := n) hr (by exact_mod_cast h)
  have hb : r ≤ Rank.qmax n := (Rank.qmax_greatest (n := n)
    ((by decide : 2 ≤ 2^220).trans hn)).2 hM
  have : (r : ℝ) ≤ Rank.qmax n := by exact_mod_cast hb
  linarith

end QuantumLatin
