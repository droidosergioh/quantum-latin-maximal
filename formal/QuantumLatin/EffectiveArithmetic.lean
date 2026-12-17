module

public import QuantumLatin.EffectiveAvoid
import Mathlib.Tactic.Ring

/-!
# Two applications of affine avoidance

A single CRT calculation supplies the starting points for both progressions.
Imposing a residue modulo twice the divisor fixes the parity of the quotient.
All arithmetic, including extraction of the final quotient, is in ℕ.
-/

@[expose] public section

namespace QuantumLatin.Effective

variable {z L A B m D n : ℕ}

/-- Arrange that `w + e` is an odd multiple of `B`, with `w` in a specified
class modulo `A`. We use `e = 1` for consecutive orders and `e = 0` for the
target remainder. -/
private theorem odd_seed (hA : 0 < A) (hB : 0 < B) (co : A.Coprime (B * 2))
    (n : ℕ) {e : ℕ} (he : e ≤ B) :
    ∃ w v : ℕ, w < A * (B * 2) ∧ w ≡ n [MOD A] ∧ w + e = B * v ∧ ¬ 2 ∣ v := by
  let w := Nat.chineseRemainder co n (B - e)
  have hw : w.val < A * (B * 2) :=
    Nat.chineseRemainder_lt_mul co n (B - e) hA.ne' (Nat.mul_pos hB (by decide)).ne'
  have hc : w.val + e ≡ B [MOD B * 2] := by
    simpa only [Nat.sub_add_cancel he] using w.property.2.add_right e
  obtain ⟨v, hv⟩ := (hc.dvd_iff (Nat.dvd_mul_right B 2)).mpr (dvd_refl B)
  refine ⟨w.val, v, hw, w.property.1, hv, ?_⟩
  have hv1 : v ≡ 1 [MOD 2] := by
    apply Nat.ModEq.mul_left_cancel' hB.ne'
    rw [← hv, Nat.mul_one]
    exact hc
  exact fun h => (by decide : ¬ 2 ∣ 1) ((hv1.dvd_iff (dvd_refl 2)).mp h)

private theorem shift_odd {a : ℕ} (ha : ¬ 2 ∣ a) (B s : ℕ) : ¬ 2 ∣ a + 2 * B * s :=
  fun h => ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 B) s)).mpr h)

private theorem shift_ge {s : ℕ} (hB : 0 < B) (hs : 1 ≤ s) (a : ℕ) :
    2 ≤ a + 2 * B * s :=
  (Nat.le_mul_of_pos_right 2 hB).trans
    ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_left _ _))

private theorem shift_lt {a s : ℕ} (ha : a < 2 * B) (hs : s < 2 * L) :
    a + 2 * B * s < 4 * B * L := by
  calc
    _ < 2 * B + 2 * B * s := Nat.add_lt_add_right ha _
    _ = 2 * B * (s + 1) := by ring
    _ ≤ 2 * B * (2 * L) := Nat.mul_le_mul_left _ hs
    _ = 4 * B * L := by ring

/-- Starting from `A` rough and `B` even with no small odd prime factors,
obtain rough factors of two consecutive orders. -/
theorem consecutive (hz : 2 ≤ z) (hL : 1 ≤ L) (avoid : Avoid z L)
    (hA : 0 < A) (hB : 0 < B) (rA : Rough z A) (rB : OddRough z B)
    (evenB : 2 ∣ B) (co : A.Coprime B) :
    ∃ t v : ℕ, 2 ≤ t ∧ 2 ≤ v ∧ Rough z t ∧ Rough z v ∧
      A * t + 1 = B * v ∧ A * t + 1 ≤ 4 * A * B * L := by
  obtain ⟨w, v₀, hw, hw0, hwv, hv₀⟩ :=
    odd_seed hA hB (co.mul_right (rA.coprime_two hz)) 0 (e := 1) hB
  obtain ⟨t₀, ht₀⟩ := Nat.modEq_zero_iff_dvd.mp hw0
  rw [ht₀] at hw hwv
  have hbase : t₀ < 2 * B := by
    rw [Nat.mul_comm 2 B]
    exact Nat.lt_of_mul_lt_mul_left hw
  obtain ⟨s, hs, hs', good⟩ := avoid.affine ((OddRough.two z).mul rB)
    ((OddRough.two z).mul rA.oddRough) t₀ v₀ 0 0
  let t := t₀ + 2 * B * s
  let v := v₀ + 2 * A * s
  have heq : A * t + 1 = B * v := by
    calc
      _ = (A * t₀ + 1) + B * (2 * A * s) := by dsimp [t]; ring
      _ = B * v := by rw [hwv, ← Nat.mul_add]
  have het : 2 ∣ A * t + 1 := heq ▸ dvd_mul_of_dvd_left evenB v
  have ht2 : ¬ 2 ∣ t := by
    intro ht
    have h : 2 ∣ A * t := dvd_mul_of_dvd_right ht A
    omega
  have rt : OddRough z t := fun p hp hp3 hpz h =>
    (good p hp hp3 hpz).1 (Nat.modEq_zero_iff_dvd.mpr h)
  have rv : OddRough z v := fun p hp hp3 hpz h =>
    (good p hp hp3 hpz).2 (Nat.modEq_zero_iff_dvd.mpr h)
  refine ⟨t, v, shift_ge hB (hL.trans hs) t₀, shift_ge hA (hL.trans hs) v₀,
    rt.rough ht2, rv.rough (shift_odd hv₀ A s), heq, ?_⟩
  calc
    A * t + 1 ≤ A * (4 * B * L) := Nat.mul_lt_mul_of_pos_left (shift_lt hbase hs') hA
    _ = 4 * A * B * L := by ring

/-- If a prime divides the quotient, the remainder must be congruent to
`n` modulo that prime. The parity condition rules out the prime two. -/
private theorem quotient_rough {h k : ℕ} (heq : n = m * k + h)
    (par : 2 ∣ h ↔ ¬ 2 ∣ n)
    (good : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z → ¬ h ≡ n [MOD p]) :
    Rough z k := by
  intro p hp hpz hpk
  have he : h ≡ n [MOD p] := by
    rw [heq]
    exact Nat.right_modEq_add_iff.mpr (dvd_mul_of_dvd_right hpk m)
  rcases Nat.eq_or_lt_of_le hp.two_le with rfl | hp3
  · exact iff_not_self ((he.dvd_iff (dvd_refl 2)).symm.trans par)
  · exact good p hp hp3 hpz he

/-- Select the filler `D * y` in the class of `n` modulo `m`. The two
forbidden congruences test `p ∣ y` and `D * y ≡ n [MOD p]`, respectively. -/
theorem remainder (hz : 2 ≤ z) (hL : 1 ≤ L) (avoid : Avoid z L)
    (hm : 0 < m) (hD : 0 < D) (rm : Rough z m) (rD : OddRough z D)
    (co : m.Coprime D) (n : ℕ) :
    ∃ y : ℕ, 2 ≤ y ∧ y < 4 * m * L ∧ Rough z y ∧ D * y ≡ n [MOD m] ∧
      ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z → ¬ D * y ≡ n [MOD p] := by
  obtain ⟨w, y₀, hw, hmod, hwy, hy₀⟩ :=
    odd_seed hm hD (co.mul_right (rm.coprime_two hz)) n (Nat.zero_le D)
  rw [Nat.add_zero] at hwy
  rw [hwy] at hw hmod
  have hbase : y₀ < 2 * m := by
    have h : m * (D * 2) = D * (2 * m) := by ring
    rw [h] at hw
    exact Nat.lt_of_mul_lt_mul_left hw
  obtain ⟨s, hs, hs', good⟩ := avoid.affine ((OddRough.two z).mul rm.oddRough)
    ((OddRough.two z).mul (rD.mul rm.oddRough)) y₀ (D * y₀) 0 n
  let y := y₀ + 2 * m * s
  have ry : OddRough z y := fun p hp hp3 hpz h =>
    (good p hp hp3 hpz).1 (Nat.modEq_zero_iff_dvd.mpr h)
  refine ⟨y, shift_ge hm (hL.trans hs) y₀, shift_lt hbase hs',
    ry.rough (shift_odd hy₀ m s), ?_, ?_⟩
  · rw [show D * y = D * y₀ + m * (2 * D * s) by dsimp [y]; ring,
      Nat.add_modulus_mul_modEq_iff]
    exact hmod
  · intro p hp hp3 hpz
    rw [show D * y = D * y₀ + 2 * (D * m) * s by dsimp [y]; ring]
    exact (good p hp hp3 hpz).2

/-- The order bound ensures that the quotient is large enough for the
adjacent-order rule. The proof of `D * y ≤ k` uses non-strict inequalities. -/
theorem decompose (hz : 2 ≤ z) (hL : 1 ≤ L) (avoid : Avoid z L)
    (hm : 0 < m) (hD : 0 < D) (rm : Rough z m) (rD : OddRough z D)
    (co : m.Coprime D) (par : 2 ∣ D ↔ ¬ 2 ∣ n)
    (hn : (m + 1) * (D * (4 * m * L)) ≤ n) :
    ∃ y k : ℕ, 2 ≤ y ∧ Rough z y ∧ Rough z k ∧ n = m * k + D * y ∧ D * y ≤ k := by
  obtain ⟨y, hy, hy', ry, hmod, good⟩ := remainder hz hL avoid hm hD rm rD co n
  have bound : m * (D * y) + D * y ≤ n := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hy'.le)).trans hn
  obtain ⟨k, hk⟩ := hmod.dvd'
  have heq : n = m * k + D * y := Nat.eq_add_of_sub_eq ((Nat.le_add_left _ _).trans bound) hk
  have hpar : 2 ∣ D * y ↔ ¬ 2 ∣ n := by
    rw [Nat.prime_two.dvd_mul, or_iff_left (ry 2 Nat.prime_two hz)]
    exact par
  refine ⟨y, k, hy, ry, quotient_rough heq hpar good, heq, ?_⟩
  rw [heq] at bound
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right bound) hm

end QuantumLatin.Effective
