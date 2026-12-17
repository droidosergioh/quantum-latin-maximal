module

public import Mathlib.Data.Nat.ModEq

/-!
# Arithmetic for the short cutoff

Nine is its own inverse modulo 80. The three exceptional orders move
from the interval [5,84] to 86, 90 and 102. No search is needed.
-/

@[expose] public section

namespace QuantumLatin.Cutoff

/-- Select an admissible order for the four classical squares. -/
theorem residue (n : ℕ) :
    ∃ y : ℕ, 5 ≤ y ∧ y ≤ 102 ∧ y ≠ 6 ∧ y ≠ 10 ∧ y ≠ 22 ∧ 9 * y ≡ n [MOD 80] := by
  let r := 9 * n % 80
  let y := if r < 5 then r + 80 else r
  have hr : r < 80 := Nat.mod_lt _ (by decide)
  have hy : 5 ≤ y ∧ y ≤ 84 := by unfold y; split <;> omega
  have hres : r ≡ 9 * n [MOD 80] := Nat.mod_modEq _ _
  have hmod : y ≡ 9 * n [MOD 80] := by
    unfold y
    split
    · exact Nat.add_modulus_modEq_iff.mpr hres
    · exact hres
  have inv : 9 * 9 ≡ 1 [MOD 80] := by decide
  have choose (w : ℕ) (hw : w ≡ 9 * n [MOD 80]) : 9 * w ≡ n [MOD 80] := by
    refine (hw.mul_left 9).trans ?_
    rw [← Nat.mul_assoc]
    simpa only [one_mul] using inv.mul_right n
  by_cases bad : y = 6 ∨ y = 10 ∨ y = 22
  · refine ⟨y + 80, ?_, ?_, ?_, ?_, ?_, choose _ (Nat.add_modulus_modEq_iff.mpr hmod)⟩ <;> omega
  · exact ⟨y, hy.1, by omega, by omega, by omega, by omega, choose _ hmod⟩

/-- Split the filler into forties and units. The last possible quotient
is 22, in which case the remainder is at most 38. -/
theorem split_filler {h : ℕ} (bound : h ≤ 918) :
    ∃ a b : ℕ, a + b ≤ 60 ∧ b < 40 ∧ 40 * a + b = h := by
  exact ⟨h / 40, h % 40, by omega, by omega, by omega⟩

/-- The order, the master size, and the multiplicities of the two positive weights.
A multiplicity may vanish. -/
theorem parameters {n : ℕ} (hn : 5639 ≤ n) :
    ∃ y k a b : ℕ, 5 ≤ y ∧ y ≤ 102 ∧ y ≠ 6 ∧ y ≠ 10 ∧ y ≠ 22 ∧
      60 ≤ k ∧ a + b ≤ k ∧ 40 * a + b = 9 * y ∧ n = 80 * k + 9 * y := by
  obtain ⟨y, lo, hi, h6, h10, h22, modEq⟩ := residue n
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 9 * y ≤ n)).mp modEq
  obtain ⟨a, b, count, _, sum⟩ := split_filler (by omega : 9 * y ≤ 918)
  exact ⟨y, k, a, b, lo, hi, h6, h10, h22, by omega, by omega, sum, by omega⟩

end QuantumLatin.Cutoff
