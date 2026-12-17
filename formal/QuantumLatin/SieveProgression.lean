module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Counting consecutive integers in a fixed class

These lemmas will also be used for classes specified by several
simultaneous congruences, combined by the Chinese remainder theorem.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

/-- The expected number of integers in [0,X) in one class modulo d. -/
def length (X d : ℕ) : ℝ := (X : ℝ) / d

lemma length_nonneg (X d : ℕ) : 0 ≤ length X d := by
  unfold length
  positivity

lemma length_mul (X d p : ℕ) : length X (d*p) = length X d / p := by
  simp only [length, Nat.cast_mul, div_div]

lemma progression {d : ℕ} (hd : 0 < d) (X a : ℕ) :
    |(∑ t ∈ range X, if t ≡ a [MOD d] then (1 : ℝ) else 0) - length X d| ≤ 1 := by
  let T := (range X).filter (fun t => t ≡ a [MOD d])
  have lower : (range (X / d)).card ≤ T.card := by
    refine card_le_card_of_injOn (fun i => a % d + d*i) ?_ ?_
    · intro i hi
      have hi' := mem_range.mp hi
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, ?_⟩
      · calc
          a % d + d * i < d * (i+1) := by
            rw [Nat.mul_succ, Nat.add_comm]
            exact Nat.add_lt_add_left (Nat.mod_lt _ hd) _
          _ ≤ d * (X / d) := Nat.mul_le_mul_left _ hi'
          _ ≤ X := Nat.mul_div_le X d
      · simp only [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    · intro i _ j _ heq
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel heq)
  have upper : T.card ≤ (range (X / d + 1)).card := by
    refine card_le_card_of_injOn (fun t => t / d) ?_ ?_
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp ht).1).le))
    · intro t ht u hu heq
      change t / d = u / d at heq
      have he : t % d = u % d :=
        (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
      calc
        t = t % d + d * (t / d) := (Nat.mod_add_div _ _).symm
        _ = u % d + d * (u / d) := by rw [he, heq]
        _ = u := Nat.mod_add_div _ _
  rw [card_range] at lower upper
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have l : ((X / d : ℕ) : ℝ) ≤ length X d := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self X d
  have u : length X d < ((X / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hd').mpr
    exact_mod_cast (show X < (X / d + 1) * d by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ X hd)
  have lo : ((X / d : ℕ) : ℝ) ≤ T.card := by exact_mod_cast lower
  have hi : (T.card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by exact_mod_cast upper
  rw [sum_boole]
  change |(T.card : ℝ) - length X d| ≤ 1
  apply abs_le.mpr
  constructor <;> linarith

end QuantumLatin.Brun
