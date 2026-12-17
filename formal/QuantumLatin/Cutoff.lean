module

public import QuantumLatin.CutoffArithmetic
public import QuantumLatin.CutoffProgression
public import QuantumLatin.Fields
public import QuantumLatin.Layers

/-!
# A short cutoff for pairs

This is the search-free argument using ordinary size 80. The field orders
3, 4, 5 and 9 are constructed in Lean. Only the filler uses the varying
four-square hypothesis. The final master has size at least 60.
-/

@[expose] public section

namespace QuantumLatin
namespace Cutoff

/-- The factor test at the square of a prime. -/
theorem square {R : Type} [Fintype R] {p : ℕ} (hp : p.Prime)
    (room : Fintype.card R < p ^ 2) : C R (p ^ 2) := by
  apply classical_of_factors (pow_pos hp.pos _)
  intro q hq h
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  subst q
  exact ⟨2, room, dvd_refl _⟩

theorem pair_three : C (Fin 2) 3 := classical_prime Nat.prime_three (by simp)

theorem pair_four : C (Fin 2) 4 := square Nat.prime_two (by simp)

theorem four_five : C (Fin 4) 5 := classical_prime (by decide : Nat.Prime 5) (by simp)

theorem four_nine : C (Fin 4) 9 := square Nat.prime_three (by simp)

/-- The zero weight at 80. -/
theorem zero : I (Fin 2) 80 0 :=
  (layers_full (by decide) (by decide) (by decide)
    pair_four pair_four four_five).incomplete (by decide)

/-- Delete one cell from the order 81 obtained from three layers. -/
theorem unit : I (Fin 2) 80 1 :=
  (layers_full (by decide) (by decide) (by decide)
    pair_three pair_three four_nine).delete (by decide)

/-- The weight 40 is the only use of an incomplete classical input. -/
theorem forty (middle : IC (Fin 2) 4 2) : I (Fin 2) 80 40 :=
  layers (by decide) (by decide) (by decide) (by simp) pair_four middle four_five

theorem filler {y : ℕ} (hy : 5 ≤ y) (Y : C (Fin 4) y) : M (Fin 2) (9 * y) :=
  layers_full (by decide) (by decide) hy pair_three pair_three Y

/-- This version only needs classical inputs in the ranges actually used. -/
theorem bounded
    (four : ∀ y : ℕ, 5 ≤ y → y ≤ 102 → y ≠ 6 → y ≠ 10 → y ≠ 22 → C (Fin 4) y)
    (master : ∀ k : ℕ, 60 ≤ k → C (Option (Fin 2)) k)
    (middle : IC (Fin 2) 4 2) :
    ∀ n : ℕ, 5639 ≤ n → M (Fin 2) n := by
  intro n hn
  obtain ⟨y, k, a, b, lo, hi, h6, h10, h22, hk, count, sum, eq⟩ := parameters hn
  have F := filler lo (four y lo hi h6 h10 h22)
  have forty' := forty middle
  rw [eq]
  refine M.weighted_list (by omega) (master k hk) [(40, a), (1, b)]
    ?_ ?_ ?_ (fun _ => zero) (.inr F)
  · simp [forty', unit]
  · simpa only [Weights.slots, Nat.add_zero] using count
  · simpa only [Weights.total, Nat.one_mul, Nat.add_zero] using sum

end Cutoff

/-- Every order from 5639 admits a maximal quantum Latin pair under the
classical hypotheses in the short cutoff argument. -/
theorem cutoff5639
    (four : ∀ y : ℕ, 5 ≤ y → y ≠ 6 → y ≠ 10 → y ≠ 22 → C (Fin 4) y)
    (master : ∀ k : ℕ, 11 ≤ k → C (Option (Fin 2)) k)
    (middle : IC (Fin 2) 4 2) :
    ∀ n : ℕ, 5639 ≤ n → M (Fin 2) n :=
  Cutoff.bounded (fun y lo _ => four y lo)
    (fun k hk => master k (by omega)) middle

end QuantumLatin
