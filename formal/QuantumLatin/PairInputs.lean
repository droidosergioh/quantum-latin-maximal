module

public import QuantumLatin.PairSeries
public import QuantumLatin.BaseTen
public import QuantumLatin.BaseTables
public import QuantumLatin.BaseFifteen
public import QuantumLatin.BaseRosin
public import QuantumLatin.BaseVector
public import QuantumLatin.BaseSeventyFour

/-!
# Discharging all classical inputs for the two cutoffs

The order-ten pair is obtained by filling an incomplete pair. The two
larger arities follow from field constructions, the explicit base
families and the recursive design in ClassicalMaster.
-/

@[expose] public section

namespace QuantumLatin

theorem all_bases : ClassicalMaster.Bases :=
  ClassicalMaster.Bases.of_individual
    c4_12 c4_14 c4_15 c4_18 c4_20 c4_21 c4_22 c4_24 c4_26 c4_28 c4_30
    c4_33 c4_34 c4_36 c4_38 c4_39 c4_42 c4_44 c4_46 c4_48 c4_52 c4_74

theorem complete4 : ∀ n : ℕ, 5 ≤ n → n ≠ 6 → n ≠ 10 → C (Fin 4) n :=
  classical_four_of_bases all_bases

theorem complete3 : ∀ n : ℕ, 4 ≤ n → n ≠ 6 → n ≠ 10 → C (Option (Fin 2)) n :=
  classical_three_of_bases all_bases

theorem complete2 (n : ℕ) (hn : 3 ≤ n) (h₆ : n ≠ 6) : C (Fin 2) n := by
  by_cases e : n = 10
  · subst n
    exact c2_10
  exact classical_pair_of_bases all_bases n hn h₆ e

/-- The short proof uses only the one incomplete input at (4,2). -/
theorem pairs_short : ∀ n : ℕ, 5639 ≤ n → M (Fin 2) n :=
  cutoff5639 (fun y hy h₆ h₁₀ _ => complete4 y hy h₆ h₁₀)
    (fun k hk => complete3 k (by omega) (by omega) (by omega)) ic_4_2

end QuantumLatin

