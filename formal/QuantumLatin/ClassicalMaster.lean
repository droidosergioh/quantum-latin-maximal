module

public import QuantumLatin.ClassicalMasterFinite

/-!
# Complete classical inputs for the pair constructions

The main theorem accepts exactly the twenty-two individual base families.
The bundled version is useful when several arities are needed at once.
-/

@[expose] public section

namespace QuantumLatin

section Explicit

variable (h12 : C (Fin 4) 12) (h14 : C (Fin 4) 14) (h15 : C (Fin 4) 15)
  (h18 : C (Fin 4) 18) (h20 : C (Fin 4) 20) (h21 : C (Fin 4) 21)
  (h22 : C (Fin 4) 22) (h24 : C (Fin 4) 24) (h26 : C (Fin 4) 26)
  (h28 : C (Fin 4) 28) (h30 : C (Fin 4) 30) (h33 : C (Fin 4) 33)
  (h34 : C (Fin 4) 34) (h36 : C (Fin 4) 36) (h38 : C (Fin 4) 38)
  (h39 : C (Fin 4) 39) (h42 : C (Fin 4) 42) (h44 : C (Fin 4) 44)
  (h46 : C (Fin 4) 46) (h48 : C (Fin 4) 48) (h52 : C (Fin 4) 52)
  (h74 : C (Fin 4) 74)

include h12 h14 h15 h18 h20 h21 h22 h24 h26 h28 h30 h33 h34 h36 h38 h39 h42 h44 h46 h48 h52 h74

/-- Bundle the individual constructions in increasing order. -/
theorem ClassicalMaster.Bases.of_individual : ClassicalMaster.Bases := by
  intro n hn
  simp only [ClassicalMaster.bases, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Four squares at all the asserted orders from the explicit base families alone. -/
theorem classical_four_explicit :
    ∀ n : ℕ, 5 ≤ n → n ≠ 6 → n ≠ 10 → C (Fin 4) n :=
  classical_four_of_bases (ClassicalMaster.Bases.of_individual
    h12 h14 h15 h18 h20 h21 h22 h24 h26 h28 h30 h33 h34 h36 h38 h39 h42 h44 h46 h48 h52 h74)

end Explicit

/-- Three squares at order four, with the spare square indexed by none. -/
theorem classical_master_four : C (Option (Fin 2)) 4 := by
  apply classical_of_factors (by decide)
  intro p hp h
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (n := 2) (m := 2) h)
  subst p
  exact ⟨2, by simp, by decide⟩

/-- The order test for the master of a weighted construction. -/
theorem classical_three_of_bases (input : ClassicalMaster.Bases) (k : ℕ)
    (hk : 4 ≤ k) (h₆ : k ≠ 6) (h₁₀ : k ≠ 10) : C (Option (Fin 2)) k := by
  by_cases e : k = 4
  · exact e.symm ▸ classical_master_four
  · exact (classical_four_of_bases input k (by omega) h₆ h₁₀).toOptionPair

/-- All the shifted master orders for the infinite progressions. -/
theorem classical_three_progression (input : ClassicalMaster.Bases)
    (k : ℕ) (hk : 11 ≤ k) (t : ℕ) : C (Option (Fin 2)) (k+t) :=
  (classical_four_ge_eleven input (k+t) (by omega)).toOptionPair

/-- The pair input at every required order except the separate order-ten
construction, which in the manuscript is obtained from an incomplete pair. -/
theorem classical_pair_of_bases (input : ClassicalMaster.Bases) (k : ℕ)
    (hk : 3 ≤ k) (h₆ : k ≠ 6) (h₁₀ : k ≠ 10) : C (Fin 2) k := by
  by_cases e : k = 3
  · subst k
    exact classical_prime Nat.prime_three (by simp)
  · exact (classical_three_of_bases input k (by omega) h₆ h₁₀).of_card_le (by simp)

end QuantumLatin
