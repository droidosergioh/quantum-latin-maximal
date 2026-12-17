module

public import QuantumLatin.Arithmetic
public import QuantumLatin.Fields
public import QuantumLatin.Cycle
public import QuantumLatin.Weighted
public import QuantumLatin.Hilbert

/-! # Eventual existence at every fixed family size -/

@[expose] public section

namespace QuantumLatin

private theorem master {r k : ℕ} (a : Admissible (r+1) k) : C (Option (Fin r)) k := by
  apply classical_of_factors a.1
  simpa only [Fintype.card_option, Fintype.card_fin] using a.2

/-- Eventual existence in the coordinate formulation. -/
theorem eventual (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M (Fin r) n := by
  apply arithmetic r hr (M (Fin r))
  · intro p hp h
    apply cycle hp.two_le
    apply classical_prime hp
    simpa [Fintype.card_prod, Nat.mul_comm] using h
  · intro m k hm Q a
    exact scale hm Q (master a)
  · intro m k h hm Q Q' a hk F
    exact adjacent hm Q Q' (master a) hk F

/-- For every fixed family size at least two, all sufficiently large orders
support a family of complex quantum Latin squares of maximal cardinality.
The statement uses orthonormal bases and genuine complex tensor products. -/
theorem eventual_hilbert (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v := by
  obtain ⟨N,hN⟩ := eventual r hr
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨Q⟩ := hN n hn
  exact ⟨Q.state, Q.as_family⟩

end QuantumLatin
