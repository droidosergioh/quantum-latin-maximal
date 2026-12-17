module

public import QuantumLatin.Effective
public import QuantumLatin.Hilbert

/-! # Effective existence in complex Hilbert space -/

@[expose] public section

namespace QuantumLatin.Effective

variable {r L B : ℕ}

/-- The uniform coordinate construction yields orthonormal bases on every
line and orthonormal tensor-product bases for every two different squares. -/
theorem effective_hilbert (hr : 2 ≤ r) (hL : 1 ≤ L) (avoid : Avoid (2 * r + 1) L) :
    ∀ n : ℕ, 2 ^ 20 * (2 * r + 1) ^ 10 * L ^ 3 ≤ n →
      ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v := by
  intro n hn
  obtain ⟨Q⟩ := effective hr hL avoid n hn
  exact ⟨Q.state, Q.as_family⟩

/-- Hilbert-space form for `L = (2*r+1)^B`. -/
theorem polynomial_hilbert (hr : 2 ≤ r) (avoid : Avoid (2 * r + 1) ((2 * r + 1) ^ B)) :
    ∀ n : ℕ, 2 ^ 20 * (2 * r + 1) ^ (10 + 3 * B) ≤ n →
      ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), IsFamily v := by
  intro n hn
  obtain ⟨Q⟩ := polynomial hr avoid n hn
  exact ⟨Q.state, Q.as_family⟩

end QuantumLatin.Effective
