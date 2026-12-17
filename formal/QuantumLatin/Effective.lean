module

public import QuantumLatin.EffectiveParameters
public import QuantumLatin.Fields
public import QuantumLatin.Cycle
public import QuantumLatin.Weighted

/-!
# Effective quantum Latin square construction

For a fixed family size, one hypothesis on avoidance of residue classes
suffices for all orders beyond an explicit polynomial threshold.
-/

@[expose] public section

namespace QuantumLatin.Effective

variable {r z L B n : ℕ}

/-- The primary-factor test provides a classical family for any index
type of cardinality at most `z`. -/
theorem Factor.classical {R : Type} [Fintype R] (h : Factor z n)
    (hR : Fintype.card R ≤ z) : C R n := by
  apply classical_of_factors (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  intro p hp hpn
  obtain ⟨e, he, hd⟩ := h.test p hp hpn
  exact ⟨e, hR.trans_lt he, hd⟩

/-- Each of the three factors supplies two classical squares per index. -/
theorem Triple.cycle {R : Type} [Fintype R] (h : Triple z n)
    (hR : 2 * Fintype.card R ≤ z) : M R n := by
  have hc : Fintype.card (R × Bool) ≤ z := by
    simpa [Fintype.card_prod, Nat.mul_comm] using hR
  cases h with
  | mk fa fb fc =>
    exact cycle_three fa.two_le fb.two_le fc.two_le
      (fa.classical hc) (fb.classical hc) (fc.classical hc)

/-- The cutoff may be any `z ≥ 2*r`. -/
theorem of_avoid (hr : 2 ≤ r) (hz : 2 * r ≤ z) (hL : 1 ≤ L) (avoid : Avoid z L)
    (hn : 2 ^ 20 * z ^ 10 * L ^ 3 ≤ n) : M (Fin r) n := by
  obtain ⟨m, k, h, hm, tm, tm', fk, hle, th, heq⟩ :=
    construction (by omega) hL avoid hn
  have hc : 2 * Fintype.card (Fin r) ≤ z := by rwa [Fintype.card_fin]
  have ho : Fintype.card (Option (Fin r)) ≤ z := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  rw [heq]
  exact adjacent hm (tm.cycle hc) (tm'.cycle hc) (fk.classical ho) hle (.inr (th.cycle hc))

/-- Uniform effective endpoint at the cutoff `z = 2*r+1`. -/
theorem effective (hr : 2 ≤ r) (hL : 1 ≤ L) (avoid : Avoid (2 * r + 1) L) :
    ∀ n : ℕ, 2 ^ 20 * (2 * r + 1) ^ 10 * L ^ 3 ≤ n → M (Fin r) n :=
  fun _ hn => of_avoid hr (Nat.le_succ _) hL avoid hn

/-- Substitution of the symbolic length `L = z^B` gives exponent `10 + 3*B`. -/
theorem polynomial (hr : 2 ≤ r) (avoid : Avoid (2 * r + 1) ((2 * r + 1) ^ B)) :
    ∀ n : ℕ, 2 ^ 20 * (2 * r + 1) ^ (10 + 3 * B) ≤ n → M (Fin r) n := by
  intro n hn
  apply effective hr (Nat.pow_pos (Nat.succ_pos _)) avoid n
  rw [Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm B 3]
  exact hn

end QuantumLatin.Effective
