module

public import QuantumLatin.ClassicalMasterOne
public import QuantumLatin.Fields

/-!
# The unbounded classical premise from a finite interval

Only prime divisors 2, 3 and 5 can obstruct the elementary field test
for four or six squares. Above 487 one can always use local orders 7
and 8 and a master order avoiding all three primes.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalMaster

/-- Sufficient divisibility conditions for the primary-factor construction. -/
abbrev primary (r n : ℕ) : Prop :=
  0 < n ∧ (2 ∣ n → 8 ∣ n) ∧ (3 ∣ n → 9 ∣ n) ∧ (5 ∣ n → r < 5 ∨ 25 ∣ n)

theorem of_primary {r n : ℕ} (hr : r ≤ 6) (h : primary r n) : C (Fin r) n := by
  obtain ⟨hn,h₂,h₃,h₅⟩ := h
  apply classical_of_factors hn
  intro p hp hpn
  rw [Fintype.card_fin]
  by_cases e₂ : p = 2
  · subst p
    exact ⟨3, hr.trans_lt (by decide), h₂ hpn⟩
  by_cases e₃ : p = 3
  · subst p
    exact ⟨2, hr.trans_lt (by decide), h₃ hpn⟩
  by_cases e₅ : p = 5
  · subst p
    rcases h₅ hpn with h | h
    · exact ⟨1, h, hpn⟩
    · exact ⟨2, hr.trans_lt (by decide), h⟩
  have e₄ : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
  have e₆ : p ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
  have := hp.two_le
  exact ⟨1, by rw [pow_one]; omega, by rwa [pow_one]⟩

private theorem next_residue :
    ∀ a : Fin 30, ∃ d : Fin 6, ¬ 2 ∣ a.val + d.val ∧ ¬ 3 ∣ a.val + d.val ∧
        ¬ 5 ∣ a.val + d.val := by
  decide +kernel

/-- Choose k among the first six integers at or above n/8. -/
theorem split_large (n : ℕ) (hn : 488 ≤ n) :
    ∃ k s : ℕ, n = 7*k+s ∧ 11 ≤ s ∧ s ≤ k ∧ s < n ∧ primary 6 k := by
  let a := (n+7)/8
  obtain ⟨d,h₂,h₃,h₅⟩ := next_residue ⟨a % 30, Nat.mod_lt _ (by decide)⟩
  change ¬ 2 ∣ a % 30 + d.val at h₂
  change ¬ 3 ∣ a % 30 + d.val at h₃
  change ¬ 5 ∣ a % 30 + d.val at h₅
  let k := a + d.val
  have lo : n ≤ 8*k := by omega
  have hi : 7*k+11 ≤ n := by omega
  refine ⟨k, n-7*k, by omega, by omega, by omega, by omega, ?_⟩
  exact ⟨by omega, fun h => (h₂ (by omega)).elim,
    fun h => (h₃ (by omega)).elim, fun h => (h₅ (by omega)).elim⟩

end ClassicalMaster

open ClassicalMaster in
/-- The finite interval 11 through 487 suffices for every order from 11 on. -/
theorem classical_four_tail
    (initial : ∀ n : ℕ, 11 ≤ n → n ≤ 487 → C (Fin 4) n) :
    ∀ n : ℕ, 11 ≤ n → C (Fin 4) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases small : n ≤ 487
    · exact initial n hn small
    obtain ⟨k,s,e,hs,hk,lt,hp⟩ := split_large n (by omega)
    rw [e]
    exact classical_master_one (of_primary (by decide) (by decide))
      (of_primary (by decide) (by decide)) (ih s lt hs) (of_primary (by decide) hp) hk

end QuantumLatin
