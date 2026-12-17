module

public import QuantumLatin.CutoffWeights
public import Mathlib.Data.Nat.ModEq

/-!
# Padding a weight list and passing from progressions to a uniform tail

The master at a particular step is sufficient for that step. The general
residue argument also allows a finite prefix to be checked separately in
each residue class.
-/

@[expose] public section

namespace QuantumLatin

variable {R : Type} {m k h t N K : ℕ}

/-- Pad a repeated list to a larger master. This version only requests
a zero-hole input if the new allocation leaves a spare slot. -/
theorem M.weighted_step (hk : 0 < k) (master : C (Option R) (k + t))
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I R m) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (zero : Weights.slots ps < k + t → I R m 0) (filler : h = 0 ∨ M R h) :
    M R (m * k + h + m * t) := by
  rw [Nat.add_right_comm, ← Nat.mul_add]
  exact M.weighted_list (by omega) master ps input (fits.trans (Nat.le_add_right k t))
    sum zero filler

/-- All orders on one progression, under just the corresponding master
hypotheses and the ordinary input needed for zero padding. -/
theorem M.weighted_progression (hk : 0 < k) (master : ∀ t : ℕ, C (Option R) (k + t))
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I R m) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (zero : I R m 0) (filler : h = 0 ∨ M R h) :
    ∀ t : ℕ, M R (m * k + h + m * t) :=
  fun t => M.weighted_step hk (master t) ps input fits sum (fun _ => zero) filler

namespace Weights

/-- A proof for each progression and for the earlier orders in its
residue class is enough. Each prefix may stop at its own base. -/
theorem cover_with_prefix {P : ℕ → Prop} (hm : 0 < m)
    (data : ∀ j : Fin m, ∃ b : ℕ, b ≡ j.val [MOD m] ∧
      (∀ t : ℕ, P (b + m * t)) ∧
      (∀ n : ℕ, N ≤ n → n < b → n ≡ j.val [MOD m] → P n)) :
    ∀ n : ℕ, N ≤ n → P n := by
  intro n hn
  let j : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  have hj : j.val ≡ n [MOD m] := Nat.mod_modEq n m
  obtain ⟨b, hb, tail, earlier⟩ := data j
  rcases Nat.lt_or_ge n b with h | h
  · exact earlier n hn h hj.symm
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add h).mp (hb.trans hj)
    exact ht.symm ▸ tail t

/-- A strict upper bound `b < N + m` on all bases gives the tail `N ≤ n`.
For example, bases at most 4214 at modulus 120 allow `N = 4095`. -/
theorem cover_tail {P : ℕ → Prop} (hm : 0 < m)
    (data : ∀ j : Fin m, ∃ b : ℕ, b ≡ j.val [MOD m] ∧
      b < N + m ∧ ∀ t : ℕ, P (b + m * t)) :
    ∀ n : ℕ, N ≤ n → P n := by
  refine cover_with_prefix hm ?_
  intro j
  obtain ⟨b, hb, bound, tail⟩ := data j
  refine ⟨b, hb, tail, ?_⟩
  intro n hn hlt hres
  exact (Nat.not_le_of_lt hlt ((hb.trans hres.symm).le_of_lt_add
    (bound.trans_le (Nat.add_le_add_right hn m)))).elim

/-- A single finite premise per residue suffices for the weighted tail.
The threshold for master availability is an arbitrary positive number. -/
theorem weighted_tail (zero : I R m 0) (hK : 0 < K)
    (master : ∀ k : ℕ, K ≤ k → C (Option R) k)
    (data : ∀ j : Fin m, ∃ (k h : ℕ) (ps : List (ℕ × ℕ)),
      K ≤ k ∧ h ≡ j.val [MOD m] ∧ m * k + h < N + m ∧
      Available (I R m) ps ∧ slots ps ≤ k ∧ total ps = h ∧ (h = 0 ∨ M R h)) :
    ∀ n : ℕ, N ≤ n → M R n := by
  refine cover_tail (m := m) (Nat.lt_of_lt_of_le (by decide : 0 < 2) zero.1) ?_
  intro j
  obtain ⟨k, h, ps, hk, hres, bound, input, fits, sum, filler⟩ := data j
  refine ⟨m * k + h, Nat.modulus_mul_add_modEq_iff.mpr hres, bound, ?_⟩
  exact M.weighted_progression (hK.trans_le hk)
    (fun t => master _ (hk.trans (Nat.le_add_right k t))) ps input fits sum zero filler

end Weights
end QuantumLatin

namespace QuantumLatin.Weights

variable {R : Type} {h m N : ℕ}

/-- An empty hole needs no filler, and a one-cell filler is automatic.
Thus it suffices to consult earlier complete records only above one. -/
theorem filler (earlier : 1 < h → M R h) : h = 0 ∨ M R h := by
  rcases Nat.eq_zero_or_pos h with rfl | pos
  · exact .inl rfl
  rcases Nat.eq_or_lt_of_le pos with e | big
  · exact .inr (e ▸ M.one R)
  · exact .inr (earlier big)

/-- Weights may vary with the residue. The hypotheses on earlier orders
stop when that residue's progression begins. Only the masters used by
each progression have to be available. -/
theorem weighted_cover (zero : I R m 0)
    (data : ∀ j : Fin m, ∃ (k h : ℕ) (ps : List (ℕ × ℕ)),
      0 < k ∧ h ≡ j.val [MOD m] ∧ (∀ t : ℕ, C (Option R) (k + t)) ∧
      Available (I R m) ps ∧ slots ps ≤ k ∧ total ps = h ∧ (h = 0 ∨ M R h) ∧
      ∀ n : ℕ, N ≤ n → n < m * k + h → n ≡ j.val [MOD m] → M R n) :
    ∀ n : ℕ, N ≤ n → M R n := by
  refine cover_with_prefix (m := m) (Nat.lt_of_lt_of_le (by decide : 0 < 2) zero.1) ?_
  intro j
  obtain ⟨k, h, ps, hk, hres, master, input, fits, sum, F, earlier⟩ := data j
  exact ⟨m * k + h, Nat.modulus_mul_add_modEq_iff.mpr hres,
    M.weighted_progression hk master ps input fits sum zero F, earlier⟩

end QuantumLatin.Weights
