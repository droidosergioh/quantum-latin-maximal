module

public import QuantumLatin.SieveCounting
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# An elementary bound on a block of primes

Two different primes strictly above sqrt z cannot both divide
the same positive integer at most z. There is also at most one
prime above three in any triple 3j, 3j+1, 3j+2.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

variable {z : ℕ} {S : Finset ℕ}

private lemma packing (h : ∀ p ∈ S, p.Prime ∧ z.sqrt < p ∧ p ≤ z) :
    ∑ p ∈ S, z / p ≤ z := by
  let T := S.sigma (fun p => range (z/p))
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1*(x.2+1)
  have hits (x) (hx : x ∈ T) : x.1 ∈ S ∧ 0 < f x ∧ f x ≤ z := by
    obtain ⟨hp, hi⟩ := mem_sigma.mp hx
    refine ⟨hp, Nat.mul_pos (h _ hp).1.pos (Nat.succ_pos _),?_⟩
    exact (Nat.mul_le_mul_left x.1 (mem_range.mp hi)).trans (Nat.mul_div_le z x.1)
  have inj : Set.InjOn (fun x => f x - 1) (↑T : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨p,i⟩ hp ⟨q,j⟩ hq e
    obtain ⟨mp, hp0, hpz⟩ := hits _ hp
    obtain ⟨mq, hq0, hqz⟩ := hits _ hq
    have H : p*(i+1) = q*(j+1) := by
      change f ⟨p,i⟩ = f ⟨q,j⟩
      change f ⟨p,i⟩ - 1 = f ⟨q,j⟩ - 1 at e
      omega
    by_cases eq : p = q
    · subst q
      have := Nat.mul_left_cancel (h p mp).1.pos H
      simp only [Nat.succ.injEq] at this
      rw [this]
    · have hd : p*q ∣ p*(i+1) := by
        apply ((Nat.coprime_primes (h p mp).1 (h q mq).1).mpr eq).mul_dvd_of_dvd_of_dvd
        · exact Nat.dvd_mul_right _ _
        · rw [H]
          exact Nat.dvd_mul_right _ _
      have hh := Nat.mul_le_mul (h p mp).2.1 (h q mq).2.1
      have hle : (z.sqrt+1) * (z.sqrt+1) ≤ z :=
        (hh.trans (Nat.le_of_dvd hp0 hd)).trans hpz
      exact (Nat.not_lt_of_ge hle (Nat.sqrt_lt.mp (Nat.lt_succ_self _))).elim
  have H : T.card ≤ (range z).card := by
    apply card_le_card_of_injOn _ _ inj
    intro x hx
    obtain ⟨_,h0,hz⟩ := hits _ hx
    exact mem_range.mpr (show f x - 1 < z from by omega)
  simpa only [T, card_sigma, card_range] using H

private lemma triples (h : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ z) :
    3 * S.card ≤ z := by
  have H : S.card ≤ (range (z / 3)).card := by
    apply card_le_card_of_injOn (fun p => p / 3 - 1)
    · intro p hp
      obtain ⟨_,hp5,hpz⟩ := h p hp
      exact mem_range.mpr (show p / 3 - 1 < z / 3 from by omega)
    · intro p hp q hq e
      obtain ⟨pr,hp5,_⟩ := h p hp
      obtain ⟨qr,hq5,_⟩ := h q hq
      have hp3 : p % 3 ≠ 0 := by
        intro he
        have := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero he : 3 ∣ p)
        omega
      have hq3 : q % 3 ≠ 0 := by
        intro he
        have := (Nat.dvd_prime qr).mp (Nat.dvd_of_mod_eq_zero he : 3 ∣ q)
        omega
      have := pr.eq_two_or_odd
      have := qr.eq_two_or_odd
      change p / 3 - 1 = q / 3 - 1 at e
      omega
  rw [card_range] at H
  exact (Nat.mul_le_mul_left 3 H).trans (Nat.mul_div_le z 3)

/-- This bound uses only disjointness and the elementary mod 6 test. -/
theorem reciprocal (hz : 1 < z) (h : ∀ p ∈ S, p.Prime ∧ z.sqrt < p ∧ p ≤ z)
    (lo : ∀ p ∈ S, 5 ≤ p) :
    (∑ p ∈ S, (1:ℝ) / p) ≤ 4/3 := by
  have ha := packing h
  have hb := triples (fun p hp => ⟨(h p hp).1,lo p hp,(h p hp).2.2⟩)
  have hc : (∑ p ∈ S, ((z/p : ℕ):ℝ)) ≤ z := by exact_mod_cast ha
  have hd : 3 * (S.card:ℝ) ≤ z := by exact_mod_cast hb
  have hz0 : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  apply le_of_mul_le_mul_left _ hz0
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, (((z/p : ℕ):ℝ) + 1) := by
      apply sum_le_sum
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (h p hp).1.pos
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ hp0).mpr
      exact_mod_cast (show z ≤ (z/p + 1) * p by
        rw [mul_comm]
        exact (Nat.lt_mul_div_succ z (h p hp).1.pos).le)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith

end QuantumLatin.Brun
