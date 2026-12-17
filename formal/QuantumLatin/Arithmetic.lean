module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Arithmetic for eventual existence

We use the prime cube, multiplication and adjacent-order rules as hypotheses.
Write `s = r + 1`. The modulus `D = (s!)^(s+1)` contains a sufficiently large
power of each prime at most `s`. Two applications of the Chinese remainder
theorem give fixed consecutive orders and then a bounded remainder for each
target order.
-/

@[expose] public section

namespace QuantumLatin

/-- Each prime dividing the positive integer `t` occurs to a power exceeding `s`. -/
def Admissible (s t : ℕ) : Prop :=
  0 < t ∧ ∀ p : ℕ, p.Prime → p ∣ t → ∃ e : ℕ, s < p^e ∧ p^e ∣ t

private def smallModulus (s : ℕ) : ℕ := s.factorial ^ (s + 1)

private lemma smallModulus_pos (s : ℕ) : 0 < smallModulus s :=
  Nat.pow_pos (Nat.factorial_pos s)

private lemma smallPower_dvd {p s : ℕ} (hp : p.Prime) (hps : p ≤ s) :
    p ^ (s + 1) ∣ smallModulus s :=
  pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hps) _

private lemma smallPrime_dvd {p s : ℕ} (hp : p.Prime) (hps : p ≤ s) :
    p ∣ smallModulus s :=
  (dvd_pow_self p (Nat.succ_ne_zero s)).trans (smallPower_dvd hp hps)

private lemma admissible_of_small {s t : ℕ} (ht : 0 < t)
    (small : ∀ p : ℕ, p.Prime → p ≤ s → p ∣ t → p ^ (s + 1) ∣ t) :
    Admissible s t := by
  refine ⟨ht, ?_⟩
  intro p hp hpt
  by_cases hps : p ≤ s
  · exact ⟨s + 1, Nat.lt_trans (Nat.lt_succ_self s) (Nat.lt_pow_self hp.one_lt),
      small p hp hps hpt⟩
  · exact ⟨1, by simpa only [Nat.pow_one] using Nat.lt_of_not_le hps,
      by simpa only [Nat.pow_one] using hpt⟩

/-- Choose a prime larger than both the cube threshold and the prescribed modulus. -/
private lemma coprime_cube {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) {P : ℕ → Prop}
    (cube : ∀ p : ℕ, p.Prime → 2*r < p → P (p^3)) :
    ∃ A : ℕ, 2 ≤ A ∧ P A ∧ A.Coprime t := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (t + 2*r)
  have hpt : t < p := by omega
  have hpr : 2*r < p := by omega
  exact ⟨p^3, hp.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero 2) p),
    cube p hp hpr, (Nat.coprime_of_lt_prime ht.ne' hpt hp).pow_left 3⟩

/-- First CRT. A multiple of `A` immediately precedes a multiple of `B * D`. -/
private lemma consecutive {s A B : ℕ} {P : ℕ → Prop}
    (mul : ∀ m k : ℕ, 2 ≤ m → P m → Admissible s k → P (m*k))
    (hA : 2 ≤ A) (pA : P A) (hB : 2 ≤ B) (pB : P B)
    (co : A.Coprime (B * smallModulus s)) :
    ∃ m : ℕ, 2 ≤ m ∧ P m ∧ P (m+1) ∧ m.Coprime (B * smallModulus s) := by
  let T := B * smallModulus s
  have hT : 2 ≤ T := hB.trans (Nat.le_mul_of_pos_right B (smallModulus_pos s))
  obtain ⟨m, hmA, hmT⟩ := Nat.chineseRemainder co 0 (T - 1)
  have hAm : A ∣ m := Nat.modEq_zero_iff_dvd.mp hmA
  have hTm : T ∣ m + 1 := by
    have h : m + 1 ≡ T - 1 + 1 [MOD T] := hmT.add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ T by omega)] at h
    exact (h.dvd_iff (dvd_refl T)).mpr (dvd_refl T)
  have hm : 0 < m := by
    have := Nat.le_of_dvd (Nat.succ_pos m) hTm
    omega
  have hco : m.Coprime T := Nat.Coprime.of_dvd_right hTm
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))
  refine ⟨m, hA.trans (Nat.le_of_dvd hm hAm), ?_, ?_, hco⟩
  · obtain ⟨x, hx⟩ := hAm
    have hxpos : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ hm : 0 < A * x)
    rw [hx]
    apply mul A x hA pA
    refine admissible_of_small hxpos ?_
    intro p hp hps hpx
    have hpT : p ∣ T := dvd_mul_of_dvd_right (smallPrime_dvd hp hps) B
    have hpm : p ∣ m := by rw [hx]; exact dvd_mul_of_dvd_right hpx A
    exact (hp.coprime_iff_not_dvd.mp (hco.symm.of_dvd_left hpT) hpm).elim
  · obtain ⟨x, hx⟩ := hTm
    change m + 1 = B * smallModulus s * x at hx
    rw [Nat.mul_assoc] at hx
    have hxpos : 0 < smallModulus s * x :=
      Nat.pos_of_mul_pos_left (hx ▸ Nat.succ_pos m : 0 < B * (smallModulus s * x))
    rw [hx]
    exact mul B _ hB pB (admissible_of_small hxpos fun _ hp hps _ =>
      dvd_mul_of_dvd_left (smallPower_dvd hp hps) x)

/-- The selected residue is coprime to `n` and contains the full chosen power
of every small prime missing from `n`. The empty product is allowed. -/
private lemma residue (s n : ℕ) :
    ∃ δ : ℕ, δ.Coprime n ∧
      ∀ p : ℕ, p.Prime → p ≤ s → ¬ p ∣ n → p ^ (s + 1) ∣ δ := by
  let S := (Finset.range (s + 1)).filter fun p => p.Prime ∧ ¬ p ∣ n
  refine ⟨∏ p ∈ S, p ^ (s + 1), Nat.Coprime.prod_left ?_, ?_⟩
  · intro p hmem
    obtain ⟨_, hp, hpn⟩ := Finset.mem_filter.mp hmem
    exact (hp.coprime_iff_not_dvd.mpr hpn).pow_left _
  · intro p hp hps hpn
    have hmem : p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hps), hp, hpn⟩
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q ^ (s + 1)) hmem

/-- Second CRT. Solve for the remainder itself modulo `m` and `B * D`.
Writing it as `B * y` then recovers the desired congruence for `y` modulo `D`. -/
private lemma bounded_remainder {s B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hBD : B.Coprime (smallModulus s)) (co : m.Coprime (B * smallModulus s)) (n : ℕ) :
    ∃ h : ℕ, h < m * (B * smallModulus s) ∧ h ≡ n [MOD m] ∧
      (h = 0 ∨ ∃ y : ℕ, h = B*y ∧ Admissible s y) ∧
      ∀ p : ℕ, p.Prime → p ≤ s → (p ∣ h ↔ ¬ p ∣ n) := by
  obtain ⟨δ, hδ, hpow⟩ := residue s n
  let c := Nat.chineseRemainder co n (B * δ)
  have hc : c.val < m * (B * smallModulus s) :=
    Nat.chineseRemainder_lt_mul co n (B * δ) hm.ne' (Nat.mul_pos hB (smallModulus_pos s)).ne'
  have hBc : B ∣ c.val :=
    (c.property.2.dvd_iff (Nat.dvd_mul_right B _)).mpr (Nat.dvd_mul_right B δ)
  obtain ⟨y, hy⟩ := hBc
  have hyδ : y ≡ δ [MOD smallModulus s] := by
    have hcδ := c.property.2
    rw [hy] at hcδ
    exact Nat.ModEq.mul_left_cancel' hB.ne' hcδ
  have pattern : ∀ p : ℕ, p.Prime → p ≤ s → (p ∣ y ↔ ¬ p ∣ n) := by
    intro p hp hps
    rw [hyδ.dvd_iff (smallPrime_dvd hp hps)]
    exact ⟨fun hpd => hp.coprime_iff_not_dvd.mp (hδ.of_dvd_left hpd),
      fun hpn => (dvd_pow_self p (Nat.succ_ne_zero s)).trans (hpow p hp hps hpn)⟩
  refine ⟨c.val, hc, c.property.1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos y with hy0 | hypos
    · left
      rw [hy, hy0, Nat.mul_zero]
    · refine Or.inr ⟨y, hy, admissible_of_small hypos ?_⟩
      intro p hp hps hpy
      exact (hyδ.dvd_iff (smallPower_dvd hp hps)).mpr
        (hpow p hp hps ((pattern p hp hps).mp hpy))
  · intro p hp hps
    have hpB : p.Coprime B := hBD.symm.of_dvd_left (smallPrime_dvd hp hps)
    rw [hy, hpB.dvd_mul_left]
    exact pattern p hp hps

/-- The uniform size bound ensures `h < k` even for `h = 0`. A small prime
dividing `k` would divide `h` exactly when it divides `n`, contradicting the CRT. -/
private lemma quotient {s m H n h : ℕ} (hn : (m + 1) * H ≤ n)
    (hh : h < H) (hmod : h ≡ n [MOD m])
    (pattern : ∀ p : ℕ, p.Prime → p ≤ s → (p ∣ h ↔ ¬ p ∣ n)) :
    ∃ k : ℕ, n = m*k + h ∧ h ≤ k ∧ Admissible s k := by
  have hlt : m*h + h < n := by
    rw [← Nat.succ_mul]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh (Nat.succ_pos m)) hn
  have hle : h ≤ n := (Nat.le_add_left _ _).trans hlt.le
  obtain ⟨k, hk⟩ := hmod.dvd'
  have heq : n = m*k + h := Nat.eq_add_of_sub_eq hle hk
  rw [heq] at hlt
  have hhk : h < k := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hlt)
  refine ⟨k, heq, hhk.le, admissible_of_small (Nat.zero_lt_of_lt hhk) ?_⟩
  intro p hp hps hpk
  have hiff : p ∣ h ↔ p ∣ n := by
    rw [heq]
    exact Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hpk m)
  exact (iff_not_self (hiff.symm.trans (pattern p hp hps))).elim

/-- The arithmetic implication of the three construction rules. The orders
`B` and `m`, hence also the threshold, are chosen before the target `n`. -/
theorem arithmetic (r : ℕ) (hr : 2 ≤ r) (P : ℕ → Prop)
    (cube : ∀ p : ℕ, p.Prime → 2*r < p → P (p^3))
    (mul : ∀ m k : ℕ, 2 ≤ m → P m → Admissible (r+1) k → P (m*k))
    (add : ∀ m k h : ℕ, 2 ≤ m → P m → P (m+1) → Admissible (r+1) k →
        h ≤ k → (h = 0 ∨ P h) → P (m*k+h)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P n := by
  let D := smallModulus (r + 1)
  have hD : 0 < D := smallModulus_pos _
  obtain ⟨B, hB, pB, hBD⟩ := coprime_cube hr hD cube
  have hBpos : 0 < B := by omega
  obtain ⟨A, hA, pA, hAT⟩ := coprime_cube hr (Nat.mul_pos hBpos hD) cube
  obtain ⟨m, hm, pm, pm', co⟩ := consecutive mul hA pA hB pB hAT
  refine ⟨(m + 1) * (m * (B * D)), ?_⟩
  intro n hn
  obtain ⟨h, hh, hmod, hfill, pattern⟩ :=
    bounded_remainder hBpos (by omega) hBD co n
  obtain ⟨k, heq, hhk, hk⟩ := quotient hn hh hmod pattern
  rw [heq]
  apply add m k h hm pm pm' hk hhk
  rcases hfill with hzero | ⟨y, hy, hadm⟩
  · exact Or.inl hzero
  · exact Or.inr (hy.symm ▸ mul B y hB pB hadm)

end QuantumLatin
