module

public import QuantumLatin.EffectiveArithmetic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-!
# An explicit arithmetic certificate for the adjacent-order construction

The first two factors of each triple are prime powers. The last factor
has no small prime divisor. We keep the arithmetic independent of the
classical and quantum Latin square constructions.
-/

@[expose] public section

namespace QuantumLatin.Effective

variable {z L a m P q D n : ℕ}

/-- A nontrivial order passing the primary-factor test at level `z`. -/
structure Factor (z a : ℕ) : Prop where
  two_le : 2 ≤ a
  test : ∀ p : ℕ, p.Prime → p ∣ a → ∃ e : ℕ, z < p ^ e ∧ p ^ e ∣ a

/-- An order to which the three-factor cycle construction applies. -/
inductive Triple (z : ℕ) : ℕ → Prop where
  | mk {a b c : ℕ} : Factor z a → Factor z b → Factor z c → Triple z (a * b * c)

theorem Rough.factor (ra : Rough z a) (ha : 2 ≤ a) : Factor z a := by
  refine ⟨ha, fun p hp hpa => ⟨1, ?_⟩⟩
  rw [Nat.pow_one]
  exact ⟨Nat.lt_of_not_le (fun hpz => ra p hp hpz hpa), hpa⟩

/-- The least power of two greater than `z` has the needed primary factor
even though it is divisible by a small prime. -/
private theorem dyadic (hz : 2 ≤ z) (co : a.Coprime 2) :
    ∃ P : ℕ, Factor z P ∧ P ≤ 2 * z ∧ 2 ∣ P ∧ OddRough z P ∧ a.Coprime P := by
  let e := (Nat.log 2 z).succ
  have he : z < 2 ^ e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) z
  refine ⟨2 ^ e, ⟨hz.trans he.le, ?_⟩, ?_, dvd_pow_self 2 (Nat.succ_ne_zero _),
    (OddRough.two z).pow e, co.pow_right e⟩
  · intro p hp hpd
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    exact ⟨e, he, dvd_refl _⟩
  · rw [show e = Nat.log 2 z + 1 from rfl, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- The bound on `m+1` comes from `A ≤ 4*z^2`, `B ≤ 8*z^2` and the length
of the progression for `t`. -/
private theorem first_bound {p t : ℕ} (hp : p ≤ 2 * z) (hP : P ≤ 2 * z) (hq : q ≤ 4 * z)
    (ht : p * p * t + 1 ≤ 4 * (p * p) * (P * q) * L) :
    p * p * t + 1 ≤ 128 * z ^ 4 * L := by
  calc
    _ ≤ 4 * (2 * z * (2 * z)) * (2 * z * (4 * z)) * L :=
      ht.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.mul_le_mul hp hp)) (Nat.mul_le_mul hP hq)))
    _ = 128 * z ^ 4 * L := by ring

/-- The final uniform bound uses `m` and `m+1` each at most `128*z^4*L`
and `D` at most `16*z^2`. -/
theorem threshold (hm : m + 1 ≤ 128 * z ^ 4 * L) (hD : D ≤ 16 * z ^ 2) :
    (m + 1) * (D * (4 * m * L)) ≤ 2 ^ 20 * z ^ 10 * L ^ 3 := by
  calc
    _ ≤ (128 * z ^ 4 * L) * (16 * z ^ 2 * (4 * (128 * z ^ 4 * L) * L)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul hD
        (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 ((Nat.le_succ m).trans hm))))
    _ = 2 ^ 20 * z ^ 10 * L ^ 3 := by ring

/-- Use `D = q*q` for even targets and `D = P*q` for odd ones. Both choices
are coprime to `m` because `P*q` divides `m+1`. -/
private theorem target_factors (hz : 2 ≤ z) (fP : Factor z P) (hP : P ≤ 2 * z)
    (evenP : 2 ∣ P) (rP : OddRough z P) (fq : Factor z q) (hq : q ≤ 4 * z)
    (rq : Rough z q) (co : m.Coprime (P * q)) (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 16 * z ^ 2 ∧ OddRough z D ∧ m.Coprime D ∧
      (2 ∣ D ↔ ¬ 2 ∣ n) ∧ ∀ y : ℕ, Factor z y → Triple z (D * y) := by
  obtain ⟨cmP, cmq⟩ := Nat.coprime_mul_iff_right.mp co
  obtain ⟨u, fu, hu, ru, cmu, par⟩ :
      ∃ u : ℕ, Factor z u ∧ u ≤ 4 * z ∧ OddRough z u ∧ m.Coprime u ∧
        (2 ∣ u ↔ ¬ 2 ∣ n) := by
    by_cases hn : 2 ∣ n
    · exact ⟨q, fq, hq, rq.oddRough, cmq, iff_of_false (rq 2 Nat.prime_two hz) (not_not.mpr hn)⟩
    · exact ⟨P, fP, by omega, rP, cmP, iff_of_true evenP hn⟩
  have hu0 : 0 < u := Nat.lt_of_lt_of_le (by decide : 0 < 2) fu.two_le
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide : 0 < 2) fq.two_le
  refine ⟨u * q, Nat.mul_pos hu0 hq0, ?_, ru.mul rq.oddRough, cmu.mul_right cmq, ?_,
    fun _ fy => .mk fu fq fy⟩
  · calc
      _ ≤ 4 * z * (4 * z) := Nat.mul_le_mul hu hq
      _ = 16 * z ^ 2 := by ring
  · rw [Nat.prime_two.dvd_mul, or_iff_left (rq 2 Nat.prime_two hz)]
    exact par

/-- Arithmetic endpoint. Two applications of Bertrand supply primes
`z < p ≤ 2*z < q ≤ 4*z`. The consecutive orders have the forms
`p*p*t` and `P*q*v`. The certificate records exactly the inputs needed
for the adjacent-order rule, including the weak inequality `h ≤ k`. -/
theorem construction (hz : 2 ≤ z) (hL : 1 ≤ L) (avoid : Avoid z L)
    (hn : 2 ^ 20 * z ^ 10 * L ^ 3 ≤ n) :
    ∃ m k h : ℕ, 2 ≤ m ∧ Triple z m ∧ Triple z (m + 1) ∧ Factor z k ∧
      h ≤ k ∧ Triple z h ∧ n = m * k + h := by
  obtain ⟨p, hp, hzp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul z (by omega)
  obtain ⟨q, hq, hzq, hq'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * z) (by omega)
  have hq4 : q ≤ 4 * z := by omega
  have rp : Rough z p := Rough.of_prime hp hzp
  have rq : Rough z q := Rough.of_prime hq (by omega)
  obtain ⟨P, fP, hP, evenP, rP, cpP⟩ := dyadic hz (rp.coprime_two hz)
  have cpq : p.Coprime q := (Nat.coprime_of_lt_prime hp.ne_zero (hp'.trans_lt hzq) hq).symm
  have cpB := cpP.mul_right cpq
  have hP0 : 0 < P := Nat.lt_of_lt_of_le (by decide : 0 < 2) fP.two_le
  obtain ⟨t, v, ht, hv, rt, rv, heq, htv⟩ :=
    consecutive hz hL avoid (Nat.mul_pos hp.pos hp.pos) (Nat.mul_pos hP0 hq.pos)
      (rp.mul rp) (rP.mul rq.oddRough) (dvd_mul_of_dvd_left evenP q) (cpB.mul_left cpB)
  let m := p * p * t
  have hm : 2 ≤ m := ht.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hp.pos))
  have hm0 : 0 < m := by omega
  have bound : m + 1 ≤ 128 * z ^ 4 * L := first_bound hp' hP hq4 htv
  have co : m.Coprime (P * q) := Nat.Coprime.of_dvd_right (show P * q ∣ m + 1 from ⟨v, heq⟩)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))
  have fp := rp.factor hp.two_le
  have fq := rq.factor hq.two_le
  have tm : Triple z m := .mk fp fp (rt.factor ht)
  have tm' : Triple z (m + 1) := by
    rw [show m + 1 = P * q * v from heq]
    exact .mk fP fq (rv.factor hv)
  obtain ⟨D, hD, hD', rD, cmD, par, fill⟩ :=
    target_factors hz fP hP evenP rP fq hq4 rq co n
  obtain ⟨y, k, hy, ry, rk, hnk, hle⟩ := decompose hz hL avoid hm0 hD
    ((rp.mul rp).mul rt) rD cmD par ((threshold bound hD').trans hn)
  have hk : 2 ≤ k := hy.trans ((Nat.le_mul_of_pos_left y hD).trans hle)
  exact ⟨m, k, D * y, hm, tm, tm', rk.factor hk, hle, fill y (ry.factor hy), hnk⟩

end QuantumLatin.Effective
