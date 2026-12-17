module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Avoiding two residue classes at each small odd prime

The only external number-theoretic hypothesis in the construction is
`Avoid z L`. The two affine congruences may have different slopes and
different right-hand sides. In particular, the second congruence can test
whether a prospective remainder equals the target order modulo a prime.
-/

@[expose] public section

namespace QuantumLatin.Effective

/-- Some parameter below `L` avoids both prescribed classes at every odd prime up to `z`. -/
def Avoid (z L : ℕ) : Prop :=
  ∀ f g : ℕ → ℕ, ∃ t : ℕ, t < L ∧ ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z →
    (¬ Nat.ModEq p t (f p)) ∧ (¬ Nat.ModEq p t (g p))

/-- No prime at most `z` divides `a`. -/
def Rough (z a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ a

/-- No odd prime at most `z` divides `a`. Powers of two are allowed. -/
def OddRough (z a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z → ¬ p ∣ a

variable {z L a b c d : ℕ}

theorem Rough.of_prime (ha : a.Prime) (hza : z < a) : Rough z a := by
  intro p hp hpz
  exact hp.coprime_iff_not_dvd.mp (Nat.coprime_of_lt_prime hp.ne_zero (hpz.trans_lt hza) ha).symm

theorem Rough.mul (ha : Rough z a) (hb : Rough z b) : Rough z (a * b) := by
  intro p hp hpz h
  exact (hp.dvd_mul.mp h).elim (ha p hp hpz) (hb p hp hpz)

theorem Rough.oddRough (ha : Rough z a) : OddRough z a :=
  fun p hp _ hpz => ha p hp hpz

theorem Rough.coprime_two (ha : Rough z a) (hz : 2 ≤ z) : a.Coprime 2 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (ha 2 Nat.prime_two hz)).symm

theorem OddRough.two (z : ℕ) : OddRough z 2 := by
  intro p _ hp _
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

theorem OddRough.mul (ha : OddRough z a) (hb : OddRough z b) : OddRough z (a * b) := by
  intro p hp hp3 hpz h
  exact (hp.dvd_mul.mp h).elim (ha p hp hp3 hpz) (hb p hp hp3 hpz)

theorem OddRough.pow (ha : OddRough z a) (e : ℕ) : OddRough z (a ^ e) :=
  fun p hp hp3 hpz h => ha p hp hp3 hpz (hp.dvd_of_dvd_pow h)

theorem OddRough.rough (ha : OddRough z a) (h₂ : ¬ 2 ∣ a) : Rough z a := by
  intro p hp hpz
  rcases Nat.eq_or_lt_of_le hp.two_le with rfl | hp3
  · exact h₂
  · exact ha p hp hp3 hpz

/-- All solutions in the shifted variable lie in one class, by cancellation.
If there is no solution, any class will do. -/
private theorem forbidden (hb : OddRough z b) (L a x p : ℕ) :
    ∃ u : ℕ, p.Prime → 3 ≤ p → p ≤ z → ∀ t : ℕ,
      a + b * (L + t) ≡ x [MOD p] → t ≡ u [MOD p] := by
  by_cases h : ∃ u : ℕ, a + b * (L + u) ≡ x [MOD p]
  · obtain ⟨u, hu⟩ := h
    refine ⟨u, fun hp hp3 hpz t ht => ?_⟩
    have co := hp.coprime_iff_not_dvd.mpr (hb p hp hp3 hpz)
    exact Nat.ModEq.add_left_cancel' L (Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one
      (Nat.ModEq.add_left_cancel' a (ht.trans hu.symm)))
  · exact ⟨0, fun _ _ _ t ht => (h ⟨t, ht⟩).elim⟩

/-- Simultaneous avoidance of two affine congruences with invertible slopes.
Choosing `s = L + t` keeps both the lower and upper size bounds. -/
theorem Avoid.affine (h : Avoid z L) (hb : OddRough z b) (hd : OddRough z d)
    (a c x y : ℕ) :
    ∃ s : ℕ, L ≤ s ∧ s < 2 * L ∧ ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z →
      (¬ a + b * s ≡ x [MOD p]) ∧ (¬ c + d * s ≡ y [MOD p]) := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (forbidden hb L a x)
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice (forbidden hd L c y)
  obtain ⟨t, ht, hfg⟩ := h f g
  refine ⟨L + t, Nat.le_add_right _ _, by omega, ?_⟩
  intro p hp hp3 hpz
  obtain ⟨h₁, h₂⟩ := hfg p hp hp3 hpz
  exact ⟨fun hbad => h₁ (hf p hp hp3 hpz t hbad), fun hbad => h₂ (hg p hp hp3 hpz t hbad)⟩

end QuantumLatin.Effective
