module

public import QuantumLatin.Transport
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Classical Latin families from finite fields

Distinct nonzero slopes yield a family over a field. Taking the direct
product over the prime divisors of the order uses the full primary part
at each prime. The empty product gives order one.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R : Type}

/-- Two distinct slopes recover the first coordinate by subtraction. -/
private def fieldLatin {F : Type} [Field F] (a : R ↪ Fˣ) : Latin R F where
  sym i x := (a i : F) * x.1 + x.2
  row i x y h e := by
    rw [h] at e
    exact Prod.ext h (add_left_cancel e)
  col i x y h e := by
    rw [h] at e
    exact Prod.ext (mul_left_cancel₀ (a i).ne_zero (add_right_cancel e)) h
  pair i j x y hij e f := by
    have ne : (a i : F) - (a j : F) ≠ 0 :=
      sub_ne_zero.mpr fun h => hij (a.injective (Units.ext h))
    have diff : ((a i : F) - (a j : F)) * x.1 = ((a i : F) - (a j : F)) * y.1 := by
      simpa only [sub_mul, add_sub_add_right_eq_sub] using congrArg₂ (· - ·) e f
    have h := mul_left_cancel₀ ne diff
    rw [h] at e
    exact Prod.ext h (add_left_cancel e)

private theorem classical_prime_power [Fintype R] {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hr : Fintype.card R < p ^ e) : C R (p ^ e) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p e)
  have size : Fintype.card (GaloisField p e) = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he]
  have room : Fintype.card R ≤ Fintype.card (GaloisField p e)ˣ := by
    rw [← size, Fintype.card_eq_card_units_add_one (GaloisField p e)] at hr
    exact Nat.le_of_lt_succ hr
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le room
  exact (fieldLatin a).certify size

/-- A direct product cell is determined by its cells in all factors. -/
private theorem productCell_ext {ι : Type} {A : ι → Type}
    {x y : (∀ t, A t) × (∀ t, A t)}
    (h : ∀ t, (x.1 t, x.2 t) = (y.1 t, y.2 t)) : x = y :=
  Prod.ext (funext fun t => congrArg Prod.fst (h t)) (funext fun t => congrArg Prod.snd (h t))

private def productLatin {ι : Type} {A : ι → Type} (L : ∀ t, Latin R (A t)) :
    Latin R (∀ t, A t) where
  sym i x t := (L t).sym i (x.1 t, x.2 t)
  row i _ _ h e := productCell_ext fun t => (L t).row i _ _ (congrFun h t) (congrFun e t)
  col i _ _ h e := productCell_ext fun t => (L t).col i _ _ (congrFun h t) (congrFun e t)
  pair i j _ _ h e f := productCell_ext fun t =>
    (L t).pair i j _ _ h (congrFun e t) (congrFun f t)

/-- It suffices that each prime divisor has a power dividing the order
and strictly exceeding the number of requested squares. -/
theorem classical_of_factors {R : Type} [Fintype R] {k : ℕ} (hk : 0 < k)
    (test : ∀ p : ℕ, p.Prime → p ∣ k → ∃ e : ℕ, Fintype.card R < p^e ∧ p^e ∣ k) : C R k := by
  let q : k.primeFactors → ℕ := fun p => p.val ^ k.factorization p.val
  have families (p : k.primeFactors) : C R (q p) := by
    obtain ⟨hp, hpk⟩ := (Nat.mem_primeFactors_of_ne_zero hk.ne').mp p.property
    obtain ⟨e, he, hdvd⟩ := test p.val hp hpk
    have le : e ≤ k.factorization p.val := (hp.pow_dvd_iff_le_factorization hk.ne').mp hdvd
    exact classical_prime_power hp (hp.factorization_pos_of_dvd hk.ne' hpk).ne'
      (he.trans_le (Nat.pow_le_pow_right hp.pos le))
  refine (productLatin (A := fun p => Fin (q p)) (fun p => (families p).some)).certify ?_
  simp only [Fintype.card_pi, Fintype.card_fin]
  exact (Nat.prod_primeFactors_coe_pow_factorization hk.ne').symm

/-- A prime order supplies one square for each nonzero slope. -/
theorem classical_prime {R : Type} [Fintype R] {p : ℕ} (hp : p.Prime)
    (hr : Fintype.card R < p) : C R p := by
  simpa only [pow_one] using
    classical_prime_power (R := R) (e := 1) hp one_ne_zero (by rwa [pow_one])

end QuantumLatin
