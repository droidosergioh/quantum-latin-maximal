module

public import QuantumLatin.Fields
public import QuantumLatin.BaseFill

/-! # Small field inputs, including the complete arrays for fixed symbols -/

public section

namespace QuantumLatin

theorem ClassicalBase.field_order {k p e : ℕ} (hp : p.Prime) (hk : k < p^e) :
    C (Fin k) (p^e) := by
  apply classical_of_factors (pow_pos hp.pos _)
  intro q hq h
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
  subst q
  exact ⟨e,by rwa [Fintype.card_fin],dvd_refl _⟩

theorem c2_3 : C (Fin 2) 3 := classical_prime (by decide) (by rw [Fintype.card_fin]; decide)

theorem c3_4 : C (Fin 3) 4 :=
  ClassicalBase.field_order (p := 2) (e := 2) (by decide) (by decide)

theorem c4_1 : C (Fin 4) 1 := ClassicalBase.c_one _

theorem c4_5 : C (Fin 4) 5 := classical_prime (by decide) (by rw [Fintype.card_fin]; decide)

theorem c4_7 : C (Fin 4) 7 := classical_prime (by decide) (by rw [Fintype.card_fin]; decide)

theorem c4_8 : C (Fin 4) 8 :=
  ClassicalBase.field_order (p := 2) (e := 3) (by decide) (by decide)

theorem c4_9 : C (Fin 4) 9 :=
  ClassicalBase.field_order (p := 3) (e := 2) (by decide) (by decide)

end QuantumLatin
