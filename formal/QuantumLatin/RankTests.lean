module

public import QuantumLatin.RankLeverage

/-!
# Uniform tests and reverse incidences

A test has the form `((i,e),(f,b))` with `e ≠ f`. Sums over the finite
sample space are unnormalized.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset

abbrev Test (R A : Type) := (R × A) × (A × A)

def tests (R A : Type) [Fintype R] [Fintype A] [DecidableEq A] : Finset (Test R A) :=
  univ.filter fun z => z.2.1 ≠ z.1.2

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
  {v : R → A × A → Space A}

lemma mem_tests {z : Test R A} : z ∈ tests R A ↔ z.2.1 ≠ z.1.2 := by simp [tests]

def testSize (v : R → A × A → Space A) (z : Test R A) :=
  (supp (v z.1.1) z.1.2 z.2).card

def testGood (v : R → A × A → Space A) (p : ℝ) (z : Test R A) :=
  good (v z.1.1) z.1.2 p z.2

def heavyCount (v : R → A × A → Space A) (p : ℝ) (z : Test R A) :=
  (heavy (v z.1.1) z.1.2 p z.2).card

lemma test_sum {M : Type} [AddCommMonoid M] (f : Test R A → M) :
    ∑ z ∈ tests R A, f z = ∑ ie : R × A, ∑ s ∈ offRow ie.2, f (ie,s) := by
  apply sum_finset_product
  intro z
  simp only [mem_tests,mem_univ,mem_offRow,true_and]

lemma tests_card :
    (tests R A).card = Fintype.card R * Fintype.card A *
      (Fintype.card A * (Fintype.card A - 1)) := by
  rw [card_eq_sum_ones, test_sum]
  simp only [sum_const, smul_eq_mul, mul_one, card_offRow, card_univ, Fintype.card_prod]

lemma tests_pos [Nonempty R] [Nontrivial A] : (0 : ℝ) < (tests R A).card := by
  have hn : 1 < Fintype.card A := Fintype.one_lt_card
  have hr : 0 < Fintype.card R := Fintype.card_pos
  have hm : 0 < Fintype.card A - 1 := by omega
  rw [tests_card]
  positivity

lemma testSize_min (h : IsFamily v) (z : Test R A) (hz : z ∈ tests R A) :
    2 ≤ testSize v z := supp_min h _ (mem_tests.mp hz)

lemma testSize_sum (h : IsFamily v) [Nontrivial A] {p : ℝ}
    (hpr : p * Fintype.card R = Fintype.card A - (1 : ℝ)) :
    ∑ z ∈ tests R A, (testSize v z : ℝ) ≤ (tests R A).card * p := by
  have hn : 1 < Fintype.card A := Fintype.one_lt_card
  have he (e) (s) (hm : s ∈ offRow e) :
      ∑ i, ((supp (v i) e s).card : ℝ) ≤ Fintype.card A - (1 : ℝ) := by
    rw [← Nat.cast_pred (show 0 < Fintype.card A by omega)]
    exact_mod_cast supp_budget h (mem_offRow.mp hm)
  rw [test_sum,Fintype.sum_prod_type, sum_comm]
  change (∑ e, ∑ i, ∑ s ∈ offRow e, ((supp (v i) e s).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ e : A, ∑ _s ∈ offRow e, (Fintype.card A - (1 : ℝ)) := by
      apply sum_le_sum
      intro e _
      rw [sum_comm]
      exact sum_le_sum (he e)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_offRow, card_univ,tests_card,Nat.cast_mul]
      rw [← hpr]
      ring

omit [Fintype R] in
private lemma heavy_row (x : A × A → Space A) (p : ℝ) (e f : A) :
    ∑ b, ((heavy x e p (f,b)).card : ℝ) =
      ∑ a, if 2 * p < ((supp x f (e,a)).card : ℝ) then ((supp x f (e,a)).card : ℝ)
        else 0 := by
  have hcard (b) : ((heavy x e p (f,b)).card : ℝ) =
      ∑ a, if a ∈ heavy x e p (f,b) then (1 : ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  simp_rw [hcard]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have hm (b : A) : a ∈ heavy x e p (f,b) ↔
      b ∈ supp x f (e,a) ∧ 2 * p < ((supp x f (e,a)).card : ℝ) := by
    rw [heavy,mem_filter,supp_symm]
  simp_rw [hm]
  split
  · rename_i h
    simp only [h, and_true, sum_boole, filter_mem_eq_inter, univ_inter]
  · rename_i h
    simp only [h, and_false, ite_false, sum_const_zero]

omit [Fintype R] in
private lemma swap_rows (g : A → A → ℝ) : ∑ e, ∑ f ∈ univ.erase e, g e f =
    ∑ f, ∑ e ∈ univ.erase f, g e f := by
  simp_rw [sum_erase_eq_sub (mem_univ _), sum_sub_distrib]
  rw [sum_comm]

/-- Exchanging the two rows counts precisely the same nonzero
inner products. -/
theorem reverse_incidence (v : R → A × A → Space A) (p : ℝ) :
    ∑ z ∈ tests R A, (heavyCount v p z : ℝ) =
      ∑ z ∈ tests R A, if 2 * p < (testSize v z : ℝ) then (testSize v z : ℝ) else 0 := by
  rw [test_sum,test_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [offRow, sum_product, heavyCount, testSize]
  simp_rw [heavy_row]
  exact swap_rows (fun e f => ∑ a, if 2 * p < ((supp (v i) f (e,a)).card : ℝ)
    then ((supp (v i) f (e,a)).card : ℝ) else 0)

end QuantumLatin.Rank
