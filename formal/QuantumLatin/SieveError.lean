module

public import QuantumLatin.SieveCost

/-!
# Discrepancy and truncation

For a fixed set of small primes A the starting error is at most
delta times the local main term. On adjoining other primes S, we
stop each branch after imposing k new congruences. The tail loses
one factor of four per congruence, paid for in the second product.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

variable {R : ℕ → Finset ℕ} {S A : Finset ℕ} {p d : ℕ} {δ : ℝ}

def discrepancy (R : ℕ → Finset ℕ) (X d a : ℕ) (S : Finset ℕ) : ℝ :=
  count R X d a S - length X d * density R S

lemma discrepancy_insert (hp : Valid R p) (cop : d.Coprime p)
    (X a : ℕ) (hne : p ∉ S) :
    discrepancy R X d a (insert p S) =
      discrepancy R X d a S -
        ∑ b ∈ R p, discrepancy R X (d*p) (Nat.chineseRemainder cop a b).val S := by
  unfold discrepancy density
  rw [exclude hp cop, prod_insert hne, sum_sub_distrib, sum_const, nsmul_eq_mul, length_mul]
  unfold weight
  ring

def budget (R : ℕ → Finset ℕ) (S : Finset ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  δ * cost R 1 S + (4 : ℝ)⁻¹ ^ k * cost R 4 S

lemma budget_insert (k : ℕ) (hne : p ∉ S) :
    budget R (insert p S) δ (k+1) =
      budget R S δ (k+1) + weight R p * budget R S δ k := by
  unfold budget cost
  rw [prod_insert hne, prod_insert hne, pow_succ]
  ring

private lemma stopped {X a : ℕ} (hA : ∀ p ∈ A, Valid R p) (hS : ∀ p ∈ S, Valid R p)
    (disj : Disjoint A S) (hδ : 0 ≤ δ)
    (h : |discrepancy R X d a A| ≤ length X d * density R A * δ) :
    |discrepancy R X d a (A ∪ S)| ≤ length X d * density R A * budget R S δ 0 := by
  have ha := mul_nonneg (length_nonneg X d) (density_pos hA).le
  have hb : 1+δ ≤ budget R S δ 0 := by
    unfold budget
    rw [pow_zero, one_mul, add_comm]
    have hδ' := mul_le_mul_of_nonneg_left (cost_ge_one R (by norm_num : (0:ℝ) ≤ 1) S) hδ
    linarith [cost_ge_one R (by norm_num : (0:ℝ) ≤ 4) S]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb ha)
  have he : density R (A ∪ S) = density R A * density R S :=
    prod_union disj
  have hup := (abs_le.mp h).2
  unfold discrepancy at hup ⊢
  rw [he, ← mul_assoc]
  have h1 := mul_nonneg ha (density_pos hS).le
  have h2 := mul_le_of_le_one_right ha (density_le_one hS)
  have h3 := mul_nonneg ha hδ
  apply abs_le.mpr
  constructor
  · linarith [count_nonneg R X d a (A ∪ S)]
  · linarith [count_antitone R X d a (show A ⊆ A ∪ S from subset_union_left)]

private lemma step_bound {X a k : ℕ} (hp : Valid R p) (cop : d.Coprime p)
    (hne : p ∉ A ∪ S)
    (ha : |discrepancy R X d a (A ∪ S)| ≤
        length X d * density R A * budget R S δ (k+1))
    (hb : ∀ b : ℕ, |discrepancy R X (d*p) b (A ∪ S)| ≤
        length X (d*p) * density R A * budget R S δ k) :
    |discrepancy R X d a (A ∪ insert p S)| ≤
        length X d * density R A * budget R (insert p S) δ (k+1) := by
  rw [union_insert, discrepancy_insert hp cop X a hne]
  refine (abs_sub _ _).trans (le_trans (add_le_add ha
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b _ => hb _)))) ?_)
  rw [sum_const, nsmul_eq_mul, length_mul, budget_insert k (show p ∉ S from
    fun h => hne (mem_union_right A h))]
  unfold weight
  exact le_of_eq (by ring)

/-- Uniform error at a given lower bound M on the progression length. -/
def Accurate (R : ℕ → Finset ℕ) (A : Finset ℕ) (M : ℕ) (δ : ℝ) : Prop :=
  ∀ (X d a : ℕ), 0 < d → (∀ p ∈ A, d.Coprime p) → d * M ≤ X →
    |discrepancy R X d a A| ≤ length X d * density R A * δ

/-- Sifting an additional set of primes up to z with depth k.
The small-prime estimate only has to hold down to length M. -/
lemma truncate {M z : ℕ} (hA : ∀ p ∈ A, Valid R p)
    (hδ : 0 ≤ δ) (base : Accurate R A M δ) (hz : 1 ≤ z)
    (hS : ∀ p ∈ S, Valid R p ∧ p ≤ z) (disj : Disjoint A S)
    (X d a k : ℕ) (hd : 0 < d) (cop : ∀ p ∈ A ∪ S, d.Coprime p)
    (hx : d * z^k * M ≤ X) :
    |discrepancy R X d a (A ∪ S)| ≤ length X d * density R A * budget R S δ k := by
  induction S using Finset.induction_on generalizing d a k with
  | empty =>
    rw [union_empty] at cop ⊢
    have H := base X d a hd cop (le_trans (Nat.mul_le_mul_right M
      (Nat.le_mul_of_pos_right d (Nat.pow_pos hz))) hx)
    apply le_trans H
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (length_nonneg X d) (density_pos hA).le)
    simp only [budget, cost, prod_empty, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | @insert p S hne ih =>
    have hp := hS p (mem_insert_self _ _)
    have hdp := cop p (mem_union_right A (mem_insert_self _ _))
    have HS : ∀ i ∈ S, Valid R i ∧ i ≤ z :=
      fun i hi => hS i (mem_insert_of_mem hi)
    have sub : A ∪ S ⊆ A ∪ insert p S := union_subset_union (subset_refl _) (subset_insert _ _)
    have hnot : p ∉ A := fun h => disjoint_left.mp disj h (mem_insert_self _ _)
    have ds : Disjoint A S := disjoint_of_subset_right (subset_insert _ _) disj
    cases k with
    | zero =>
      apply stopped hA (fun q hq => (hS q hq).1) disj hδ
      exact base X d a hd (fun i hi => cop i (mem_union_left _ hi)) (by simpa using hx)
    | succ k =>
      apply step_bound hp.1 hdp (by simp [hnot,hne])
      · exact ih HS ds d a (k+1) hd (fun i hi => cop i (sub hi)) hx
      · intro b
        apply ih HS ds (d*p) b k (Nat.mul_pos hd hp.1.1.pos)
        · intro i hi
          have hip : i ≠ p := by
            rintro rfl
            exact (show i ∉ A ∪ S by simp [hnot,hne]) hi
          have hi' : i.Prime := (mem_union.mp hi).elim
            (fun h => (hA i h).1) (fun h => (HS i h).1.1)
          exact (cop i (sub hi)).mul_left
            ((Nat.coprime_primes hp.1.1 hi').mpr (Ne.symm hip))
        · rw [pow_succ', ← Nat.mul_assoc] at hx
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hp.2))).trans hx

end QuantumLatin.Brun
