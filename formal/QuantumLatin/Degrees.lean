module

public import QuantumLatin.Hilbert

/-! # Counting the support of a doubly stochastic matrix -/

@[expose] public section

noncomputable section
namespace QuantumLatin.Overlap
open Finset
variable {A : Type}

def degree (s : Finset A) (f : A → ℝ) : ℕ := (s.filter fun a => f a ≠ 0).card

lemma degree_sum (s : Finset A) (w : A → A → ℝ) :
    ∑ i ∈ s, degree s (w i) = ∑ j ∈ s, degree s (fun i => w i j) := by
  simp only [degree, card_filter]
  exact sum_comm

/-- If all endpoint degrees sum to five, then at each vertex
the sum of the degrees on the opposite ends of its edges is six. -/
private lemma opposite_sum (s : Finset A) (f : A → ℝ) (d : A → ℕ)
    (hr : 2 ≤ degree s f) (hc : ∀ j ∈ s, 2 ≤ d j)
    (h : ∀ j ∈ s, f j ≠ 0 → degree s f + d j = 5) :
    (∑ j ∈ s, if f j ≠ 0 then d j else 0) = 6 := by
  have hn : (s.filter fun j => f j ≠ 0).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hr)
  obtain ⟨j,hj⟩ := hn
  obtain ⟨hjs,hf⟩ := mem_filter.mp hj
  have e := h j hjs hf
  have b := hc j hjs
  have hc' : degree s f = 2 ∨ degree s f = 3 := by omega
  rw [← sum_filter]
  have z : (∑ u ∈ s.filter (fun u => f u ≠ 0), d u) =
      degree s f * (5-degree s f) := by
    apply sum_const_nat
    intro u hu
    obtain ⟨hus,hfu⟩ := mem_filter.mp hu
    have := h u hus hfu
    omega
  rw [z]
  rcases hc' with a|a <;> rw [a]

private lemma equality_counts (s : Finset A) (w : A → A → ℝ)
    (r c : A → ℕ)
    (dr : ∀ i, r i = degree s (w i))
    (dc : ∀ j, c j = degree s fun i => w i j)
    (hr : ∀ i ∈ s, 2 ≤ r i)
    (hc : ∀ j ∈ s, 2 ≤ c j)
    (he : ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 0 → r i + c j = 5) :
    5 * ∑ i ∈ s, r i = 12 * s.card := by
  have a : (∑ i ∈ s, ∑ j ∈ s, if w i j ≠ 0 then c j else 0) = s.card * 6 := by
    apply sum_const_nat
    intro i hi
    apply opposite_sum
    · rw [← dr]
      exact hr i hi
    · exact hc
    · rw [← dr]
      exact he i hi
  have b : (∑ i ∈ s, ∑ j ∈ s, if w i j ≠ 0 then r i else 0) = s.card * 6 := by
    rw [sum_comm]
    apply sum_const_nat
    intro j hj
    apply opposite_sum
    · rw [← dc]
      exact hc j hj
    · exact hr
    · rw [← dc]
      intro i hi hij
      rw [Nat.add_comm]
      exact he i hi j hj hij
  have both : (∑ i ∈ s, ∑ j ∈ s,
      ((if w i j ≠ 0 then r i else 0) + (if w i j ≠ 0 then c j else 0))) =
      (∑ i ∈ s, r i) * 5 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    calc
      _ = ∑ j ∈ s, if w i j ≠ 0 then 5 else 0 := by
        apply sum_congr rfl
        intro j hj
        split
        · exact he i hi j hj (by assumption)
        · rfl
      _ = r i * 5 := by
        rw [← sum_filter, dr]
        exact sum_const_nat (fun _ _ => rfl)
  simp only [sum_add_distrib] at both
  omega

private lemma normalized_sum (s : Finset A) (w : A → A → ℝ) (r : A → ℕ)
    (h : ∀ i ∈ s, ∑ j ∈ s, w i j = 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i j * (r i : ℝ)) = ((∑ i ∈ s, r i : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul, h i hi, one_mul]

/-- A nonempty doubly stochastic matrix whose positive entries have
row and column degrees at least two, never both two, has strictly
more than five halves as many nonzeros as rows. -/
theorem degree_bound (s : Finset A) (hs : 0 < s.card) (w : A → A → ℝ)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (pr : ∀ i ∈ s, ∑ j ∈ s, w i j = 1)
    (pc : ∀ j ∈ s, ∑ i ∈ s, w i j = 1)
    (hr : ∀ i ∈ s, 2 ≤ degree s (w i))
    (hc : ∀ j ∈ s, 2 ≤ degree s (fun i => w i j))
    (edge : ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 0 →
      5 ≤ degree s (w i) + degree s (fun i => w i j)) :
    5*s.card < 2*∑ i ∈ s, degree s (w i) := by
  let r := fun i => degree s (w i)
  let c := fun j => degree s (fun i => w i j)
  let f := fun i j => w i j * (5:ℝ)
  let g := fun i j => w i j * ((r i : ℝ) + (c j : ℝ))
  have base : (∑ i ∈ s, ∑ j ∈ s, f i j) = (s.card : ℝ) * 5 := by
    simp only [f, ← sum_mul]
    rw [show (∑ i ∈ s, ∑ j ∈ s, w i j) = (s.card : ℝ) from by
      rw [sum_congr rfl pr]; simp]
  have high : (∑ i ∈ s, ∑ j ∈ s, g i j) = 2 * ((∑ i ∈ s, r i : ℕ) : ℝ) := by
    have col : (∑ i ∈ s, ∑ j ∈ s, w i j * (c j : ℝ)) = ((∑ j ∈ s, c j : ℕ) : ℝ) := by
      rw [sum_comm]
      exact normalized_sum s (fun j i => w i j) c pc
    have same : ∑ i ∈ s, r i = ∑ j ∈ s, c j := degree_sum s w
    simp only [g, mul_add, sum_add_distrib]
    rw [normalized_sum s w r pr, col, ← same, two_mul]
  have le : ∀ i ∈ s, ∀ j ∈ s, f i j ≤ g i j := by
    intro i hi j hj
    by_cases hz : w i j = 0
    · simp [f,g,hz]
    apply mul_le_mul_of_nonneg_left _ (hn i hi j hj)
    exact_mod_cast (show 5 ≤ r i + c j from edge i hi j hj hz)
  have row : ∀ i ∈ s, ∑ j ∈ s, f i j ≤ ∑ j ∈ s, g i j :=
    fun i hi => sum_le_sum (le i hi)
  have weak := sum_le_sum row
  rw [base, high] at weak
  by_contra ht
  have rev : 2 * ((∑ i ∈ s, r i : ℕ) : ℝ) ≤ (s.card : ℝ) * 5 := by
    rw [mul_comm (s.card : ℝ)]
    exact_mod_cast le_of_not_gt ht
  have eq : (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, ∑ j ∈ s, g i j := by
    rw [base,high]; exact le_antisymm weak rev
  have all := (sum_eq_sum_iff_of_le row).mp eq
  have he : ∀ i ∈ s, ∀ j ∈ s, w i j ≠ 0 → r i + c j = 5 := by
    intro i hi j hj hz
    have e := (sum_eq_sum_iff_of_le (le i hi)).mp (all i hi) j hj
    have t : (r i : ℝ) + (c j : ℝ) = 5 := mul_left_cancel₀ hz e.symm
    exact_mod_cast t
  have contradict := equality_counts s w r c (fun _ => rfl) (fun _ => rfl) hr hc he
  have weakNat : s.card * 5 ≤ 2 * ∑ i ∈ s, r i := by exact_mod_cast weak
  omega

end QuantumLatin.Overlap
