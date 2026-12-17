module

public import QuantumLatin.RankTests
public import QuantumLatin.RankTailEstimate

/-!
# From a proportion of good tests to a uniform support tail bound
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Real
open scoped Classical

variable {I : Type}

def lowerSet (T : Finset I) (P : I → Prop) (K : I → ℕ) (k : ℕ) :=
  T.filter fun t => P t ∧ K t ≤ k

def frequency (T : Finset I) (P : I → Prop) (K : I → ℕ) (k : ℕ) :=
  ((lowerSet T P K k).card : ℝ) / T.card

lemma mem_lowerSet {T : Finset I} {P : I → Prop} {K : I → ℕ} {k : ℕ} {t : I} :
    t ∈ lowerSet T P K k ↔ t ∈ T ∧ P t ∧ K t ≤ k := mem_filter

lemma frequency_le {T : Finset I} {P : I → Prop} {K : I → ℕ} {k : ℕ}
    (ht : (0 : ℝ) < T.card) : frequency T P K k ≤ 1 := by
  apply (div_le_iff₀ ht).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (card_filter_le _ _)

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
  {v : R → A × A → Space A}

private def chosen (x : A × A → Space A) (e : A) (k : ℕ) (p : ℝ) :=
  (small x e k).filter (good x e p)

private lemma chosen_count (v : R → A × A → Space A) (k : ℕ) (p : ℝ) :
    ∑ z : R × A, ((chosen (v z.1) z.2 k p).card : ℝ) =
      ((lowerSet (tests R A) (testGood v p) (testSize v) k).card : ℝ) := by
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  rw [card_eq_sum_ones (lowerSet _ _ _ _)]
  symm
  rw [lowerSet, sum_filter, test_sum]
  apply sum_congr rfl
  intro z _
  rw [chosen,small,filter_filter,card_filter]
  apply sum_congr rfl
  intro s _
  simp only [testGood, testSize, and_comm]
  congr 1

local notation "n" => (Fintype.card A : ℝ)
local notation "r" => (Fintype.card R : ℝ)

variable [Nontrivial A]

omit [DecidableEq A] in
private lemma rank_per_row (h : IsFamily v) (e : A) {p : ℝ} (hp : 2 ≤ p) (hpr : p * r = n - 1) :
    (∑ i, ((projectors (v i) e).rank : ℝ)) ≤ r * n * p := by
  have hn : 1 < Fintype.card A := Fintype.one_lt_card
  have hd : (∑ i, ((projectors (v i) e).rank : ℝ)) ≤ r + (n - 1) * (n - 1) := by
    rw [← Nat.cast_pred (show 0 < Fintype.card A by omega)]
    exact_mod_cast rank_budget h e
  have hr : r ≤ n - 1 := by
    linarith only [hpr,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (Fintype.card R)),
      Nat.cast_nonneg (α := ℝ) (Fintype.card R)]
  linarith only [hd,hr,congrArg (fun z => z * n) hpr]

omit [DecidableEq A] in
private lemma average_rank (h : IsFamily v) {p : ℝ} (hp : 2 ≤ p) (hpr : p * r = n - 1) :
    ∑ z : R × A, ((projectors (v z.1) z.2).rank : ℝ) ≤ n * (r * n * p) := by
  rw [Fintype.sum_prod_type, sum_comm]
  have H := sum_le_sum (s := univ) (fun e _ => rank_per_row h e hp hpr)
  rwa [sum_const,card_univ,nsmul_eq_mul] at H

variable [Nonempty R]

private lemma tail_selection (h : IsFamily v) {p H α : ℝ} (hp : 2 ≤ p)
    (hpr : p * r = n - 1) {k : ℕ} (ha : 0 < α) (he : H * α = 256 * p)
    (hf : α = frequency (tests R A) (testGood v p) (testSize v) k) :
    ∃ (i : R) (e : A), 0 < ((chosen (v i) e k p).card : ℝ) ∧
      128 * n * (projectors (v i) e).rank ≤ H * (chosen (v i) e k p).card := by
  let b (z : R × A) := ((chosen (v z.1) z.2 k p).card : ℝ)
  let d (z : R × A) := (projectors (v z.1) z.2).rank
  have hc : ∑ z, b z = α * (tests R A).card := by
    rw [hf,frequency,div_mul_cancel₀ _ tests_pos.ne']
    exact chosen_count v k p
  have hn : 2 ≤ n := by exact_mod_cast (Fintype.one_lt_card (α := A))
  have hn' : 0 < Fintype.card A := Fintype.card_pos
  have ht : 128 * n * (∑ z, (d z : ℝ)) ≤ H * ∑ z, b z := by
    refine le_trans (mul_le_mul_of_nonneg_left (average_rank h hp hpr) (by positivity)) ?_
    rw [hc, ← mul_assoc H, he, tests_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pred hn']
    have hp' : 0 < p := by linarith
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ r * n ^ 2 * p by positivity)]
  have hb : 0 < ∑ z, b z := hc.symm ▸ mul_pos ha tests_pos
  obtain ⟨⟨i,e⟩,hi,hle⟩ := pick_coordinate b d (fun _ => Nat.cast_nonneg _)
    (by positivity) hb ht
  exact ⟨i,e,hi,hle⟩

/-- Equation (rank-tail) with an explicit constant and the weaker
threshold `p α ≥ 1`. Here `α` is the fraction of all tests which are
good and use at most `k` coordinates. -/
theorem rank_tail (h : IsFamily v) {p : ℝ} (hp : 2 ≤ p)
    (hpr : p * r = n - 1) (hq : n / (r + 1) ≤ p) (hw : p * log p ≤ log n)
    (k : ℕ) (hk : 2 ≤ k) (hk' : (k : ℝ) ≤ 2 * p)
    (hα : 1 ≤ p * frequency (tests R A) (testGood v p) (testSize v) k) :
    log n ≤ k * log p + 22000 * p *
      (1 - log (frequency (tests R A) (testGood v p) (testSize v) k)) := by
  let α := frequency (tests R A) (testGood v p) (testSize v) k
  let H := 256 * p / α
  have hp0 : 0 < p := by linarith
  have ha : 0 < α := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hα) hp0.le
  have he : H * α = 256 * p := div_mul_cancel₀ _ ha.ne'
  obtain ⟨i,e,hs,hd⟩ := tail_selection h hp hpr ha he (k := k) rfl
  exact local_tail h i e hp hq hw ha (frequency_le tests_pos) hα he hk hk'
    (chosen (v i) e k p) (filter_subset _ _) hs (fun _ hm => (mem_filter.mp hm).2) hd

end QuantumLatin.Rank
