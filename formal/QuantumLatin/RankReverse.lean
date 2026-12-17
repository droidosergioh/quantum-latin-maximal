module

public import QuantumLatin.RankTests

/-!
# The exceptional tests in the reverse change of basis
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset
open scoped Classical

variable {I : Type}

def deficit (p : ℝ) (K : I → ℕ) (t : I) := max (p - K t) 0

def surplus (p : ℝ) (K : I → ℕ) (t : I) := max ((K t : ℝ) - p) 0

def bad (T : Finset I) (P : I → Prop) := T.filter fun t => ¬ P t

lemma deficit_nonneg (p : ℝ) (K : I → ℕ) (t : I) : 0 ≤ deficit p K t := le_max_right _ _

lemma surplus_nonneg (p : ℝ) (K : I → ℕ) (t : I) : 0 ≤ surplus p K t := le_max_right _ _

lemma surplus_le_deficit (T : Finset I) (K : I → ℕ) (p : ℝ)
    (h : ∑ t ∈ T, (K t : ℝ) ≤ T.card * p) :
    ∑ t ∈ T, surplus p K t ≤ ∑ t ∈ T, deficit p K t := by
  have he (t : I) : surplus p K t - deficit p K t = (K t : ℝ) - p := by
    unfold surplus deficit
    rcases le_total p (K t : ℝ) with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h'),sub_zero]
    rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]
    ring
  rw [← sub_nonpos, ← sum_sub_distrib]
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_nonpos]
  exact h

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R] [Nontrivial A]
  {v : R → A × A → Space A}

/-- Unnormalized version of (reverse). No division by the number of
tests is needed. The first conclusion is the mean surplus bound. -/
theorem reverse_bounds (h : IsFamily v) {p : ℝ}
    (hpr : p * Fintype.card R = Fintype.card A - (1 : ℝ)) :
    let T := tests R A
    let B := bad T (testGood v p)
    let Δ := ∑ z ∈ T, deficit p (testSize v) z
    (∑ z ∈ T, surplus p (testSize v) z) ≤ Δ ∧
      p * B.card ≤ 5 / 2 * Δ ∧
      (∑ z ∈ B, deficit p (testSize v) z) ≤ Δ / 2 := by
  intro T B Δ
  let K := testSize v
  let f (z) := (heavyCount v p z : ℝ)
  have he : ∑ z ∈ T, surplus p K z ≤ Δ := surplus_le_deficit T K p (testSize_sum h hpr)
  have hs : ∑ z ∈ T, f z ≤ 2 * Δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    change ∑ z ∈ tests R A, (heavyCount v p z : ℝ) ≤ _
    rw [reverse_incidence]
    apply sum_le_sum
    intro z _
    change (if 2 * p < (K z : ℝ) then (K z : ℝ) else 0) ≤ 2 * max ((K z : ℝ) - p) 0
    split
    · rename_i hgt
      linarith only [hgt,le_max_left ((K z : ℝ) - p) 0]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  have hbad (z) (hz : z ∈ B) : 4 * p / 5 < f z :=
    lt_of_not_ge (mem_filter.mp hz).2
  have hb : ∑ z ∈ B, 4 * p / 5 ≤ 2 * Δ := by
    refine (sum_le_sum (fun z hz => (hbad z hz).le)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (show B ⊆ T from filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans hs
  rw [sum_const,nsmul_eq_mul] at hb
  have hc : p * B.card ≤ 5 / 2 * Δ := by linarith
  refine ⟨he,hc,?_⟩
  have hd (z) (hz : z ∈ B) : deficit p K z ≤ p / 5 := by
    have hu : f z ≤ K z := Nat.cast_le.mpr (card_filter_le _ _)
    have h0 : 0 ≤ p := by
      by_contra! hneg
      have hn : (1 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.one_lt_card (α := A)
      linarith only [hn,hpr,mul_nonpos_of_nonpos_of_nonneg hneg.le
        (Nat.cast_nonneg (α := ℝ) (Fintype.card R))]
    exact max_le (by linarith only [hbad z hz,hu]) (by positivity)
  have H := sum_le_sum hd
  rw [sum_const,nsmul_eq_mul] at H
  exact H.trans (by linarith only [hc])

end QuantumLatin.Rank
