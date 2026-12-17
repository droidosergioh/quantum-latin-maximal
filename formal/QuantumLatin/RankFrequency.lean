module

public import QuantumLatin.RankTail

/-!
# A finite-sum bound for the logarithms of cumulative frequencies

This is a discrete substitute for integrating a tail probability.
Among any `m` good tests, the ordered counts below each value are at
least `1, …, m`, including when there are ties.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Real
open scoped Classical

variable {I : Type}

private lemma log_interval {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have H := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [log_div hy.ne' hx.ne',mul_sub x (y / x),mul_div_cancel₀ _ hx.ne',mul_one] at H

private lemma log_increment (m : ℝ) (hm : 0 ≤ m) :
    (m + 1) * (log (m + 1) - 1) ≤ m * (log m - 1) + log (m + 1) := by
  rcases hm.eq_or_lt with he|hp
  · rw [← he]
    norm_num
  linarith only [log_interval hp (show 0 < m + 1 by linarith)]

private lemma cumulative_sum (S : Finset I) (K : I → ℕ) :
    (S.card : ℝ) * (log S.card - 1) ≤
      ∑ t ∈ S, log (S.filter fun u => K u ≤ K t).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hs
    · simp [h0]
    obtain ⟨t,ht,hmax⟩ := exists_max_image S K hs
    let B := S.erase t
    have hc : (B.card : ℝ) + 1 = S.card := by
      exact_mod_cast (show B.card + 1 = S.card from card_erase_add_one ht)
    have H := log_increment _ (Nat.cast_nonneg (α := ℝ) B.card)
    rw [hc] at H
    have H' := ih B (erase_ssubset ht)
    have hsub (u) (hu : u ∈ B) :
        log (B.filter fun a => K a ≤ K u).card ≤ log (S.filter fun a => K a ≤ K u).card := by
      have hm : (B.filter fun a => K a ≤ K u).Nonempty :=
        ⟨u,mem_filter.mpr ⟨hu,le_rfl⟩⟩
      exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr hm))
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _))))
    rw [← sum_erase_add _ _ ht, filter_true_of_mem hmax]
    exact H.trans (add_le_add (H'.trans (sum_le_sum hsub)) le_rfl)

/-- The total cost `1 - log α` on any subset of good tests is bounded
by twice the size of the full sample. -/
theorem frequency_cost {T S : Finset I} {P : I → Prop} (K : I → ℕ)
    (ht : S ⊆ T) (hg : ∀ t ∈ S, P t) :
    (∑ t ∈ S, (1 - log (frequency T P K (K t)))) ≤ 2 * T.card := by
  have hc : (S.card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card ht)
  rcases S.eq_empty_or_nonempty with h0|hs
  · rw [h0,sum_empty]
    positivity
  have hs0 : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ht0 := hs0.trans_le hc
  have h (t) (hm : t ∈ S) : 1 - log (frequency T P K (K t)) ≤
      (1 + log T.card) - log (S.filter fun u => K u ≤ K t).card := by
    have hsub : S.filter (fun u => K u ≤ K t) ⊆ lowerSet T P K (K t) := by
      intro u hu
      obtain ⟨hum,hk⟩ := mem_filter.mp hu
      exact mem_lowerSet.mpr ⟨ht hum,hg u hum,hk⟩
    have hpos : (0 : ℝ) < (S.filter fun u => K u ≤ K t).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨t,mem_filter.mpr ⟨hm,le_rfl⟩⟩)
    have hle : ((S.filter fun u => K u ≤ K t).card : ℝ) ≤ (lowerSet T P K (K t)).card :=
      Nat.cast_le.mpr (card_le_card hsub)
    rw [frequency, log_div (hpos.trans_le hle).ne' ht0.ne']
    linarith only [log_le_log hpos hle]
  refine (sum_le_sum h).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hc,log_interval hs0 ht0,cumulative_sum S K]

def rare (T : Finset I) (P : I → Prop) (K : I → ℕ) (p : ℝ) :=
  T.filter fun t => P t ∧ p * frequency T P K (K t) < 1

/-- All tests below the frequency threshold lie in a single lower set. -/
theorem rare_bound (T : Finset I) (P : I → Prop) (K : I → ℕ) {p : ℝ}
    (ht : (0 : ℝ) < T.card) (hp : 0 < p) :
    p * (rare T P K p).card ≤ T.card := by
  let B := rare T P K p
  rcases B.eq_empty_or_nonempty with h0|hB
  · change p * (B.card : ℝ) ≤ _
    rw [h0,card_empty,Nat.cast_zero,mul_zero]
    exact ht.le
  obtain ⟨t,hm,hmax⟩ := exists_max_image B K hB
  have hsub : B ⊆ lowerSet T P K (K t) := by
    intro u hu
    obtain ⟨hut,hp',_⟩ := mem_filter.mp hu
    exact mem_lowerSet.mpr ⟨hut,hp',hmax u hu⟩
  have hsmall : p * frequency T P K (K t) < 1 := (mem_filter.mp hm).2.2
  rw [frequency, ← mul_div_assoc, div_lt_iff₀ ht, one_mul] at hsmall
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hp.le).trans hsmall.le

end QuantumLatin.Rank
