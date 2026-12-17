module

public import QuantumLatin.RankFrequency
public import QuantumLatin.RankReverse

/-!
# Averaging the support tail inequality
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Real
open scoped Classical

variable {I : Type}

private def regular (T : Finset I) (P : I → Prop) (K : I → ℕ) (p : ℝ) :=
  T.filter fun t => P t ∧ (K t : ℝ) ≤ 2 * p ∧ 1 ≤ p * frequency T P K (K t)

private lemma sum_on {T S : Finset I} (hs : S ⊆ T) (f : I → ℝ) :
    (∑ t ∈ T, if t ∈ S then f t else 0) = ∑ t ∈ S, f t := by
  rw [sum_ite_mem, inter_eq_right.mpr hs]

/-- Every test outside the three sets has support above `2p`. -/
private lemma outside {T : Finset I} {P : I → Prop} {K : I → ℕ} {p : ℝ} {t : I}
    (ht : t ∈ T) (hb : t ∉ bad T P) (he : t ∉ rare T P K p)
    (hg : t ∉ regular T P K p) : 2 * p < (K t : ℝ) := by
  have hp : P t := by_contra fun hn => hb (mem_filter.mpr ⟨ht,hn⟩)
  have hc : 1 ≤ p * frequency T P K (K t) :=
    le_of_not_gt fun hlt => he (mem_filter.mpr ⟨ht,hp,hlt⟩)
  exact lt_of_not_ge fun hle => hg (mem_filter.mpr ⟨ht,hp,hle,hc⟩)

private lemma deficit_cover (T : Finset I) (P : I → Prop) (K : I → ℕ) {p : ℝ}
    (hp : 0 < p) :
    ∑ t ∈ T, deficit p K t ≤
      (∑ t ∈ bad T P, deficit p K t) + p * (rare T P K p).card +
      ∑ t ∈ regular T P K p, deficit p K t := by
  let B := bad T P
  let E := rare T P K p
  let G := regular T P K p
  have H (t) (ht : t ∈ T) : deficit p K t ≤
      (if t ∈ B then deficit p K t else 0) + (if t ∈ E then p else 0) +
      (if t ∈ G then deficit p K t else 0) := by
    have h0 := deficit_nonneg p K t
    have h1 : deficit p K t ≤ p :=
      max_le (sub_le_self _ (Nat.cast_nonneg _)) hp.le
    by_cases hb : t ∈ B
    · rw [ite_eq_left hb]
      exact le_trans (le_add_of_nonneg_right (ite_nonneg hp.le le_rfl))
        (le_add_of_nonneg_right (ite_nonneg h0 le_rfl))
    rw [ite_eq_right hb, zero_add]
    by_cases he : t ∈ E
    · rw [ite_eq_left he]
      exact h1.trans (le_add_of_nonneg_right (ite_nonneg h0 le_rfl))
    rw [ite_eq_right he, zero_add]
    split
    · exact le_rfl
    rename_i hg
    have hh := outside ht hb he hg
    exact max_le (by linarith) le_rfl
  have hc := sum_le_sum H
  rw [sum_add_distrib, sum_add_distrib, sum_on (show B ⊆ T from filter_subset _ _),
    sum_on (show E ⊆ T from filter_subset _ _), sum_on (show G ⊆ T from filter_subset _ _),
    sum_const, nsmul_eq_mul, mul_comm _ p] at hc
  exact hc

private lemma size_cover (T : Finset I) (P : I → Prop) (K : I → ℕ) {p : ℝ} (hp : 0 < p) :
    p * T.card ≤ p * (bad T P).card + p * (rare T P K p).card +
      p * (regular T P K p).card + ∑ t ∈ T, surplus p K t := by
  let B := bad T P
  let E := rare T P K p
  let G := regular T P K p
  have H (t) (ht : t ∈ T) : p ≤
      (if t ∈ B then p else 0) + (if t ∈ E then p else 0) +
      (if t ∈ G then p else 0) + surplus p K t := by
    have h0 := surplus_nonneg p K t
    by_cases hb : t ∈ B
    · rw [ite_eq_left hb]
      exact ((le_add_of_nonneg_right (ite_nonneg hp.le le_rfl)).trans
        (le_add_of_nonneg_right (ite_nonneg hp.le le_rfl))).trans (le_add_of_nonneg_right h0)
    rw [ite_eq_right hb, zero_add]
    by_cases he : t ∈ E
    · rw [ite_eq_left he]
      exact (le_add_of_nonneg_right (ite_nonneg hp.le le_rfl)).trans (le_add_of_nonneg_right h0)
    rw [ite_eq_right he, zero_add]
    split
    · exact le_add_of_nonneg_right h0
    rename_i hg
    rw [zero_add]
    have hh := outside ht hb he hg
    exact le_trans (show p ≤ (K t : ℝ) - p by linarith) (le_max_left _ _)
  have hc := sum_le_sum H
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_on (show B ⊆ T from filter_subset _ _),
    sum_on (show E ⊆ T from filter_subset _ _), sum_on (show G ⊆ T from filter_subset _ _)] at hc
  simp only [sum_const,nsmul_eq_mul,mul_comm _ p] at hc
  exact hc

private lemma regular_sums (T : Finset I) (P : I → Prop) (K : I → ℕ) {p w : ℝ}
    (ht : (0 : ℝ) < T.card) (hp : 1 ≤ p) (hw : p * log p ≤ w)
    (tail : ∀ t ∈ regular T P K p, w ≤ K t * log p +
      22000 * p * (1 - log (frequency T P K (K t)))) :
    (∑ t ∈ regular T P K p, deficit p K t) * log p ≤ 44000 * p * T.card ∧
    (regular T P K p).card * (w - p * log p) ≤
      (∑ t ∈ T, surplus p K t) * log p + 44000 * p * T.card := by
  let G := regular T P K p
  let c (t) := 22000 * p * (1 - log (frequency T P K (K t)))
  have hp0 : 0 < p := by linarith
  have hg (t) (h : t ∈ G) : P t := (mem_filter.mp h).2.1
  have hsub : G ⊆ T := filter_subset _ _
  have hc : ∑ t ∈ G, c t ≤ 44000 * p * T.card := by
    unfold c
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (frequency_cost K hsub hg)
      (by positivity : 0 ≤ 22000 * p)).trans_eq (by ring)
  constructor
  · rw [sum_mul]
    refine le_trans (sum_le_sum (fun t hm => ?_)) hc
    have H : w ≤ K t * log p + c t := tail t hm
    unfold deficit
    rcases le_total (p - K t) 0 with hz|hz
    · rw [max_eq_right hz, zero_mul]
      have hzero : 0 ≤ frequency T P K (K t) := div_nonneg (Nat.cast_nonneg _) ht.le
      have hl := log_nonpos hzero (frequency_le ht)
      exact mul_nonneg (by positivity) (by linarith)
    rw [max_eq_left hz]
    linarith only [H,hw]
  have H (t) (hm : t ∈ G) : w - p * log p ≤ surplus p K t * log p + c t := by
    have ht' : w ≤ K t * log p + c t := tail t hm
    have hle : (K t : ℝ) - p ≤ surplus p K t := le_max_left _ _
    linarith only [ht',mul_le_mul_of_nonneg_right hle (log_nonneg hp)]
  have he := sum_le_sum H
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul] at he
  have hu : ∑ t ∈ G, surplus p K t ≤ ∑ t ∈ T, surplus p K t :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => surplus_nonneg _ _ _)
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right hu (log_nonneg hp)) hc)

/-- Collect the losses in the exceptional sets and the logarithmic
frequency cost. All cardinalities are interpreted as real numbers. -/
private lemma average_arithmetic {p w N B E G D F S : ℝ}
    (hp : 10 ≤ p) (hl : 1000000 ≤ log p) (hw : p * log p ≤ w)
    (hn : 0 < N) (hd : 0 ≤ D) (hs : S ≤ D) (hb : p * B ≤ 5 / 2 * D)
    (he : p * E ≤ N) (hdef : D ≤ D / 2 + p * E + F)
    (hsize : p * N ≤ p * B + p * E + p * G + S)
    (hf : F * log p ≤ 44000 * p * N)
    (hg : G * (w - p * log p) ≤ S * log p + 44000 * p * N) :
    w ≤ p * log p + 300000 * p := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < log p := by linarith
  have hD : D * log p ≤ 88002 * p * N := by
    have hde : D / 2 ≤ N + F := by linarith only [hdef,he]
    linarith only [mul_le_mul_of_nonneg_right hde hl0.le,
      mul_le_mul_of_nonneg_right (log_le_self hp0.le) hn.le, hf]
  have hN : N ≤ 2 * G := by
    apply (mul_le_mul_iff_right₀ hp0).mp
    linarith only [hsize,hb,he,hs,hD,mul_le_mul_of_nonneg_right hp hn.le,
      mul_le_mul_of_nonneg_left hl hd,mul_pos hp0 hn]
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [hg,hD,mul_le_mul_of_nonneg_right hs hl0.le,mul_pos hp0 hn,
    mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hw)]

/-- Direct finite averaging of the tail bound. An exceptional set of
frequency at most `1/p` contributes at most one unit per test on average. -/
theorem average_tail (T : Finset I) (P : I → Prop) (K : I → ℕ) {p w : ℝ}
    (ht : (0 : ℝ) < T.card) (hp : 2 ≤ p) (hl : 1000000 ≤ log p) (hw : p * log p ≤ w)
    (hs : ∑ t ∈ T, surplus p K t ≤ ∑ t ∈ T, deficit p K t)
    (hb : p * (bad T P).card ≤ 5 / 2 * ∑ t ∈ T, deficit p K t)
    (hd : ∑ t ∈ bad T P, deficit p K t ≤ (∑ t ∈ T, deficit p K t) / 2)
    (tail : ∀ t ∈ T, P t → (K t : ℝ) ≤ 2 * p → 1 ≤ p * frequency T P K (K t) →
      w ≤ K t * log p + 22000 * p * (1 - log (frequency T P K (K t)))) :
    w ≤ p * log p + 300000 * p := by
  have hp0 : 0 < p := by linarith
  have hp' : 10 ≤ p := by linarith [log_le_self hp0.le]
  have hdef := (deficit_cover T P K hp0).trans (add_le_add (add_le_add hd le_rfl) le_rfl)
  obtain ⟨hf,hg⟩ := regular_sums T P K ht (by linarith : 1 ≤ p) hw (by
    intro t hm
    obtain ⟨ht',hP,hK,hf⟩ := mem_filter.mp hm
    exact tail t ht' hP hK hf)
  exact average_arithmetic hp' hl hw ht (sum_nonneg (fun _ _ => deficit_nonneg _ _ _))
    hs hb (rare_bound T P K ht hp0) hdef (size_cover T P K hp0) hf hg

end QuantumLatin.Rank
