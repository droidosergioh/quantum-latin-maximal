module

public import QuantumLatin.RankReduction
public import QuantumLatin.RankSeed

/-!
# Counting the possible supports and the entries on one support
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module Real

lemma log_two_le : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_two_ge : 1 / 2 ≤ log 2 := by
  have H := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at H
  linarith

/-- A weighted count of subsets of a finite set. -/
lemma log_subsets {I : Type} (S : Finset I) (F : Finset (Finset I)) (hf : F.Nonempty)
    {k : ℕ} (hsub : ∀ U ∈ F, U ⊆ S ∧ U.card ≤ k)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    log F.card ≤ (S.card : ℝ) * t - k * log t := by
  have hp : (F.card : ℝ) * t ^ k ≤ (1 + t) ^ S.card := by
    calc
      _ = ∑ _u ∈ F, t ^ k := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ u ∈ F, t ^ u.card := sum_le_sum (fun u hu =>
        pow_le_pow_of_le_one ht.le ht' (hsub u hu).2)
      _ ≤ ∑ u ∈ S.powerset, t ^ u.card :=
        sum_le_sum_of_subset_of_nonneg (fun u hu => mem_powerset.mpr (hsub u hu).1)
          (fun _ _ _ => by positivity)
      _ = _ := by
        simpa only [prod_const] using (prod_one_add (f := fun _ => t) S).symm
  have hc : (0 : ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hf)
  have hl := log_le_log (by positivity) hp
  rw [log_mul hc.ne' (by positivity), log_pow, log_pow] at hl
  have hu : log (1 + t) ≤ t := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + t)]
  linarith only [hl,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) S.card)]

variable {A R : Type} [Fintype A] [DecidableEq A] {v : R → A × A → Space A}

private lemma support_count (x : A × A → Space A) (e : A) (U : Finset (A × A))
    (hu : U.Nonempty) {k : ℕ} (hs : ∀ s ∈ U, (supp x e s).card ≤ k)
    {p α H : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (he : H * α = 256 * p)
    (hc : ((coords x e U).card : ℝ) ≤ 4096 * H) :
    log (U.image (supp x e)).card ≤ p + k * (20 - log α) := by
  let t := α / 2 ^ 20
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)).mpr (by linarith)
  have hsub : ∀ S ∈ U.image (supp x e), S ⊆ coords x e U ∧ S.card ≤ k := by
    intro S hm
    obtain ⟨s,hsm,rfl⟩ := mem_image.mp hm
    exact ⟨supp_subset_coords hsm, hs _ hsm⟩
  have hl := log_subsets _ _ (image_nonempty.mpr hu) hsub ht ht'
  have ht1 : 4096 * H * t = p := by
    unfold t
    rw [← mul_div_assoc, mul_assoc, he]
    ring
  have ht2 : log α - 20 ≤ log t := by
    unfold t
    rw [log_div ha.ne' (by positivity), log_pow]
    norm_num
    linarith only [log_two_le]
  linarith only [hl,ht1,mul_le_mul_of_nonneg_right hc ht.le,
    mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) k)]

variable [Fintype R]

omit [DecidableEq A] in
private lemma log_cell_count (h : IsFamily v) (i : R) (U : Finset (A × A)) (hu : U.Nonempty)
    {p : ℝ} (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) ≤ p) (hp : 1 ≤ p) :
    log U.card ≤ (finrank ℂ (cellSpan (v i) U) : ℝ) * (1 + log p) := by
  let W := cellSpan (v i) U
  let d := finrank ℂ W
  obtain ⟨s,hs⟩ := hu
  have hd : 1 ≤ d := by
    have H := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (cell_mem (x := v i) hs))
    rw [finrank_span_singleton (entry_ne h i _)] at H
    exact H
  have H := upper_count h i hd W rfl U (fun _ hm => cell_mem hm)
  have hpow : ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ (d - 1) ≤ p ^ d :=
    (pow_le_pow_left₀ (by positivity) hq _).trans (pow_le_pow_right₀ hp (Nat.sub_le _ _))
  have hl := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (show U.Nonempty from ⟨s,hs⟩)))
    (H.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)))
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp' : 0 < p := zero_lt_one.trans_le hp
  rw [log_mul hd'.ne' (by positivity), log_pow] at hl
  change _ ≤ (d : ℝ) * _
  linarith only [hl,log_le_self hd'.le]

private lemma largest_support {I J : Type} [DecidableEq J] (f : I → J)
    (U : Finset I) (hu : U.Nonempty) :
    ∃ S ∈ U.image f, (U.filter fun s => f s = S).Nonempty ∧
      log U.card ≤ log (U.image f).card + log (U.filter fun s => f s = S).card := by
  let T (a) := U.filter fun s => f s = a
  obtain ⟨S,hS,hmax⟩ := exists_max_image (U.image f) (fun a => (T a).card)
    (image_nonempty.mpr hu)
  have ht : (T S).Nonempty := by
    obtain ⟨s,hm,he⟩ := mem_image.mp hS
    exact ⟨s,mem_filter.mpr ⟨hm,he⟩⟩
  have H : U.card ≤ (U.image f).card * (T S).card := by
    rw [card_eq_sum_card_image f U]
    simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ hmax
  have H' : (U.card : ℝ) ≤ ((U.image f).card : ℝ) * (T S).card := by exact_mod_cast H
  have hl := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hu)) H'
  rw [log_mul (Nat.cast_ne_zero.mpr (card_pos.mpr (image_nonempty.mpr hu)).ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr ht).ne')] at hl
  exact ⟨S,hS,ht,hl⟩

/-- Count a reduced set by its distinct supports and a largest fiber.
The minimum reflects the two independent bounds for the fiber dimension. -/
theorem reduced_count (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) (hu : U.Nonempty) {k : ℕ}
    (hs : ∀ s ∈ U, (supp (v i) e s).card ≤ k)
    {p α H : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (he : H * α = 256 * p)
    (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) ≤ p) (hp : 1 ≤ p)
    (hc : ((coords (v i) e U).card : ℝ) ≤ 4096 * H)
    (hlev : ∀ s ∈ U, leverage (v i) e V (supp (v i) e s) ≤ 9 * p / 10) :
    log U.card ≤ p + k * (21 - log α) +
      min (k : ℝ) ((projectedDim (v i) V U : ℝ) + 9 * p / 10) * log p := by
  obtain ⟨S,hm,hne,hlog⟩ := largest_support (supp (v i) e) U hu
  let B := U.filter fun s => supp (v i) e s = S
  let D := (finrank ℂ (cellSpan (v i) B) : ℝ)
  have hb : B ⊆ U := filter_subset _ _
  have ht (s) (hsm : s ∈ B) : supp (v i) e s ⊆ S := (mem_filter.mp hsm).2.subset
  have hCS : (coords (v i) e B) ⊆ S := biUnion_subset.mpr ht
  have hlevS : leverage (v i) e V S ≤ 9 * p / 10 := by
    obtain ⟨s,hs',he'⟩ := mem_image.mp hm
    rw [← he']
    exact hlev s hs'
  have hsc : S.card ≤ k := by
    obtain ⟨s,hs',he'⟩ := mem_image.mp hm
    rw [← he']
    exact hs s hs'
  have h1 : D ≤ k := by
    have H' := dim_le_coords h i e ⊥ B
    rw [projectedDim, bot_sup_eq, finrank_bot, Nat.sub_zero] at H'
    exact Nat.cast_le.mpr (H'.trans ((card_le_card hCS).trans hsc))
  have h2 : D ≤ (projectedDim (v i) V U : ℝ) + 9 * p / 10 :=
    (dim_le_projected_add_leverage h i e V B S ht).trans
      (add_le_add (Nat.cast_le.mpr (projectedDim_mono hb)) hlevS)
  have hm' := mul_le_mul_of_nonneg_right (le_min h1 h2) (log_nonneg hp)
  have hl : log B.card ≤ D * (1 + log p) := log_cell_count h i B hne hq hp
  have hu' := support_count (v i) e U hu hs ha ha' he hc
  change _ ≤ _ + log B.card at hlog
  linarith only [hlog, hu', hl, h1, hm']

end QuantumLatin.Rank
