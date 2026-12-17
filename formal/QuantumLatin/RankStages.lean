module

public import QuantumLatin.RankDensity

/-!
# Removing groups of cells

One stage is a finite induction. The bound uses the remaining matrix
dimension increment as the induction budget. Removing a group of small
projected dimension costs one unit, while a large group consumes at
least half the initial projected dimension.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module Real

variable {A R : Type} [Fintype A] [DecidableEq A] {v : R → A × A → Space A}

def coords (x : A × A → Space A) (e : A) (U : Finset (A × A)) :=
  U.biUnion (supp x e)

lemma supp_subset_coords {x : A × A → Space A} {e : A} {U : Finset (A × A)}
    {s : A × A} (hs : s ∈ U) : supp x e s ⊆ coords x e U :=
  subset_biUnion_of_mem _ hs

lemma dim_le_coords (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) : projectedDim (v i) V U ≤ (coords (v i) e U).card := by
  let S := coords (v i) e U
  let f (a : A) := v i (e,a)
  let W := span ℂ (f '' (S : Set A))
  have hs (s) (hm : s ∈ U) : v i s ∈ W := by
    rw [← supp_expansion h i e s]
    exact W.sum_mem fun a ha => W.smul_mem _
      (subset_span (Set.mem_image_of_mem f (show a ∈ (S : Set A) from supp_subset_coords hm ha)))
  refine (projectedDim_le _ _ _).trans ((cellSpan_dim_le hs).trans ?_)
  classical
  unfold W
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

private lemma rare_coordinate (x : A × A → Space A) (e : A)
    {k : ℕ} (hk : 0 < k) {U : Finset (A × A)} (hu : U.Nonempty)
    (hs : ∀ s ∈ U, (supp x e s).card ≤ k) {B : ℝ} (hb : 0 < B)
    (hbig : B < ((coords x e U).card : ℝ)) :
    ∃ a : A, (hits x e a U).Nonempty ∧ ((hits x e a U).card : ℝ) ≤ k / B * U.card := by
  let S := coords x e U
  have H : ∑ a ∈ S, (hits x e a U).card ≤ U.card * k := by
    simp only [hits,card_filter]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => k) (fun s hm => ?_)) (by simp)
    rw [← card_filter,filter_mem_eq_inter]
    exact (card_le_card inter_subset_right).trans (hs _ hm)
  have hc : (0 : ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr hu)
  have HL : (∑ a ∈ S, ((hits x e a U).card : ℝ)) < ∑ _a ∈ S, k / B * U.card := by
    rw [sum_const,nsmul_eq_mul]
    refine lt_of_le_of_lt (by exact_mod_cast H :
      (∑ a ∈ S, ((hits x e a U).card : ℝ)) ≤ U.card * (k : ℝ)) ?_
    have he : (U.card : ℝ) * k = B * (k / B * U.card) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hb.ne', mul_comm]
    rw [he]
    exact mul_lt_mul_of_pos_right hbig (by positivity)
  obtain ⟨a,ha,hle⟩ := exists_lt_of_sum_lt HL
  obtain ⟨s,hm,hsa⟩ := mem_biUnion.mp ha
  exact ⟨a,⟨s,mem_filter.mpr ⟨hm,hsa⟩⟩,hle.le⟩

private lemma exp_cost {u a b δ : ℝ} (hu : 0 < u) (hs : b + a = u) (ha : a ≤ δ * u)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 2) : 0 < b ∧ u ≤ b * exp (2 * δ) := by
  have ht : u / 2 ≤ b := by linarith only [hs, ha, mul_le_mul_of_nonneg_right hd' hu.le]
  have hb : 0 < b := by linarith
  refine ⟨hb,?_⟩
  have H := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * δ)) hb.le
  linarith only [H,ha,hs,mul_le_mul_of_nonneg_left ht hd]

private lemma small_cost {u a b z E F L : ℝ}
    (hu : b + a = u) (hb : b ≤ z * (1 + F) * exp (L * F))
    (hf : 0 ≤ F) (he : 1 + F ≤ E) (hl : 0 ≤ L)
    (ha : 0 ≤ a) :
    u ≤ max a z * (1 + E) * exp (L * E) := by
  have hE : 0 ≤ E := by linarith
  have hx : 1 ≤ exp (L * E) := one_le_exp (by positivity)
  have hx' : exp (L * F) ≤ exp (L * E) :=
    exp_monotone (mul_le_mul_of_nonneg_left (by linarith) hl)
  have h1 : a ≤ max a z * exp (L * E) :=
    (le_max_left a z).trans (le_mul_of_one_le_right (le_trans ha (le_max_left _ _)) hx)
  have h2 : z * (1 + F) * exp (L * F) ≤ max a z * E * exp (L * E) := by
    gcongr
    exact le_max_right _ _
  linarith only [hu,hb,h1,h2]

private lemma large_cost {u b z E F L δ : ℝ}
    (hu : u ≤ b * exp (2 * δ)) (hb : b ≤ z * (1 + F) * exp (L * F))
    (hf : 0 ≤ F) (he : F ≤ E) (hd : L * F + 2 * δ ≤ L * E) (hz : 0 ≤ z) :
    u ≤ z * (1 + E) * exp (L * E) := by
  have hE := hf.trans he
  refine hu.trans ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans ?_)
  rw [mul_assoc (z * (1 + F)), ← exp_add]
  gcongr

private lemma stage_ind (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    {k : ℕ} (hk : 0 < k) {B d L : ℝ} (hb : 0 < B) (hl : 0 ≤ L)
    (hδ : k / B ≤ 1 / 2) (he : L * (d / 2) = 2 * (k / B))
    (U : Finset (A × A)) (hu : U.Nonempty) (hx : ∀ s ∈ U, v i s ∉ V)
    (hs : ∀ s ∈ U, (supp (v i) e s).card ≤ k) :
    ∃ Z ⊆ U, Z.Nonempty ∧
      ((projectedDim (v i) V Z : ℝ) ≤ d / 2 ∨ ((coords (v i) e Z).card : ℝ) ≤ B) ∧
      (U.card : ℝ) ≤ Z.card * (1 + (matrixIncrement (v i) e V U : ℝ)) *
        exp (L * matrixIncrement (v i) e V U) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let D := matrixIncrement (v i) e V
    let m := projectedDim (v i) V
    by_cases hstop : ((coords (v i) e U).card : ℝ) ≤ B
    · refine ⟨U,Subset.rfl,hu,Or.inr hstop,?_⟩
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (show (1 : ℝ) ≤ 1 + D U by simp)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
    obtain ⟨a,ha,hr⟩ := rare_coordinate (v i) e hk hu hs hb (lt_of_not_ge hstop)
    let Y := hits (v i) e a U
    let W := U \ Y
    have hy : Y ⊆ U := filter_subset _ _
    have hw : W ⊆ U := sdiff_subset
    have hc : (W.card : ℝ) + Y.card = U.card := by
      exact_mod_cast (show W.card + Y.card = U.card from card_sdiff_add_card_eq_card hy)
    have hcost := exp_cost (Nat.cast_pos.mpr (card_pos.mpr hu)) hc hr (by positivity) hδ
    have hwp := card_pos.mp (Nat.cast_pos.mp hcost.1)
    obtain ⟨Z,hz,hn,hred,hzsize⟩ := ih W (sdiff_ssubset hy ha) hwp
      (fun s hm => hx s (hw hm)) (fun s hm => hs s (hw hm))
    have ht : (m Y : ℝ) + D W ≤ D U := by
      exact_mod_cast (show m Y + D W ≤ D U from triangular h i e a V U)
    have hpos : (1 : ℝ) ≤ m Y := by
      exact_mod_cast (show 1 ≤ m Y from projectedDim_pos ha (fun s hm => hx s (hy hm)))
    have hstep : (1 : ℝ) + D W ≤ D U := by linarith only [ht,hpos]
    by_cases hsmall : (m Y : ℝ) ≤ d / 2
    · have hsize := small_cost hc hzsize (Nat.cast_nonneg _) hstep hl (Nat.cast_nonneg _)
      rcases le_total (Y.card : ℝ) (Z.card : ℝ) with hle|hle
      · rw [max_eq_right hle] at hsize
        exact ⟨Z,hz.trans hw,hn,hred,hsize⟩
      rw [max_eq_left hle] at hsize
      exact ⟨Y,hy,ha,Or.inl hsmall,hsize⟩
    refine ⟨Z,hz.trans hw,hn,hred,?_⟩
    have hgap : L * D W + 2 * (k / B) ≤ L * D U := by
      rw [← he, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [ht,hsmall]) hl
    exact large_cost hcost.2 hzsize (Nat.cast_nonneg _) (by linarith only [hstep])
      hgap (Nat.cast_nonneg _)

/-- A stage either halves the projected dimension or reduces the union
of supports to at most `K`. We state the size bound in logarithmic form. -/
theorem removal_stage (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    {k : ℕ} (hk : 0 < k) {K H : ℝ} (hK : 2 * (k : ℝ) ≤ K)
    (U : Finset (A × A)) (hu : U.Nonempty) (hx : ∀ s ∈ U, v i s ∉ V)
    (hs : ∀ s ∈ U, (supp (v i) e s).card ≤ k)
    (hr : (matrixIncrement (v i) e V U : ℝ) ≤ H * projectedDim (v i) V U) :
    let d := (projectedDim (v i) V U : ℝ)
    ∃ Z ⊆ U, Z.Nonempty ∧
      ((projectedDim (v i) V Z : ℝ) ≤ d / 2 ∨ ((coords (v i) e Z).card : ℝ) ≤ K) ∧
      log U.card ≤ log Z.card + log (1 + H * d) + 4 * k * H / max K (d / 2) := by
  intro d
  let B := max K (d / 2)
  let L := 4 * (k / B) / d
  have hd : 0 < d := Nat.cast_pos.mpr (projectedDim_pos hu hx)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb' : 2 * (k : ℝ) ≤ B := hK.trans (le_max_left _ _)
  have hb : 0 < B := by linarith
  have hl : 0 ≤ L := by unfold L; positivity
  have hδ : k / B ≤ 1 / 2 := (div_le_iff₀ hb).mpr (by linarith)
  have he : L * (d / 2) = 2 * (k / B) := by
    unfold L
    rw [← mul_div_assoc, div_mul_cancel₀ _ hd.ne']
    ring
  obtain ⟨Z,hz,hn,hred,hsz⟩ := stage_ind h i e V hk hb hl hδ he U hu hx hs
  refine ⟨Z,hz,hn,?_,?_⟩
  · rcases hred with hsmall|hsize
    · exact Or.inl hsmall
    rcases le_max_iff.mp hsize with hsmall|hsmall
    · exact Or.inr hsmall
    exact Or.inl ((Nat.cast_le.mpr (dim_le_coords h i e V Z)).trans hsmall)
  have hz0 : (0 : ℝ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hlog := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hu)) hsz
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul hz0.ne' (by positivity), log_exp] at hlog
  refine hlog.trans (add_le_add (add_le_add le_rfl (log_le_log (by positivity)
    (add_le_add le_rfl hr))) ?_)
  refine (mul_le_mul_of_nonneg_left hr hl).trans_eq ?_
  change L * (H * d) = 4 * k * H / B
  unfold L
  rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hd.ne']
  ring

end QuantumLatin.Rank
