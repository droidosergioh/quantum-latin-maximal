module

public import QuantumLatin.RankEnergy
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The dimension budget for the projector spans

We flatten each projector in the coordinates of the chosen row. Column
rank measures the span of the projectors. For row rank we work directly
with arrays of coefficients on the grid, using the product bases.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Module Submodule
open scoped TensorProduct ComplexOrder

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

/-- Column `s` is the projector of entry `s` in the basis on row `e`. -/
def projectors (x : A × A → Space A) (e : A) : Matrix (A × A) (A × A) ℂ :=
  Matrix.of fun c s => inner ℂ (x (e,c.1)) (x s) * inner ℂ (x s) (x (e,c.2))

lemma proj_col (x : A × A → Space A) (e : A) (s c : A × A) :
    (projectors x e).col s c =
      inner ℂ (x (e,c.1)) (x s) * inner ℂ (x s) (x (e,c.2)) := rfl

private def arrays (x : A × A → Space A) (e : A) :=
  span ℂ (Set.range (projectors x e).row)

private def rowSum (e : A) : (A × A → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ d, f (e,d)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' z f := by simp [mul_sum]

private def colSum (e : A) : (A × A → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ d, f (d,e)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' z f := by simp [mul_sum]

private lemma proj_rowSum (h : IsFamily v) (i : R) (e r : A) (c : A × A) :
    rowSum r ((projectors (v i) e).row c) = inner ℂ (v i (e,c.1)) (v i (e,c.2)) := by
  obtain ⟨B,hB⟩ := h.1 i r
  have H := B.sum_inner_mul_inner (v i (e,c.1)) (v i (e,c.2))
  rw [hB] at H
  exact H

private lemma proj_colSum (h : IsFamily v) (i : R) (e r : A) (c : A × A) :
    colSum r ((projectors (v i) e).row c) = inner ℂ (v i (e,c.1)) (v i (e,c.2)) := by
  obtain ⟨B,hB⟩ := h.2.1 i r
  have H := B.sum_inner_mul_inner (v i (e,c.1)) (v i (e,c.2))
  rw [hB] at H
  exact H

private lemma array_sums (h : IsFamily v) (i : R) (e r : A)
    {f : A × A → ℂ} (hf : f ∈ arrays (v i) e) :
    rowSum r f = rowSum e f ∧ colSum r f = rowSum e f := by
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨c,rfl⟩ := hf
    rw [proj_rowSum h, proj_rowSum h, proj_colSum h]
    exact ⟨rfl,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx.1, hx.2, hy.1, hy.2, and_self]
  | smul z x _ hx => simp only [map_smul, hx.1, hx.2, and_self]

private lemma proj_pair (h : IsFamily v) {i j : R} (hij : i ≠ j) (e : A) (c d : A × A) :
    star ((projectors (v i) e).row c) ⬝ᵥ (projectors (v j) e).row d =
    star (rowSum e ((projectors (v i) e).row c)) * rowSum e ((projectors (v j) e).row d) := by
  obtain ⟨B,hB⟩ := h.2.2.1 i j hij
  have H := B.sum_inner_mul_inner (v i (e,c.2) ⊗ₜ[ℂ] v j (e,d.1))
    (v i (e,c.1) ⊗ₜ[ℂ] v j (e,d.2))
  simp only [hB, TensorProduct.inner_tmul] at H
  have starI (a b : Space A) : star (inner ℂ a b) = inner ℂ b a := inner_conj_symm b a
  rw [proj_rowSum h, proj_rowSum h, starI, ← H]
  apply sum_congr rfl
  intro s _
  change star (inner ℂ (v i (e,c.1)) (v i s) * inner ℂ (v i s) (v i (e,c.2))) *
    (inner ℂ (v j (e,d.1)) (v j s) * inner ℂ (v j s) (v j (e,d.2))) = _
  rw [star_mul, starI, starI]
  ring

private lemma array_pair (h : IsFamily v) {i j : R} (hij : i ≠ j) (e : A)
    {f g : A × A → ℂ} (hf : f ∈ arrays (v i) e) (hg : g ∈ arrays (v j) e) :
    star f ⬝ᵥ g = star (rowSum e f) * rowSum e g := by
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨c,rfl⟩ := hf
    induction hg using span_induction with
    | mem g hg =>
      obtain ⟨d,rfl⟩ := hg
      exact proj_pair h hij e c d
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, map_add, mul_add]
    | smul z x _ hx => rw [dotProduct_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [star_add, add_dotProduct, hx, hy, map_add, star_add, add_mul]
  | smul z x _ hx =>
    rw [star_smul, smul_dotProduct, hx, map_smul, star_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma grid_zero (e : A) (f : A × A → ℂ)
    (hr : ∀ r, rowSum r f = 0) (hc : ∀ c, colSum c f = 0)
    (h : ∀ r c, r ≠ e → c ≠ e → f (r,c) = 0) : f = 0 := by
  have H (r c) (hne : r ≠ e) : f (r,c) = 0 := by
    by_cases he : c = e
    · subst c
      have hh : ∑ d, f (r,d) = 0 := hr r
      rwa [Fintype.sum_eq_single e (fun d hd => h r d hne hd)] at hh
    exact h r c hne he
  funext ⟨r,c⟩
  by_cases he : r = e
  · subst r
    have hh : ∑ d, f (d,c) = 0 := hc c
    rwa [Fintype.sum_eq_single e (fun d hd => H d c hd)] at hh
  exact H r c he

variable [Fintype R]

/-- Restrict the sum to an interior grid, keeping one common line sum
for each array separately. -/
private def record [DecidableEq A] (v : R → A × A → Space A) (e : A) :
    ((i : R) → arrays (v i) e) →ₗ[ℂ]
      (R → ℂ) × ((univ.erase e) × (univ.erase e) → ℂ) where
  toFun F := (fun i => rowSum e (F i), fun p => ∑ i, (F i).val (p.1,p.2))
  map_add' F G := by
    ext <;> simp [sum_add_distrib]
  map_smul' z F := by
    ext <;> simp [mul_sum]

private lemma record_injective [DecidableEq A] (h : IsFamily v) (e : A) :
    Function.Injective (record v e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  have hr (i : R) : rowSum e (F i) = 0 := congrFun (congrArg Prod.fst hF) i
  have hsum : ∑ i, (F i).val = 0 := by
    apply grid_zero e
    · intro r
      rw [map_sum]
      exact sum_eq_zero (fun i _ => (array_sums h i e r (F i).property).1.trans (hr i))
    · intro c
      rw [map_sum]
      exact sum_eq_zero (fun i _ => (array_sums h i e c (F i).property).2.trans (hr i))
    · intro r c hr' hc'
      rw [Finset.sum_apply]
      exact congrFun (congrArg Prod.snd hF)
        (⟨r, mem_erase.mpr ⟨hr',mem_univ _⟩⟩, ⟨c, mem_erase.mpr ⟨hc',mem_univ _⟩⟩)
  funext i
  apply Subtype.ext
  change (F i).val = 0
  apply dotProduct_star_self_eq_zero.mp
  have H := congrArg (fun g => star (F i).val ⬝ᵥ g) hsum
  rw [dotProduct_sum, dotProduct_zero, Fintype.sum_eq_single i] at H
  · exact H
  intro j hj
  rw [array_pair h hj.symm e (F i).property (F j).property, hr j, mul_zero]

/-- Equivalent form of (upper-ranks), before subtracting `n` per square.
This form avoids truncated subtraction even for the empty family. -/
theorem rank_budget (h : IsFamily v) (e : A) :
    ∑ i, (projectors (v i) e).rank ≤
      Fintype.card R + (Fintype.card A - 1) * (Fintype.card A - 1) := by
  classical
  have H := LinearMap.finrank_le_finrank_of_injective (record_injective h e)
  rw [finrank_pi_fintype, finrank_prod, finrank_pi, finrank_pi, Fintype.card_prod,
    Fintype.card_coe, card_erase_of_mem (mem_univ e), card_univ] at H
  refine le_trans (sum_le_sum (fun i _ => ?_)) H
  exact (projectors (v i) e).finrank_span_range_row.ge

section Selection

omit [Fintype R]
lemma row_inner (h : IsFamily v) (i : R) (e a : A) :
    inner ℂ (v i (e,a)) (v i (e,a)) = 1 := by
  simp [inner_self_eq_norm_sq_to_K, norm_entry h]

lemma row_inner_zero (h : IsFamily v) (i : R) (e : A) {a b : A} (hne : a ≠ b) :
    inner ℂ (v i (e,a)) (v i (e,b)) = 0 :=
  row_orth h i (fun he => hne (congrArg Prod.snd he)) rfl

private lemma diag_indep (h : IsFamily v) (i : R) (e : A) :
    LinearIndepOn ℂ (projectors (v i) e).col (Set.range (Prod.mk e)) := by
  have inj : Function.Injective (Prod.mk e : A → A × A) := fun _ _ he => congrArg Prod.snd he
  rw [linearIndepOn_range_iff inj, Fintype.linearIndependent_iff]
  intro f hf a
  have H := congrFun hf (a,a)
  rw [Finset.sum_apply, Fintype.sum_eq_single a] at H
  · simpa only [Function.comp_apply, Pi.smul_apply, proj_col, row_inner h,
      mul_one, smul_eq_mul, Pi.zero_apply] using H
  intro b hne
  simp only [Function.comp_apply, Pi.smul_apply, proj_col, row_inner_zero h i e hne,
    mul_zero, smul_zero]

/-- Extend the row projectors to a basis for their span together with
a prescribed set of columns. Only the added columns are returned. -/
theorem select_projectors (h : IsFamily v) (i : R) (e : A) (S : Finset (A × A)) :
    ∃ B : Finset (A × A), B ⊆ S ∧
      B.card + Fintype.card A ≤ (projectors (v i) e).rank ∧
      ∀ s ∈ S, (projectors (v i) e).col s ∈ span ℂ
        ((projectors (v i) e).col '' (Set.range (Prod.mk e) ∪ (B : Set (A × A)))) := by
  classical
  let L : Set (A × A) := Set.range (Prod.mk e)
  let P := (projectors (v i) e).col
  obtain ⟨T,ht,hl,hs,hi⟩ := exists_linearIndepOn_extension (diag_indep h i e)
    (Set.subset_union_left (s := L) (t := (S : Set (A × A))))
  let B := T.toFinset \ L.toFinset
  have hb (s) : s ∈ B ↔ s ∈ T ∧ s ∉ L := by simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro s hsb
    exact (ht ((hb s).mp hsb).1).resolve_left ((hb s).mp hsb).2
  · have hin : L.toFinset ⊆ T.toFinset := by simpa using hl
    have hc : L.toFinset.card = Fintype.card A := by
      unfold L
      rw [Set.toFinset_range,
        card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he), card_univ]
    have hn : Fintype.card T ≤ (projectors (v i) e).rank := by
      have hli : LinearIndependent ℂ (fun s : T => P s) := hi
      rw [← finrank_span_eq_card hli, ← Matrix.finrank_span_range_col]
      exact finrank_mono (span_mono (Set.range_comp_subset_range (Subtype.val : T → A × A) P))
    rw [show B = T.toFinset \ L.toFinset from rfl, card_sdiff_of_subset hin,
      ← hc, Nat.sub_add_cancel (card_le_card hin), Set.toFinset_card]
    exact hn
  · have hsub : T ⊆ L ∪ (B : Set (A × A)) := by
      intro s hm
      by_cases hsl : s ∈ L
      · exact Or.inl hsl
      exact Or.inr ((hb s).mpr ⟨hm,hsl⟩)
    intro s hsm
    exact span_mono (Set.image_mono hsub) (hs (Set.mem_image_of_mem P (Or.inr hsm)))

lemma rank_ge (h : IsFamily v) (i : R) (e : A) :
    Fintype.card A ≤ (projectors (v i) e).rank := by
  obtain ⟨_,_,hB,_⟩ := select_projectors h i e ∅
  exact le_trans (Nat.le_add_left _ _) hB

end Selection

/-- Equation (upper-ranks) with no division, in natural numbers. -/
theorem rank_excess (h : IsFamily v) (e : A) :
    (∑ i, ((projectors (v i) e).rank - Fintype.card A)) +
      Fintype.card R * (Fintype.card A - 1) ≤
      (Fintype.card A - 1) * (Fintype.card A - 1) := by
  have hp : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨e⟩
  have hsum : (∑ i, ((projectors (v i) e).rank - Fintype.card A)) +
      Fintype.card R * Fintype.card A = ∑ i, (projectors (v i) e).rank := by
    conv_lhs =>
      rhs
      rw [← card_univ, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (rank_ge h i e))
  have hr : Fintype.card R * (Fintype.card A - 1) + Fintype.card R =
      Fintype.card R * Fintype.card A := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  have := rank_budget h e
  omega

end QuantumLatin.Rank
