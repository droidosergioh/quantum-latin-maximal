module

public import QuantumLatin.RankLocal

/-!
# Restricting to independent coordinates on a subspace
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

/-- Values on the chosen coordinates determine a vector of `W`. -/
def separates (x : A × A → Space A) (e : A) (W : Submodule ℂ (Space A)) (T : Finset A) :=
  ∀ z ∈ W, (∀ b ∈ T, inner ℂ (x (e,b)) z = 0) → z = 0

lemma dim_of_separates {x : A × A → Space A} {e : A} {W : Submodule ℂ (Space A)}
    {T : Finset A} (ht : separates x e W T) : finrank ℂ W ≤ T.card := by
  let L : W →ₗ[ℂ] (T → ℂ) := {
    toFun := fun z b => inner ℂ (x (e,b)) (z : Space A)
    map_add' := fun u w => by ext b; simp [inner_add_right]
    map_smul' := fun c u => by ext b; simp [inner_smul_right] }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext (ht _ z.property fun b hb => congrFun hz (⟨b,hb⟩ : T))
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

omit [Fintype A] in
private lemma vanish {W : Submodule ℂ (Space A)} (z : W) {S : Set (Dual ℂ W)}
    (hz : ∀ f ∈ S, f z = 0) {g : Dual ℂ W} (hg : g ∈ span ℂ S) : g z = 0 := by
  induction hg using span_induction with
  | mem f hf => exact hz f hf
  | zero => rfl
  | add x y _ _ hx hy => simp only [LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => simp only [LinearMap.smul_apply, hx, smul_zero]

variable [DecidableEq A]

/-- Extend the coordinate at `a` to a basis of the restricted dual.
The remaining coordinates are returned as a finset `T`. -/
theorem choose_coords (h : IsFamily v) (i : R) (e a : A)
    (W : Submodule ℂ (Space A)) (ha : v i (e,a) ∈ W) :
    ∃ T : Finset A, a ∉ T ∧ T.card + 1 = finrank ℂ W ∧
      separates (v i) e W (insert a T) := by
  classical
  let f (b : A) : Dual ℂ W := (innerSL ℂ (v i (e,b))).toLinearMap.domRestrict W
  have hn : f a ≠ 0 := by
    intro hz
    have H : inner ℂ (v i (e,a)) (v i (e,a)) = 0 :=
      DFunLike.congr_fun hz (⟨v i (e,a),ha⟩ : W)
    exact one_ne_zero ((row_inner h i e a).symm.trans H)
  have hl : LinearIndepOn ℂ f {a} := (linearIndepOn_singleton_iff ℂ).mpr hn
  obtain ⟨J,_,hj,hsp,hi⟩ := exists_linearIndepOn_extension hl (Set.subset_univ _)
  have haj : a ∈ J.toFinset := Set.mem_toFinset.mpr (hj (Set.mem_singleton _))
  have hs : separates (v i) e W J.toFinset := by
    intro z hz hzero
    have all (b : A) : inner ℂ (v i (e,b)) z = 0 := by
      change f b (⟨z,hz⟩ : W) = 0
      refine vanish _ ?_ (hsp (Set.mem_image_of_mem f (Set.mem_univ b)))
      rintro _ ⟨c,hc,rfl⟩
      exact hzero c (Set.mem_toFinset.mpr hc)
    obtain ⟨B,hB⟩ := h.1 i e
    have H := B.sum_repr' z
    rw [hB] at H
    simpa only [all, zero_smul, sum_const_zero] using H.symm
  have hc : J.toFinset.card ≤ finrank ℂ W := by
    rw [Set.toFinset_card, ← Subspace.dual_finrank_eq]
    exact LinearIndependent.fintype_card_le_finrank hi
  refine ⟨J.toFinset.erase a, notMem_erase _ _, ?_, ?_⟩
  · rw [card_erase_of_mem haj, Nat.sub_add_cancel (card_pos.mpr ⟨a,haj⟩)]
    exact le_antisymm hc (dim_of_separates hs)
  rw [insert_erase haj]
  exact hs

/-- Set to zero all the coordinates of `T` outside `U`. -/
def coordSlice (x : A × A → Space A) (e : A) (W : Submodule ℂ (Space A))
    (T U : Finset A) : Submodule ℂ (Space A) where
  carrier := {z | z ∈ W ∧ ∀ b ∈ T, b ∉ U → inner ℂ (x (e,b)) z = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ _ => inner_zero_right _⟩
  add_mem' := fun {y z} hy hz => ⟨W.add_mem hy.1 hz.1, fun b hb hu => by
    rw [inner_add_right, hy.2 b hb hu, hz.2 b hb hu, add_zero]⟩
  smul_mem' := fun c _ hz => ⟨W.smul_mem c hz.1, fun b hb hu => by
    rw [inner_smul_right, hz.2 b hb hu, mul_zero]⟩

omit [DecidableEq A] in
lemma slice_coord (h : IsFamily v) (i : R) {e a : A} {W : Submodule ℂ (Space A)}
    (ha : v i (e,a) ∈ W) {T : Finset A} (ht : a ∉ T) (U : Finset A) :
    v i (e,a) ∈ coordSlice (v i) e W T U :=
  ⟨ha,fun _ hb _ => row_inner_zero h i e (fun he => ht (he ▸ hb))⟩

lemma slice_dim {x : A × A → Space A} {e a : A} {W : Submodule ℂ (Space A)}
    {T : Finset A} (ht : separates x e W (insert a T)) (U : Finset A) :
    finrank ℂ (coordSlice x e W T U) ≤ U.card + 1 := by
  refine le_trans (dim_of_separates (x := x) (e := e) (T := insert a U) ?_)
    (card_insert_le _ _)
  intro z hz hz'
  refine ht _ hz.1 (fun b hb => ?_)
  rcases mem_insert.mp hb with rfl|hb'
  · exact hz' _ (mem_insert_self _ _)
  by_cases hu : b ∈ U
  · exact hz' b (mem_insert_of_mem hu)
  exact hz.2 b hb' hu

lemma slice_mem {x : A × A → Space A} {e : A} {W : Submodule ℂ (Space A)}
    {T U : Finset A} {s : A × A} (hs : x s ∈ W) (hu : supp x e s ∩ T ⊆ U) :
    x s ∈ coordSlice x e W T U :=
  ⟨hs, fun _ hb hne => not_ne_iff.mp fun hn =>
    hne (hu (mem_inter.mpr ⟨mem_supp.mpr hn,hb⟩))⟩

end QuantumLatin.Rank
