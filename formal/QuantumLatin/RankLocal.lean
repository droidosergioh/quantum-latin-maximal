module

public import QuantumLatin.RankSupports

/-!
# Dimension and mass attached to one row coordinate

For a set of cells `S`, apply its projectors to the row vector at
coordinate `a`. Only cells using that coordinate can contribute.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Module Submodule

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

private def applyAt (x : A × A → Space A) (e a : A) :
    (A × A → ℂ) →ₗ[ℂ] Space A where
  toFun F := ∑ b, F (b,a) • x (e,b)
  map_add' F G := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' z F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private lemma applyAt_proj (h : IsFamily v) (i : R) (e a : A) (s : A × A) :
    applyAt (v i) e a ((projectors (v i) e).col s) =
      inner ℂ (v i s) (v i (e,a)) • v i s := by
  obtain ⟨B,hB⟩ := h.1 i e
  have H := B.sum_repr' (v i s)
  rw [hB] at H
  change (∑ b, (projectors (v i) e).col s (b,a) • v i (e,b)) = _
  calc
    _ = inner ℂ (v i s) (v i (e,a)) •
          ∑ b, inner ℂ (v i (e,b)) (v i s) • v i (e,b) := by
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro b _
      rw [proj_col, mul_comm, mul_smul]
    _ = _ := by rw [H]

variable [DecidableEq A]

/-- Cells of `S` using coordinate `a`. -/
def hits (x : A × A → Space A) (e a : A) (S : Finset (A × A)) : Finset (A × A) :=
  S.filter fun s => a ∈ supp x e s

/-- The subspace `V_a` from the several-coordinate argument. -/
def coordSpace (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :
    Submodule ℂ (Space A) :=
  span ℂ (x '' (↑(insert (e,a) (hits x e a S)) : Set (A × A)))

def growth (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :=
  finrank ℂ (coordSpace x e a S) - 1

def coordMass (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :=
  ∑ s ∈ hits x e a S, wt (x (e,a)) (x s)

lemma coord_mem (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :
    x (e,a) ∈ coordSpace x e a S :=
  subset_span (Set.mem_image_of_mem x (show (e,a) ∈ insert (e,a) (hits x e a S) from
    mem_insert_self _ _))

lemma hit_mem {x : A × A → Space A} {e a : A} {S : Finset (A × A)} {s : A × A}
    (hs : s ∈ hits x e a S) : x s ∈ coordSpace x e a S :=
  subset_span (Set.mem_image_of_mem x (show s ∈ insert (e,a) (hits x e a S) from
    mem_insert_of_mem hs))

lemma dim_coordSpace (h : IsFamily v) (i : R) (e a : A) (S : Finset (A × A)) :
    finrank ℂ (coordSpace (v i) e a S) = growth (v i) e a S + 1 := by
  have H := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (coord_mem (v i) e a S))
  rw [finrank_span_singleton (entry_ne h i _)] at H
  exact (Nat.sub_add_cancel H).symm

/-- A spanning set of projectors, with the whole row allowed for free,
suffices to span the coordinate space after application at `a`. -/
private lemma coordSpace_le (h : IsFamily v) (i : R) (e a : A) (S B : Finset (A × A))
    (hsp : ∀ s ∈ S, (projectors (v i) e).col s ∈ span ℂ
      ((projectors (v i) e).col '' (Set.range (Prod.mk e) ∪ (B : Set (A × A))))) :
    coordSpace (v i) e a S ≤ coordSpace (v i) e a B := by
  let W := coordSpace (v i) e a B
  let P := (projectors (v i) e).col
  let L := applyAt (v i) e a
  let U := Set.range (Prod.mk e) ∪ (B : Set (A × A))
  have sub : (span ℂ (P '' U)).map L ≤ W := by
    rw [map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    change applyAt (v i) e a ((projectors (v i) e).col t) ∈ W
    rw [applyAt_proj h]
    rcases ht with ⟨b,rfl⟩|ht
    · by_cases he : b = a
      · subst b
        exact W.smul_mem _ (coord_mem _ _ _ _)
      rw [row_inner_zero h i e he, zero_smul]
      exact W.zero_mem
    by_cases hz : inner ℂ (v i t) (v i (e,a)) = 0
    · rw [hz, zero_smul]
      exact W.zero_mem
    exact W.smul_mem _ (hit_mem (mem_filter.mpr ⟨ht,mem_supp.mpr (mt inner_eq_zero_symm.mp hz)⟩))
  apply span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  rcases mem_insert.mp hs with rfl|hs
  · exact coord_mem _ _ _ _
  obtain ⟨hm,hz⟩ := mem_filter.mp hs
  have hn : inner ℂ (v i s) (v i (e,a)) ≠ 0 := mt inner_eq_zero_symm.mp (mem_supp.mp hz)
  have H : applyAt (v i) e a (P s) ∈ W := sub ⟨P s,hsp s hm,rfl⟩
  rw [applyAt_proj h] at H
  exact (W.smul_mem_iff hn).mp H

private lemma dim_le_hits (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :
    finrank ℂ (coordSpace x e a S) ≤ (hits x e a S).card + 1 := by
  classical
  unfold coordSpace
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans (card_image_le.trans (card_insert_le _ _))

private lemma count_hits (x : A × A → Space A) (e : A) (S : Finset (A × A)) :
    ∑ a, (hits x e a S).card = ∑ s ∈ S, (supp x e s).card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

/-- Summing the increments in dimension costs at most `k` for each
projector added to the prescribed row. -/
theorem growth_budget (h : IsFamily v) (i : R) (e : A) (k : ℕ) :
    ∑ a, growth (v i) e a (small (v i) e k) ≤
      k * ((projectors (v i) e).rank - Fintype.card A) := by
  let S := small (v i) e k
  obtain ⟨B,hB,hc,hsp⟩ := select_projectors h i e S
  have H (a) : growth (v i) e a S ≤ (hits (v i) e a B).card := by
    have H' := (finrank_mono (coordSpace_le h i e a S B hsp)).trans (dim_le_hits _ _ _ _)
    rw [dim_coordSpace h] at H'
    exact Nat.le_of_succ_le_succ H'
  calc
    _ ≤ ∑ a, (hits (v i) e a B).card := sum_le_sum (fun a _ => H a)
    _ = ∑ s ∈ B, (supp (v i) e s).card := count_hits _ _ _
    _ ≤ ∑ _s ∈ B, k := sum_le_sum (fun s hs => (mem_small.mp (hB hs)).2)
    _ = k * B.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left k (by omega)

lemma coordMass_nonneg (x : A × A → Space A) (e a : A) (S : Finset (A × A)) :
    0 ≤ coordMass x e a S := sum_nonneg (fun _ _ => wt_nonneg _ _)

lemma coordMass_sum (h : IsFamily v) (i : R) (e : A) (S : Finset (A × A)) :
    ∑ a, coordMass (v i) e a S = (S.card : ℝ) := by
  have expand (a) : coordMass (v i) e a S = ∑ s ∈ S, wt (v i (e,a)) (v i s) := by
    unfold coordMass hits
    exact sum_filter_of_ne fun s _ hn => mem_supp.mpr fun hz => hn (wt_zero hz)
  simp_rw [expand]
  rw [sum_comm]
  have one (s) : ∑ a, wt (v i (e,a)) (v i s) = 1 := by
    simp_rw [wt_comm _ (v i s)]
    rw [basis_sum (h.1 i e), norm_entry h, one_pow]
  simp [one]

lemma not_hit (x : A × A → Space A) (e a : A) (k : ℕ) :
    (e,a) ∉ hits x e a (small x e k) :=
  fun hs => (mem_small.mp (mem_filter.mp hs).1).1 rfl

lemma coordMass_lt (h : IsFamily v) (i : R) (e a : A) (k : ℕ) :
    coordMass (v i) e a (small (v i) e k) < Fintype.card A := by
  let S := hits (v i) e a (small (v i) e k)
  have H : ∑ s ∈ insert (e,a) S, wt (v i (e,a)) (v i s) ≤
      ∑ s, wt (v i (e,a)) (v i s) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => wt_nonneg _ _)
  rw [sum_insert (not_hit _ _ _ _), wt_self (norm_entry h _ _), grid_sum h, norm_entry h,
    one_pow, mul_one] at H
  exact lt_of_lt_of_le (lt_one_add _) H

end QuantumLatin.Rank
