module

public import QuantumLatin.RankMass
public import QuantumLatin.RankSupports

/-!
# The upper bound from two-coordinate entries
-/

@[expose] public section
noncomputable section

namespace QuantumLatin
open Finset Module Submodule

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

namespace Rank

private lemma plane (h : IsFamily v) (i : R) (e : A) (U : Finset A) :
    ∃ W : Submodule ℂ (Space A), finrank ℂ W = U.card ∧
      (∀ a ∈ U, v i (e,a) ∈ W) ∧ (∀ s, supp (v i) e s ⊆ U → v i s ∈ W) := by
  let W := span ℂ (Set.range fun a : U => v i (e,a))
  have hm (a) (ha : a ∈ U) : v i (e,a) ∈ W :=
    subset_span (Set.mem_range_self (f := fun a : U => v i (e,a)) ⟨a,ha⟩)
  refine ⟨W, ?_, hm, ?_⟩
  · obtain ⟨B,hB⟩ := h.1 i e
    have H := B.orthonormal.linearIndependent.comp (Subtype.val : U → A) Subtype.val_injective
    rw [hB] at H
    exact (finrank_span_eq_card H).trans (Fintype.card_coe U)
  intro s hs
  rw [← supp_expansion h i e s]
  exact W.sum_mem fun a ha => W.smul_mem _ (hm a (hs ha))

private lemma proj_ne {x : A × A → Space A} {e a b : A} {s : A × A} :
    (projectors x e).col s (a,b) ≠ 0 ↔ a ∈ supp x e s ∧ b ∈ supp x e s := by
  rw [proj_col, mul_ne_zero_iff, mem_supp, mem_supp]
  exact and_congr_right (fun _ => not_congr inner_eq_zero_symm)

private lemma span_zero {I : Type} {S : Set (I → ℂ)} (p : I)
    (hz : ∀ f ∈ S, f p = 0) {g : I → ℂ} (hg : g ∈ span ℂ S) : g p = 0 := by
  induction hg using span_induction with
  | mem f hf => exact hz f hf
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy, add_zero]
  | smul z x _ hx => simp only [Pi.smul_apply, hx, smul_zero]

variable [DecidableEq A]

/-- At each off-diagonal position used by a two-coordinate column,
some added column must also be nonzero. -/
private lemma two_cover (h : IsFamily v) (i : R) (e : A) :
    ∃ B : Finset (A × A), B ⊆ small (v i) e 2 ∧
      B.card ≤ (projectors (v i) e).rank - Fintype.card A ∧
      ∀ s ∈ small (v i) e 2, ∃ t ∈ B, supp (v i) e s = supp (v i) e t := by
  obtain ⟨B,hB,hc,hsp⟩ := select_projectors h i e (small (v i) e 2)
  refine ⟨B,hB,by omega,?_⟩
  intro s hs
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (small_two h i hs)
  have hn : (projectors (v i) e).col s (a,b) ≠ 0 := proj_ne.mpr (by simp [he])
  by_contra ht
  apply hn
  refine span_zero (a,b) ?_ (hsp s hs)
  rintro _ ⟨t,htm,rfl⟩
  by_contra hne
  obtain ⟨ha,hb⟩ := proj_ne.mp hne
  rcases htm with ⟨d,rfl⟩ | htb
  · have had : a = d := by
      by_contra hh
      exact mem_supp.mp ha (row_inner_zero h i e hh)
    subst d
    exact mem_supp.mp hb (row_inner_zero h i e hab.symm)
  refine ht ⟨t,htb,eq_of_subset_of_card_le ?_ ?_⟩
  · rw [he]
    exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  · rw [small_two h i (hB htb), small_two h i hs]

variable [Fintype R]

private lemma off_plane (h : IsFamily v) (i : R) (e : A)
    (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) < 3)
    {U : Finset A} (hu : U.card = 2) (S : Finset (A × A))
    (hs : ∀ s ∈ S, s.1 ≠ e ∧ supp (v i) e s = U) : S.card ≤ 3 := by
  obtain ⟨W,hw,hm,hmem⟩ := plane h i e U
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hu
  have ha : (e,a) ∉ S := fun ha => (hs _ ha).1 rfl
  have hb : (e,b) ∉ S := fun hb => (hs _ hb).1 rfl
  have hne : (e,a) ∉ insert (e,b) S := by simp [hab,ha]
  have H := plane_count h i hq W (hw.trans hu) (insert (e,a) (insert (e,b) S)) (by
    intro s hsm
    rcases mem_insert.mp hsm with rfl|hs'
    · exact hm a (by simp [he])
    rcases mem_insert.mp hs' with rfl|hs''
    · exact hm b (by simp [he])
    exact hmem s (hs s hs'').2.subset)
  rw [card_insert_of_notMem hne, card_insert_of_notMem hb] at H
  omega

theorem two_count (h : IsFamily v) (i : R) (e : A)
    (hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) < 3) :
    (small (v i) e 2).card ≤ 3 * ((projectors (v i) e).rank - Fintype.card A) := by
  obtain ⟨B,hB,hc,hcov⟩ := two_cover h i e
  let T (t : A × A) := (small (v i) e 2).filter fun s => supp (v i) e s = supp (v i) e t
  have hsub : small (v i) e 2 ⊆ B.biUnion T := by
    intro s hs
    obtain ⟨t,ht,he⟩ := hcov s hs
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hs,he⟩⟩
  have hT (t) (ht : t ∈ B) : (T t).card ≤ 3 := by
    apply off_plane h i e hq (small_two h i (hB ht))
    intro s hs
    obtain ⟨hsm,he⟩ := mem_filter.mp hs
    exact ⟨(mem_small.mp hsm).1, he⟩
  calc
    _ ≤ (B.biUnion T).card := card_le_card hsub
    _ ≤ ∑ t ∈ B, (T t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ B, 3 := sum_le_sum hT
    _ = 3 * B.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

private lemma finish_two {n r B D : ℕ} (hn : 2 ≤ n) (hr : n < 3 * r)
    (lo : n * (n - 1) * (r * 3) ≤ n * (n - 1) * (n - 1) + B)
    (hi : B ≤ 3 * D) (budget : D + r * (n - 1) ≤ (n - 1) * (n - 1)) : False := by
  let m := n - 1
  have hm : 0 < m := by unfold m; omega
  have hm' : m ≤ n := Nat.sub_le _ _
  have gap : m + 2 ≤ 3 * r := by unfold m; omega
  have H := Nat.mul_le_mul_left (n * m) gap
  have G := Nat.mul_le_mul_left m gap
  change n * m * (r * 3) ≤ n * m * m + B at lo
  change D + r * m ≤ m * m at budget
  linarith only [hm, H, G, lo, hi, budget, Nat.mul_le_mul_right m hm']

end Rank

open Rank

/-- The rank upper bound. Only the released family axioms and order
at least two are required. The index type of the family may be empty. -/
theorem upper_rank [Fintype R] [Nontrivial A] (h : IsFamily v) :
    3 * Fintype.card R ≤ Fintype.card A := by
  classical
  by_contra! hr
  have hq : (Fintype.card A : ℝ) / (Fintype.card R + 1) < 3 := by
    apply (div_lt_iff₀ (by positivity : 0 < (Fintype.card R : ℝ) + 1)).mpr
    have hr' : (Fintype.card A : ℝ) < 3 * Fintype.card R := by exact_mod_cast hr
    linarith
  obtain ⟨e⟩ := (inferInstance : Nonempty A)
  have lo := small_total h e 2
  rw [show 2 - 1 = 1 from rfl, one_mul] at lo
  have hi := sum_le_sum (s := univ) (fun i _ => two_count h i e hq)
  rw [← mul_sum] at hi
  exact Rank.finish_two Fintype.one_lt_card hr lo hi (rank_excess h e)

/-- Coordinate version for the released existence predicate. -/
theorem upper_rank_M [Fintype R] {n : ℕ} (hn : 2 ≤ n) (h : M R n) :
    3 * Fintype.card R ≤ n := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
  simpa only [Fintype.card_fin] using upper_rank h.some.as_family

end QuantumLatin
