module

public import QuantumLatin.RankCoordinates
public import QuantumLatin.RankMass

/-!
# Covering small entries by coordinate subspaces

The row entry itself appears in every subspace, and is subtracted
before summing the bounds for the covering family.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module

private lemma sum_cover {I J : Type} (S : Finset I) (T : Finset J)
    (p : J → I → Prop) [∀ j, DecidablePred (p j)]
    (f : I → ℝ) (hf : ∀ s, 0 ≤ f s) (hcov : ∀ s ∈ S, ∃ t ∈ T, p t s)
    (b : ℝ) (hb : ∀ t ∈ T, ∑ s ∈ S with p t s, f s ≤ b) :
    ∑ s ∈ S, f s ≤ T.card * b := by
  calc
    _ ≤ ∑ t ∈ T, ∑ s ∈ S with p t s, f s := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro s hs
      obtain ⟨t,ht,hps⟩ := hcov s hs
      have H := single_le_sum (f := fun u => if p u s then f s else 0)
        (fun _ _ => ite_nonneg (hf s) le_rfl) ht
      rwa [ite_eq_left hps] at H
    _ ≤ ∑ _t ∈ T, b := sum_le_sum hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
  {v : R → A × A → Space A}

local notation "q" => ((Fintype.card A : ℝ) / (Fintype.card R + 1))

private lemma after_subtract (h : IsFamily v) (i : R) (e a : A) (hq : 1 ≤ q)
    (d : ℕ) (W : Submodule ℂ (Space A)) (ha : v i (e,a) ∈ W)
    (hd : finrank ℂ W ≤ d + 1) (S : Finset (A × A)) (hne : (e,a) ∉ S)
    (hs : ∀ s ∈ S, v i s ∈ W) :
    ∑ s ∈ S, wt (v i (e,a)) (v i s) ≤ q ^ d - 1 := by
  have hp := finrank_mono ((span_singleton_le_iff_mem _ _).mpr ha)
  rw [finrank_span_singleton (entry_ne h i _)] at hp
  have H := upper_mass h i hp W rfl _ ha (insert (e,a) S) (by
    intro s hsm
    rcases mem_insert.mp hsm with rfl|hs'
    · exact ha
    exact hs s hs')
  change (∑ s ∈ insert (e,a) S, wt (v i (e,a)) (v i s)) ≤ _ at H
  rw [sum_insert hne, wt_self (norm_entry h _ _), norm_entry h, one_pow, mul_one] at H
  have HH := H.trans (pow_le_pow_right₀ hq (show finrank ℂ W - 1 ≤ d by omega))
  linarith

/-- Use the entire coordinate space. This also handles `g = 0`. -/
theorem mass_growth (h : IsFamily v) (i : R) (e a : A) (hq : 1 ≤ q) (k : ℕ) :
    coordMass (v i) e a (small (v i) e k) ≤
      q ^ growth (v i) e a (small (v i) e k) - 1 :=
  after_subtract h i e a hq _ _ (coord_mem _ _ _ _)
    (dim_coordSpace h i e a _).le _ (not_hit _ _ _ _) (fun _ hs => hit_mem hs)

/-- For `k-1 ≤ g`, there are at most `g.choose (k-1)` subspaces to use. -/
theorem mass_cover (h : IsFamily v) (i : R) (e a : A) (hq : 1 ≤ q) (k : ℕ)
    (hg : k - 1 ≤ growth (v i) e a (small (v i) e k)) :
    coordMass (v i) e a (small (v i) e k) ≤
      ((growth (v i) e a (small (v i) e k)).choose (k - 1) : ℝ) * (q ^ (k - 1) - 1) := by
  let S := small (v i) e k
  let V := coordSpace (v i) e a S
  let H := hits (v i) e a S
  obtain ⟨T,ht,hc,hsep⟩ := choose_coords h i e a V (coord_mem _ _ _ _)
  have he : T.card = growth (v i) e a S := by
    exact Nat.add_right_cancel (hc.trans (dim_coordSpace h i e a S))
  let p (U : Finset A) (s : A × A) := supp (v i) e s ∩ T ⊆ U
  have hcov (s) (hs : s ∈ H) : ∃ U ∈ powersetCard (k - 1) T, p U s := by
    obtain ⟨hm,ha⟩ := mem_filter.mp hs
    have hu : supp (v i) e s ∩ T ⊆ (supp (v i) e s).erase a := by
      intro b hb
      obtain ⟨hbs,hbt⟩ := mem_inter.mp hb
      exact mem_erase.mpr ⟨fun hba => ht (hba ▸ hbt), hbs⟩
    have hl := card_le_card hu
    rw [card_erase_of_mem ha] at hl
    have hn := hl.trans (Nat.sub_le_sub_right (mem_small.mp hm).2 1)
    obtain ⟨U,hu1,hu2,hu3⟩ := exists_subsuperset_card_eq
      (inter_subset_right (s₁ := supp (v i) e s) (s₂ := T)) hn (he.symm ▸ hg)
    exact ⟨U,mem_powersetCard.mpr ⟨hu2,hu3⟩,hu1⟩
  have hub (U) (hu : U ∈ powersetCard (k - 1) T) :
      ∑ s ∈ H with p U s, wt (v i (e,a)) (v i s) ≤ q ^ (k - 1) - 1 := by
    have hd := slice_dim hsep U
    rw [(mem_powersetCard.mp hu).2] at hd
    apply after_subtract h i e a hq _ (coordSlice (v i) e V T U)
      (slice_coord h i (coord_mem _ _ _ _) ht U) hd
    · exact fun hz => not_hit _ _ _ _ (mem_filter.mp hz).1
    intro s hs
    obtain ⟨hm,hp⟩ := mem_filter.mp hs
    exact slice_mem (hit_mem hm) hp
  have HB := sum_cover H (powersetCard (k - 1) T) p
    (fun s => wt (v i (e,a)) (v i s)) (fun _ => wt_nonneg _ _) hcov _ hub
  rw [card_powersetCard, he] at HB
  exact HB

end QuantumLatin.Rank
