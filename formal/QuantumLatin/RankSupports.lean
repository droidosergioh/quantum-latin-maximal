module

public import QuantumLatin.RankProjectors

/-!
# Supports in a row basis and the number of small entries
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Module Submodule

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

def supp (x : A × A → Space A) (e : A) (s : A × A) : Finset A :=
  univ.filter fun a => inner ℂ (x (e,a)) (x s) ≠ 0

lemma mem_supp {x : A × A → Space A} {e a : A} {s : A × A} :
    a ∈ supp x e s ↔ inner ℂ (x (e,a)) (x s) ≠ 0 := by
  simp [supp]

lemma supp_expansion (h : IsFamily v) (i : R) (e : A) (s : A × A) :
    ∑ a ∈ supp (v i) e s, inner ℂ (v i (e,a)) (v i s) • v i (e,a) = v i s := by
  obtain ⟨B,hB⟩ := h.1 i e
  have H := B.sum_repr' (v i s)
  rw [hB] at H
  unfold supp
  rw [sum_filter_of_ne]
  · exact H
  exact fun a _ ha hz => ha (by rw [hz, zero_smul])

lemma supp_min (h : IsFamily v) (i : R) {e : A} {s : A × A} (hne : s.1 ≠ e) :
    2 ≤ (supp (v i) e s).card := by
  have H := supp_expansion h i e s
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero (H.trans_ne (entry_ne h i s))
  by_contra ht
  have hn : 0 < (supp (v i) e s).card := card_pos.mpr ⟨a,ha⟩
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (supp (v i) e s).card = 1 by omega)
  rw [hb,sum_singleton] at H
  exact hne (congrArg Prod.fst (h.2.2.2 i s (e,b) _ H.symm))

lemma supp_budget [Fintype R] (h : IsFamily v) {e : A} {s : A × A} (hne : s.1 ≠ e) :
    ∑ i, (supp (v i) e s).card ≤ Fintype.card A - 1 := by
  classical
  have dis : (↑(univ : Finset R) : Set R).PairwiseDisjoint (fun i => supp (v i) e s) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a hi hj
    exact mem_supp.mp hj (pair_orth h hij (s := (e,a)) (t := s)
      (fun he => hne (congrArg Prod.fst he.symm)) (mem_supp.mp hi))
  have sub : univ.biUnion (fun i => supp (v i) e s) ⊆ univ.erase s.2 := by
    intro a ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    refine mem_erase.mpr ⟨fun he => ?_, mem_univ _⟩
    exact mem_supp.mp hi (col_orth h i (fun H => hne (congrArg Prod.fst H.symm)) he)
  rw [← card_biUnion dis]
  simpa only [card_erase_of_mem (mem_univ s.2), card_univ] using card_le_card sub

variable [DecidableEq A]

def offRow (e : A) : Finset (A × A) := (univ.erase e) ×ˢ univ

lemma mem_offRow {s : A × A} {e : A} : s ∈ offRow e ↔ s.1 ≠ e := by
  simp [offRow]

lemma card_offRow (e : A) : (offRow e).card = Fintype.card A * (Fintype.card A - 1) := by
  rw [offRow, card_product, card_erase_of_mem (mem_univ e), card_univ, Nat.mul_comm]

/-- Off-row cells with at most `k` nonzero coordinates. -/
def small (x : A × A → Space A) (e : A) (k : ℕ) : Finset (A × A) :=
  (offRow e).filter fun s => (supp x e s).card ≤ k

lemma mem_small {x : A × A → Space A} {s : A × A} {e : A} {k : ℕ} :
    s ∈ small x e k ↔ s.1 ≠ e ∧ (supp x e s).card ≤ k := by
  simp only [small, mem_filter, mem_offRow]

lemma small_two (h : IsFamily v) (i : R) {s : A × A} {e : A} (hs : s ∈ small (v i) e 2) :
    (supp (v i) e s).card = 2 := by
  obtain ⟨hne,hk⟩ := mem_small.mp hs
  exact le_antisymm hk (supp_min h i hne)

/-- An integral version of the small-support fraction, valid even when
the lower bound on that fraction is nonpositive. -/
theorem small_total [Fintype R] (h : IsFamily v) (e : A) (k : ℕ) :
    Fintype.card A * (Fintype.card A - 1) * (Fintype.card R * (k + 1)) ≤
      Fintype.card A * (Fintype.card A - 1) * (Fintype.card A - 1) +
        (k - 1) * ∑ i, (small (v i) e k).card := by
  have cell (s) (hs : s ∈ offRow e) :
      Fintype.card R * (k + 1) ≤ Fintype.card A - 1 +
        ∑ i, if (supp (v i) e s).card ≤ k then k - 1 else 0 := by
    have H (i : R) : k + 1 ≤ (supp (v i) e s).card +
        if (supp (v i) e s).card ≤ k then k - 1 else 0 := by
      have := supp_min h i (mem_offRow.mp hs)
      split <;> omega
    have L := sum_le_sum (s := univ) (fun i _ => H i)
    rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at L
    exact L.trans (Nat.add_le_add_right (supp_budget h (mem_offRow.mp hs)) _)
  have L := sum_le_sum cell
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, card_offRow, sum_comm] at L
  refine L.trans_eq ?_
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  rfl

end QuantumLatin.Rank
