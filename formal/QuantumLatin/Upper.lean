module

public import QuantumLatin.Hilbert

/-! # A support bound on the number of squares -/

@[expose] public section

namespace QuantumLatin

open scoped TensorProduct
open Finset
variable {A R : Type} [Fintype A] [Fintype R]

/-- At each of the other rows, orthogonality leaves disjoint sets of
columns for the different outputs. Distinct rays require at least two
columns per output. -/
theorem upper [Nontrivial A] {v : R → A × A → Space A} (h : IsFamily v) :
    2 * Fintype.card R ≤ Fintype.card A - 1 := by
  classical
  obtain ⟨r,s,hrs⟩ := exists_pair_ne A
  let c := r
  let S (i : R) := univ.filter (fun d => inner ℂ (v i (s,d)) (v i (r,c)) ≠ 0)
  have mem (i : R) (d : A) :
      d ∈ S i ↔ inner ℂ (v i (s,d)) (v i (r,c)) ≠ 0 := by simp [S]
  obtain ⟨rows,cols,pairs,rays⟩ := h
  have two (i : R) : 2 ≤ (S i).card := by
    obtain ⟨B,hB⟩ := rows i s
    have rep := B.sum_repr (v i (r,c))
    simp_rw [OrthonormalBasis.repr_apply_apply, hB] at rep
    have nz : v i (r,c) ≠ 0 := by
      obtain ⟨D,hD⟩ := rows i r
      simpa only [hD] using D.orthonormal.ne_zero c
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero (show
        ∑ d, inner ℂ (v i (s,d)) (v i (r,c)) • v i (s,d) ≠ 0 by rw [rep]; exact nz)
    have am : a ∈ S i := (mem i a).mpr (fun e => ha (by rw [e, zero_smul]))
    by_contra ht
    have one : (S i).card ≤ 1 := by omega
    rw [sum_eq_single_of_mem a (mem_univ a)] at rep
    · exact hrs (congrArg Prod.fst (rays i (r,c) (s,a) _ rep.symm))
    · intro d _ hd
      have zero := not_ne_iff.mp (mt (mem i d).mpr
        (fun dm => hd (card_le_one.mp one d dm a am)))
      rw [zero, zero_smul]
  have dis : (↑(univ : Finset R) : Set R).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro d hi hj
    obtain ⟨D,hD⟩ := pairs i j hij
    have h := D.orthonormal.inner_eq_zero
      (show (s,d) ≠ (r,c) from fun e => hrs (congrArg Prod.fst e.symm))
    simp only [hD, TensorProduct.inner_tmul] at h
    exact mul_ne_zero ((mem i d).mp hi) ((mem j d).mp hj) h
  have sub : univ.biUnion S ⊆ univ.erase c := by
    intro d hd
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hd
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro dc
    subst d
    obtain ⟨D,hD⟩ := cols i c
    have h := D.orthonormal.inner_eq_zero (Ne.symm hrs)
    rw [hD] at h
    exact (mem i c).mp hi h
  calc
    2 * Fintype.card R = ∑ _i : R, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (S i).card := sum_le_sum (fun i _ => two i)
    _ = (univ.biUnion S).card := (card_biUnion dis).symm
    _ ≤ (univ.erase c).card := card_le_card sub
    _ = Fintype.card A - 1 := by rw [card_erase_of_mem (mem_univ c), card_univ]

end QuantumLatin
