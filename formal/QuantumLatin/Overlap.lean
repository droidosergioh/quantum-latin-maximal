module

public import QuantumLatin.Degrees

/-! # A strict upper bound from simultaneous row and column expansions -/

@[expose] public section

noncomputable section
namespace QuantumLatin
open scoped TensorProduct
open Finset
variable {A R : Type} [Fintype A] [Fintype R]

namespace Overlap

def mass (x y : Space A) : ℝ := ‖inner ℂ y x‖ ^ 2

lemma mass_ne {x y : Space A} : mass x y ≠ 0 ↔ inner ℂ y x ≠ 0 := by
  simp [mass]

section Lines
variable [DecidableEq A] {v : A → Space A} {x : Space A} {c : A}

private lemma norm_sum (basis : IsBasis v) (hx : ‖x‖ = 1)
    (hz : inner ℂ (v c) x = 0) :
    ∑ d ∈ univ.erase c, mass x (v d) = 1 := by
  obtain ⟨B,hB⟩ := basis
  have t := B.sum_sq_norm_inner_right x
  rw [hB,hx,one_pow] at t
  rw [sum_erase_eq_sub (mem_univ c)]
  simp only [mass,t,hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow, sub_zero]

private lemma expansion (basis : IsBasis v) (hz : inner ℂ (v c) x = 0) :
    ∑ d ∈ (univ.erase c).filter (fun d => mass x (v d) ≠ 0),
        inner ℂ (v d) x • v d = x := by
  obtain ⟨B,hB⟩ := basis
  have rep := B.sum_repr x
  simp_rw [OrthonormalBasis.repr_apply_apply,hB] at rep
  rw [sum_filter_of_ne, sum_erase_eq_sub (mem_univ c), rep, hz, zero_smul, sub_zero]
  intro d _ hd
  exact mass_ne.mpr (fun z => hd (by rw [z,zero_smul]))

private lemma minimum (basis : IsBasis v) (hx : x ≠ 0)
    (hz : inner ℂ (v c) x = 0) (different : ∀ a (z : ℂ), x ≠ z • v a) :
    2 ≤ degree (univ.erase c) (fun d => mass x (v d)) := by
  let s := (univ.erase c).filter (fun d => mass x (v d) ≠ 0)
  have ex : ∑ d ∈ s, inner ℂ (v d) x • v d = x := expansion basis hz
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero (show
      ∑ d ∈ s, inner ℂ (v d) x • v d ≠ 0 from ex.trans_ne hx)
  change 2 ≤ s.card
  by_contra ht
  have h : s.card = 1 := by have := card_pos.mpr ⟨a,ha⟩; omega
  obtain ⟨b,hb⟩ := card_eq_one.mp h
  rw [hb,sum_singleton] at ex
  exact different b _ ex.symm

/-- If a two-term expansion uses a specified entry, its other
term represents the ray of the residual vector. -/
private lemma two_terms (basis : IsBasis v) (hz : inner ℂ (v c) x = 0)
    {d : A} (hd : d ∈ univ.erase c) (hne : mass x (v d) ≠ 0)
    (deg : degree (univ.erase c) (fun u => mass x (v u)) = 2) :
    ∃ b : A, b ≠ d ∧ ∃ z : ℂ, z ≠ 0 ∧
        x = inner ℂ (v d) x • v d + z • v b := by
  let s := (univ.erase c).filter (fun u => mass x (v u) ≠ 0)
  have dm : d ∈ s := mem_filter.mpr ⟨hd,hne⟩
  have h : (s.erase d).card = 1 := by
    rw [card_erase_of_mem dm,show s.card = 2 from deg]
  obtain ⟨b,hb⟩ := card_eq_one.mp h
  obtain ⟨hbd,hbs⟩ := mem_erase.mp (show b ∈ s.erase d by rw [hb]; simp)
  have ex : ∑ u ∈ s, inner ℂ (v u) x • v u = x := expansion basis hz
  refine ⟨b,hbd,inner ℂ (v b) x,mass_ne.mp (mem_filter.mp hbs).2,?_⟩
  rw [← add_sum_erase _ _ dm,hb,sum_singleton] at ex
  exact ex.symm

end Lines

variable {v : A × A → Space A}

def weight (v : A × A → Space A) (c a b : A) := mass (v (c,c)) (v (a,b))

theorem single [DecidableEq A] [Nontrivial A]
    (rows : ∀ a, IsBasis (fun b => v (a,b))) (cols : ∀ b, IsBasis (fun a => v (a,b)))
    (rays : ∀ x y (z : ℂ), v x = z • v y → x = y) (c : A) :
    5 * (univ.erase c).card <
      2 * ∑ a ∈ univ.erase c, degree (univ.erase c) (weight v c a) := by
  let x := v (c,c)
  have hx : ‖x‖ = 1 := by
    obtain ⟨B,hB⟩ := rows c
    simpa only [hB] using B.orthonormal.norm_eq_one c
  have nx : x ≠ 0 := fun h => one_ne_zero (show (1:ℝ) = 0 by rw [← hx,h,norm_zero])
  have rv (a) (ha : a ∈ univ.erase c) : inner ℂ (v (a,c)) x = 0 := by
    obtain ⟨B,hB⟩ := cols c
    simpa only [hB] using B.orthonormal.inner_eq_zero (mem_erase.mp ha).1
  have cv (b) (hb : b ∈ univ.erase c) : inner ℂ (v (c,b)) x = 0 := by
    obtain ⟨B,hB⟩ := rows c
    simpa only [hB] using B.orthonormal.inner_eq_zero (mem_erase.mp hb).1
  have rm (a) (ha : a ∈ univ.erase c) : 2 ≤ degree (univ.erase c) (weight v c a) :=
    minimum (rows a) nx (rv a ha) (fun b z he =>
      (mem_erase.mp ha).1 (congrArg Prod.fst (rays (c,c) (a,b) z he).symm))
  have cm (b) (hb : b ∈ univ.erase c) :
      2 ≤ degree (univ.erase c) (fun a => weight v c a b) :=
    minimum (cols b) nx (cv b hb) (fun a z he =>
      (mem_erase.mp hb).1 (congrArg Prod.snd (rays (c,c) (a,b) z he).symm))
  refine degree_bound _ ?_ _ (fun i _ j _ => sq_nonneg _) ?_ ?_ rm cm ?_
  · rw [card_erase_of_mem (mem_univ c),card_univ]
    have := Fintype.one_lt_card (α := A)
    omega
  · intro a ha
    exact norm_sum (rows a) hx (rv a ha)
  · intro b hb
    exact norm_sum (cols b) hx (cv b hb)
  intro a ha b hb h
  have la := rm a ha
  have lb := cm b hb
  by_contra ht
  have ra : degree (univ.erase c) (weight v c a) = 2 := by omega
  have cb : degree (univ.erase c) (fun a => weight v c a b) = 2 := by omega
  obtain ⟨d,hdb,z,hz,ex⟩ := two_terms (rows a) (rv a ha) hb h ra
  obtain ⟨e,_,w,_,ey⟩ := two_terms (cols b) (cv b hb) ha h cb
  have same : z • v (a,d) = w • v (e,b) := add_left_cancel (ex.symm.trans ey)
  have prop : v (a,d) = (z⁻¹ * w) • v (e,b) := by
    rw [mul_smul,← same,inv_smul_smul₀ hz]
  exact hdb (congrArg Prod.snd (rays (a,d) (e,b) _ prop))

end Overlap

open Overlap

/-- The nonzero positions for different outputs are disjoint.
Combining this with the strict degree bound gives the family bound. -/
theorem upper_strict [Nontrivial A] {v : R → A × A → Space A} (h : IsFamily v) :
    5 * Fintype.card R < 2 * (Fintype.card A - 1) := by
  classical
  have card : 1 < Fintype.card A := Fintype.one_lt_card
  cases isEmpty_or_nonempty R with
  | inl he =>
    have : Fintype.card R = 0 := Fintype.card_eq_zero
    omega
  | inr ne =>
    obtain ⟨c⟩ := (inferInstance : Nonempty A)
    let s := univ.erase c
    have sc : s.card = Fintype.card A - 1 := by
      rw [show s = univ.erase c from rfl,card_erase_of_mem (mem_univ c),card_univ]
    obtain ⟨rows,cols,pairs,rays⟩ := h
    let d (i : R) a := degree s (weight (v i) c a)
    have loc (a) (ha : a ∈ s) : ∑ i, d i a ≤ s.card := by
      let S (i : R) := s.filter (fun b => weight (v i) c a b ≠ 0)
      have hd : (↑(univ : Finset R) : Set R).PairwiseDisjoint S := by
        intro i _ j _ hij
        apply disjoint_left.mpr
        intro b hi hj
        have ei : inner ℂ (v i (a,b)) (v i (c,c)) ≠ 0 := mass_ne.mp (mem_filter.mp hi).2
        have ej : inner ℂ (v j (a,b)) (v j (c,c)) ≠ 0 := mass_ne.mp (mem_filter.mp hj).2
        obtain ⟨B,hB⟩ := pairs i j hij
        have val := B.orthonormal.inner_eq_zero (show (a,b) ≠ (c,c) from
          fun eq => (mem_erase.mp ha).1 (congrArg Prod.fst eq))
        rw [hB,TensorProduct.inner_tmul] at val
        exact mul_ne_zero ei ej val
      have sub : univ.biUnion S ⊆ s := by
        intro b hb
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
        exact (mem_filter.mp hi).1
      change ∑ i, (S i).card ≤ s.card
      rw [← card_biUnion hd]
      exact card_le_card sub
    rw [← sc]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le s.card)
    calc
      5 * Fintype.card R * s.card = ∑ _i : R, 5 * s.card := by
        rw [sum_const,card_univ,smul_eq_mul,Nat.mul_comm 5 (Fintype.card R),Nat.mul_assoc]
      _ < ∑ i : R, 2 * ∑ a ∈ s, d i a :=
        sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
          Overlap.single (rows i) (cols i) (rays i) c)
      _ = 2 * ∑ a ∈ s, ∑ i, d i a := by rw [← mul_sum,sum_comm]
      _ ≤ 2 * (s.card * s.card) := by
        apply Nat.mul_le_mul_left
        simpa [smul_eq_mul] using sum_le_sum loc
      _ = 2 * s.card * s.card := by rw [Nat.mul_assoc]

end QuantumLatin
