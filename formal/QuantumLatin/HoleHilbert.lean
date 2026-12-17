module

public import QuantumLatin.HoleSeparation
public import QuantumLatin.Hilbert

/-!
# Hilbert-space semantics of an incomplete family

A system is a basis of a specified orthogonal complement precisely when
adjoining the standard basis of the missing summand gives a basis of the
whole space. On an extra line we adjoin the extra axes. For the product
basis we adjoin exactly the tensors indexed by the blank square.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

open scoped TensorProduct Classical

namespace Hole

variable {X J V : Type}

/-- Complete a partially specified family with prescribed vectors at the
omitted indices. -/
def augment (p : J → Prop) (v w : J → V) (x : J) : V := if p x then v x else w x

section Basis
variable [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem isBasis_iff {v : J → V} (size : Fintype.card J = Module.finrank ℂ V) :
    IsBasis v ↔ (∀ x, inner ℂ (v x) (v x) = 1) ∧
      ∀ x y, inner ℂ (v x) (v y) ≠ 0 → x = y := by
  constructor
  · rintro ⟨B, rfl⟩
    have H := orthonormal_iff_ite.mp B.orthonormal
    exact ⟨fun x => by rw [H, ite_eq_left rfl],
      fun x y h => by by_contra e; exact h ((H x y).trans (ite_eq_right e))⟩
  · rintro ⟨diag, off⟩
    have hon : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro x y
      split
      · subst y
        exact diag x
      · exact not_ne_iff.mp (mt (off x y) (by assumption))
    have top := hon.linearIndependent.span_eq_top_of_card_eq_finrank' size
    exact ⟨OrthonormalBasis.mk hon top.ge, OrthonormalBasis.coe_mk hon top.ge⟩

/-- Conditions equivalent to adjoining the missing axes. In particular
the mixed inner products vanish, including all missing tensor directions. -/
structure Complement (p : J → Prop) (v w : J → V) : Prop where
  unit : ∀ x, p x → inner ℂ (v x) (v x) = 1
  off : ∀ x y, p x → p y → inner ℂ (v x) (v y) ≠ 0 → x = y
  cross : ∀ x y, p x → ¬ p y → inner ℂ (w y) (v x) = 0

theorem augment_iff (p : J → Prop) (v w : J → V)
    (size : Fintype.card J = Module.finrank ℂ V)
    (diag : ∀ a, inner ℂ (w a) (w a) = 1)
    (off : ∀ a b, inner ℂ (w a) (w b) ≠ 0 → a = b) :
    IsBasis (augment p v w) ↔ Complement p v w := by
  rw [isBasis_iff size]
  simp only [augment]
  constructor
  · rintro ⟨d, o⟩
    refine ⟨fun x hx => ?_, fun x y hx hy h => ?_, fun x y hx hy => ?_⟩
    · simpa only [ite_eq_left hx] using d x
    · exact o x y (by rwa [ite_eq_left hx, ite_eq_left hy])
    · by_contra h
      have e := o y x (by rwa [ite_eq_right hy, ite_eq_left hx])
      exact hy (e.symm ▸ hx)
  · intro H
    constructor
    · intro x
      split
      · exact H.unit x (by assumption)
      · exact diag x
    · intro x y
      by_cases hx : p x <;> by_cases hy : p y
      · rw [ite_eq_left hx, ite_eq_left hy]
        exact H.off x y hx hy
      · rw [ite_eq_left hx, ite_eq_right hy]
        exact fun h => (h (inner_eq_zero_symm.mp (H.cross x y hx hy))).elim
      · rw [ite_eq_right hx, ite_eq_left hy]
        exact fun h => (h (H.cross y x hy hx)).elim
      · rw [ite_eq_right hx, ite_eq_right hy]
        exact off x y

end Basis

variable [Fintype X]

/-- The standard axis vector, with value one in the indicated coordinate. -/
def standard (a : X) : Space X := WithLp.toLp 2 (axis a)

theorem standard_inner (a : X) (v : Space X) : inner ℂ (standard a) v = v a := by
  rw [PiLp.inner_apply]
  simp [standard, axis, RCLike.inner_apply]

theorem standard_unit (a : X) : inner ℂ (standard a) (standard a) = 1 := by
  rw [standard_inner]
  simp [standard, axis]

theorem standard_off (a b : X) (h : inner ℂ (standard a) (standard b) ≠ 0) : a = b := by
  rw [standard_inner] at h
  by_contra e
  exact h (by simp [standard, axis, e])

theorem line_iff (p : X → Prop) (v : X → Space X) :
    IsBasis (augment p v standard) ↔ Complement p v standard :=
  augment_iff _ _ _ (by simp [Space]) standard_unit standard_off

def tensorAxis (x : X × X) : Space X ⊗[ℂ] Space X :=
  standard x.1 ⊗ₜ[ℂ] standard x.2

theorem tensor_iff (p : X × X → Prop) (v : X × X → Space X ⊗[ℂ] Space X) :
    IsBasis (augment p v tensorAxis) ↔ Complement p v tensorAxis := by
  apply augment_iff _ _ _ (by rw [Module.finrank_tensorProduct]; simp [Space])
  · intro x
    rw [tensorAxis, TensorProduct.inner_tmul, standard_unit, standard_unit, one_mul]
  · intro x y h
    rw [tensorAxis, tensorAxis, TensorProduct.inner_tmul, mul_ne_zero_iff] at h
    exact Prod.ext (standard_off _ _ h.1) (standard_off _ _ h.2)

end Hole

variable {R A E : Type} [Fintype A] [Fintype E]

/-- Orthonormal bases of the full spaces after adjoining exactly the
missing orthonormal coordinates. Values of `v` on blank cells are ignored. -/
structure IsIncompleteFamily (v : R → Hole.Cell A E → Space (A ⊕ E)) : Prop where
  row : ∀ i r, IsBasis (Hole.augment (fun c => Hole.Present (r,c))
    (fun c => v i (r,c)) Hole.standard)
  col : ∀ i c, IsBasis (Hole.augment (fun r => Hole.Present (r,c))
    (fun r => v i (r,c)) Hole.standard)
  pair : ∀ i j, i ≠ j → IsBasis (Hole.augment Hole.Present
    (fun x => v i x ⊗ₜ[ℂ] v j x) Hole.tensorAxis)
  ray : ∀ i x y (z : ℂ), Hole.Present x → Hole.Present y → v i x = z • v i y → x = y
  nz : ∀ i x, Hole.Present x → Fintype.card E = 1 → (fun a : A => v i x (.inl a)) ≠ 0

theorem Hole.inner_coordinates {X : Type} [Fintype X] (x y : Space X) :
    inner ℂ x y = bracket (fun a => x a) (fun a => y a) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [RCLike.inner_apply, mul_comm]
  rfl

namespace Incomplete

variable (Q : Incomplete R A E)

def state (i : R) (x : Hole.Cell A E) : Space (A ⊕ E) := WithLp.toLp 2 (Q.vec i x)

theorem inner_state (i : R) (x y : Hole.Cell A E) :
    inner ℂ (Q.state i x) (Q.state i y) = bracket (Q.vec i x) (Q.vec i y) :=
  Hole.inner_coordinates _ _

/-- All three basis assertions with genuine complex tensor products. -/
theorem as_family : IsIncompleteFamily Q.state := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i r
    apply (Hole.line_iff _ _).mpr
    refine ⟨fun c hc => (Q.inner_state i _ _).trans (Q.unit i _ hc), ?_, ?_⟩
    · intro c d hc hd h
      rw [inner_state] at h
      exact congrArg Prod.snd (Q.row i _ _ hc hd rfl h)
    · intro c d hc hd
      rw [Hole.standard_inner]
      obtain ⟨hr, hd'⟩ := not_not.mp hd
      cases d with
      | inl a => exact (Hole.not_extra_inl a hd').elim
      | inr e => exact not_ne_iff.mp (fun h => (Q.hit i _ hc e h).1 hr)
  · intro i c
    apply (Hole.line_iff _ _).mpr
    refine ⟨fun r hr => (Q.inner_state i _ _).trans (Q.unit i _ hr), ?_, ?_⟩
    · intro r s hr hs h
      rw [inner_state] at h
      exact congrArg Prod.fst (Q.col i _ _ hr hs rfl h)
    · intro r s hr hs
      rw [Hole.standard_inner]
      obtain ⟨hs', hc⟩ := not_not.mp hs
      cases s with
      | inl a => exact (Hole.not_extra_inl a hs').elim
      | inr e => exact not_ne_iff.mp (fun h => (Q.hit i _ hr e h).2 hc)
  · intro i j hij
    apply (Hole.tensor_iff _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [TensorProduct.inner_tmul, inner_state, inner_state, Q.unit i x hx, Q.unit j x hx, one_mul]
    · intro x y hx hy h
      rw [TensorProduct.inner_tmul, inner_state, inner_state, mul_ne_zero_iff] at h
      exact Q.pair i j x y hx hy hij h.1 h.2
    · rintro x ⟨a | e, b | f⟩ hx hy
      · exact (hy (Hole.present_left _ _)).elim
      · exact (hy (Hole.present_left _ _)).elim
      · exact (hy (Hole.present_right _ _)).elim
      · rw [Hole.tensorAxis, TensorProduct.inner_tmul, Hole.standard_inner, Hole.standard_inner]
        by_contra h
        obtain ⟨hi, hj⟩ := mul_ne_zero_iff.mp h
        exact hij (Q.unique i j _ hx e f hi hj)
  · intro i x y z hx hy h
    exact Q.ray i x y z hx hy (fun a => congrArg (fun u : Space (A ⊕ E) => u a) h)
  · exact fun i x hx he => Q.nz i x hx he

end Incomplete

namespace IsIncompleteFamily

variable {v : R → Hole.Cell A E → Space (A ⊕ E)}

/-- Conversely, the omitted standard vectors force both support
conditions. No extra vanishing hypotheses on the coordinates are needed. -/
def coordinates (H : IsIncompleteFamily v) : Incomplete R A E where
  vec i x a := v i x a
  unit i x hx := (Hole.inner_coordinates _ _).symm.trans
    (((Hole.line_iff _ _).mp (H.row i x.1)).unit x.2 hx)
  ray i x y z hx hy h := H.ray i x y z hx hy (PiLp.ext h)
  row i x y hx hy e h := by
    rcases x with ⟨r,c⟩
    rcases y with ⟨s,d⟩
    change r = s at e
    subst s
    exact Prod.ext rfl (((Hole.line_iff _ _).mp (H.row i r)).off c d hx hy
      (by rwa [Hole.inner_coordinates]))
  col i x y hx hy e h := by
    rcases x with ⟨r,c⟩
    rcases y with ⟨s,d⟩
    change c = d at e
    subst d
    exact Prod.ext (((Hole.line_iff _ _).mp (H.col i c)).off r s hx hy
      (by rwa [Hole.inner_coordinates])) rfl
  pair i j x y hx hy hij h k := by
    apply ((Hole.tensor_iff _ _).mp (H.pair i j hij)).off x y hx hy
    rw [TensorProduct.inner_tmul, Hole.inner_coordinates, Hole.inner_coordinates]
    exact mul_ne_zero h k
  nz i x hx he := H.nz i x hx he
  hit i x hx e h := by
    constructor
    · intro hr
      have hh := ((Hole.line_iff _ _).mp (H.row i x.1)).cross x.2 (.inr e)
        hx (fun p => p ⟨hr, trivial⟩)
      rw [Hole.standard_inner] at hh
      exact h hh
    · intro hc
      have hh := ((Hole.line_iff _ _).mp (H.col i x.2)).cross x.1 (.inr e)
        hx (fun p => p ⟨trivial, hc⟩)
      rw [Hole.standard_inner] at hh
      exact h hh
  unique i j x hx e f h k := by
    by_contra hij
    have hh := ((Hole.tensor_iff _ _).mp (H.pair i j hij)).cross x (.inr e, .inr f)
      hx (Hole.not_present e f)
    rw [Hole.tensorAxis, TensorProduct.inner_tmul, Hole.standard_inner, Hole.standard_inner] at hh
    exact mul_ne_zero h k hh

end IsIncompleteFamily

/-- The incomplete coordinate predicate and the Hilbert-space formulation
with the same dimensions are equivalent. -/
theorem I.iff_hilbert {m d : ℕ} : I R m d ↔ 2 ≤ m ∧
    ∃ v : R → Hole.Cell (Fin m) (Fin d) → Space (Fin m ⊕ Fin d), IsIncompleteFamily v := by
  constructor
  · rintro ⟨hm, ⟨Q⟩⟩
    exact ⟨hm, Q.state, Q.as_family⟩
  · rintro ⟨hm, v, H⟩
    exact ⟨hm, ⟨H.coordinates⟩⟩

end QuantumLatin
