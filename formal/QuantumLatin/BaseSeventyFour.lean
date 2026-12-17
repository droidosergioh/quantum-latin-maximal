module

public import QuantumLatin.BasePlane
public import QuantumLatin.BaseSmallDirections

/-! # The 74-point array from the punctured plane of order nine

The construction works for any subset of the parabola. The explicit
choice in order74 removes the points with first label 0 through 6.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase.Order74
open Plane

variable (S : Finset K9)

def kept : Finset (K9 × K9) := Finset.univ \ S.image (par mul9)

theorem kept_card : Fintype.card ↥(kept S) = 81 - S.card := by
  have inj : Function.Injective (par mul9) := fun _ _ h => congrArg Prod.fst h
  rw [Fintype.card_coe,kept,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective S inj,Finset.card_univ,Fintype.card_prod,r9.card]
  rfl

abbrev block (l : Line K9) (x : ↥(kept S)) : Prop := height mul9 l.1 x.val = l.2

theorem design (x y : ↥(kept S)) (ne : x ≠ y) : ∃! l, block S l x ∧ block S l y :=
  through dir9 x.val y.val (fun e => ne (Subtype.ext e))

def restrictEquiv (l : Line K9) :
    {x // block S l x} ≃ ↥(points mul9 l \ S.image (par mul9)) where
  toFun x := ⟨x.val.val,Finset.mem_sdiff.mpr
    ⟨mem_points.mpr x.property,(Finset.mem_sdiff.mp x.val.property).2⟩⟩
  invFun x := ⟨⟨x.val,Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp x.property).2⟩⟩,
      mem_points.mp (Finset.mem_sdiff.mp x.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sizes (l : Line K9) :
    7 ≤ Fintype.card {x // block S l x} ∧ Fintype.card {x // block S l x} ≤ 9 := by
  rw [Fintype.card_congr (restrictEquiv S l),Fintype.card_coe]
  have h := Finset.card_sdiff_add_card_inter (points mul9 l) (S.image (par mul9))
  have small := loss dir9 secant9 S l
  have size : (points mul9 l).card = 9 := (Plane.card _ _).trans r9.card
  omega

noncomputable def full : BlockArray (fun _ : ↥(kept S) => True) 6 :=
  BlockArray.glue (B := block S)
    (fun l => smallArray (block S l) (sizes S l).1 (sizes S l).2) (design S)

theorem punctured : C (Fin 4) (81 - S.card) := (full S).certify (kept_card S)

/-- Digits 0,1,2,3,4,5,6 in the polynomial basis used by order74. -/
def firstSeven : Finset K9 :=
  Finset.univ.image (r9.slopes (by decide : 7 ≤ r9.q))

theorem seven : firstSeven.card = 7 := by
  rw [firstSeven,Finset.card_image_of_injective _ (Function.Embedding.injective _),
    Finset.card_univ,Fintype.card_fin]

end ClassicalBase.Order74

open ClassicalBase.Order74

theorem c4_74 : C (Fin 4) 74 := by
  have h := punctured firstSeven
  rw [seven] at h
  exact h

end QuantumLatin
