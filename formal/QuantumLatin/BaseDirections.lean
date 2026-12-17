module

public import QuantumLatin.BaseRadix
public import QuantumLatin.BaseBlocks

/-! # Checked difference permutations for affine arrays

For the three small fields used inside order 74 we only need the
difference permutations and the zero column. No field axioms are
assumed for a table of products.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

variable {G X : Type} [Fintype G]

namespace Radix

def elements (r : Radix G) : List G := (List.range r.q).map r.read

theorem mem_elements (r : Radix G) (x : G) : x ∈ r.elements :=
  List.mem_map.mpr ⟨r.index x,List.mem_range.mpr (r.bound _),r.inverse _⟩

theorem distinct (r : Radix G) : r.elements.Nodup := by
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj e
  exact (r.number i (List.mem_range.mp hi)).symm.trans
    ((congrArg r.index e).trans (r.number j (List.mem_range.mp hj)))

def slopes (r : Radix G) {d : ℕ} (h : d ≤ r.q) : Fin d ↪ G where
  toFun i := r.read i.val
  inj' i j e := Fin.ext ((r.number _ (i.isLt.trans_le h)).symm.trans
    ((congrArg r.index e).trans (r.number _ (j.isLt.trans_le h))))

end Radix

variable [AddCommGroup G]

/-- Every pair of distinct directions has a difference permutation. -/
structure Directions (f : G → G → G) : Prop where
  zero : ∀ c, f c 0 = 0
  perm : ∀ c d, c ≠ d → Function.Injective (fun y => f c y - f d y)

def directionTest [DecidableEq G] (r : Radix G) (f : G → G → G) : Bool :=
  r.elements.all fun c => decide (f c 0 = 0) && r.elements.all fun d =>
    if c = d then true else fresh r.index 0 (r.elements.map fun y => f c y - f d y)

theorem direction_sound [DecidableEq G] {r : Radix G} {f : G → G → G}
    (pass : directionTest r f = true) : Directions f := by
  have h (c : G) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp pass c (r.mem_elements c))
  refine ⟨fun c => of_decide_eq_true (h c).1,?_⟩
  intro c d cd x y e
  have p := List.all_eq_true.mp (h c).2 d (r.mem_elements d)
  rw [ite_eq_right cd] at p
  have u := (fresh_sound _ _ _ p).1
  exact (List.nodup_map_iff_inj_on r.distinct).mp u x (r.mem_elements x) y (r.mem_elements y) e

namespace Directions

variable {f : G → G → G} (D : Directions f)

include D

omit [Fintype G] in
/-- The dual difference permutation determines the direction of a secant. -/
theorem dual {x y : G} (ne : x ≠ y) : Function.Injective (fun c => f c x - f c y) := by
  intro c d e
  by_contra cd
  apply ne
  apply D.perm c d cd
  rw [sub_eq_sub_iff_add_eq_add] at e ⊢
  exact e.trans (add_comm _ _)

/-- Solve an arbitrary projection of the affine word `x - c*y`. -/
theorem solve {c d : G} (ne : c ≠ d) (a b : G) :
    ∃ x y, x - f c y = a ∧ x - f d y = b := by
  obtain ⟨y,e⟩ := Finite.surjective_of_injective (D.perm d c ne.symm) (a-b)
  refine ⟨a + f c y,y,add_sub_cancel_right _ _,?_⟩
  change f d y - f c y = a - b at e
  rw [sub_eq_sub_iff_add_eq_add] at e
  exact sub_eq_iff_eq_add.mpr (e.symm.trans (add_comm _ _))

omit [Fintype G] in
theorem recover {c d : G} (ne : c ≠ d) {x y z t : G}
    (h : x - f c y = z - f c t) (k : x - f d y = z - f d t) : x = z ∧ y = t := by
  have eq := congrArg₂ (· - ·) h k
  rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left] at eq
  have e := D.perm d c ne.symm eq
  subst t
  exact ⟨sub_left_inj.mp h,rfl⟩

/-- Embed the affine words into a block. Distinct slopes ensure separation.
Setting y = 0 produces all constant words. -/
def array {d : ℕ} {p : X → Prop} (c : Fin d ↪ G) (e : G ≃ {x // p x}) :
    BlockArray p d where
  word w := ∃ x y, ∀ i, w i = (e (x - f (c i) y)).val
  inside w hw i := by
    obtain ⟨x,y,h⟩ := hw
    rw [h i]
    exact (e _).property
  diag x hx := by
    refine ⟨e.symm ⟨x,hx⟩,0,?_⟩
    intro i
    rw [D.zero,sub_zero,e.apply_symm_apply]
  cover i j ij x y hx hy := by
    obtain ⟨a,b,u,v⟩ := D.solve (c.injective.ne ij) (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩)
    refine ⟨fun k => (e (a - f (c k) b)).val,⟨a,b,fun _ => rfl⟩,?_,?_⟩
    · dsimp only
      rw [u,e.apply_symm_apply]
    · dsimp only
      rw [v,e.apply_symm_apply]
  sep i j ij w z hw hz h k := by
    obtain ⟨x,y,hw⟩ := hw
    obtain ⟨a,b,hz⟩ := hz
    rw [hw i,hz i] at h
    rw [hw j,hz j] at k
    obtain ⟨rfl,rfl⟩ := D.recover (c.injective.ne ij)
      (e.injective (Subtype.ext h)) (e.injective (Subtype.ext k))
    exact funext fun l => (hw l).trans (hz l).symm

end Directions

end QuantumLatin.ClassicalBase
