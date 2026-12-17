module

public import QuantumLatin.Transport

/-! # Gluing arrays with constant diagonals on a pairwise balanced design

An array is given here by its set of words. Each ordered two-column
projection has a unique word over each ordered pair of block symbols.
All constants are required, so equal letters in two columns force the
entire word to be constant. Consequently constants may be shared by
different blocks, and every nonconstant word belongs to a unique block.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

variable {X I : Type} {d k n : ℕ}

structure BlockArray (p : X → Prop) (d : ℕ) where
  word : (Fin d → X) → Prop
  inside : ∀ w, word w → ∀ i, p (w i)
  diag : ∀ x, p x → word (fun _ => x)
  cover : ∀ i j, i ≠ j → ∀ x y, p x → p y → ∃ w, word w ∧ w i = x ∧ w j = y
  sep : ∀ i j, i ≠ j → ∀ w z, word w → word z → w i = z i → w j = z j → w = z

namespace BlockArray

theorem at_diag {p : X → Prop} (D : BlockArray p d)
    {i j : Fin d} (ij : i ≠ j) {w} (hw : D.word w) (h : w i = w j) :
    w = fun _ => w i :=
  D.sep i j ij w _ hw (D.diag _ (D.inside _ hw i)) rfl h.symm

variable {B : I → X → Prop} (D : ∀ b, BlockArray (B b) d)

def joined (w : Fin d → X) : Prop := (∃ x, w = fun _ => x) ∨ ∃ b, (D b).word w

theorem joined_diag {i j : Fin d} (ij : i ≠ j) {w} (hw : joined D w) (h : w i = w j) :
    w = fun _ => w i := by
  rcases hw with ⟨x,rfl⟩|⟨b,hb⟩
  · rfl
  · exact (D b).at_diag ij hb h

theorem joined_off {i j : Fin d} {w} (hw : joined D w) (h : w i ≠ w j) :
    ∃ b, (D b).word w := by
  rcases hw with ⟨x,rfl⟩|hb
  · exact False.elim (h rfl)
  · exact hb

/-- Only the common diagonal words are identified. -/
def glue (design : ∀ x y, x ≠ y → ∃! b, B b x ∧ B b y) :
    BlockArray (fun _ : X => True) d where
  word := joined D
  inside _ _ _ := trivial
  diag x _ := .inl ⟨x,rfl⟩
  cover i j ij x y _ _ := by
    by_cases h : x = y
    · exact ⟨fun _ => x,.inl ⟨x,rfl⟩,rfl,h⟩
    obtain ⟨b,⟨hx,hy⟩,_⟩ := design x y h
    obtain ⟨w,hw,hi,hj⟩ := (D b).cover i j ij x y hx hy
    exact ⟨w,.inr ⟨b,hw⟩,hi,hj⟩
  sep i j ij w z hw hz e f := by
    by_cases h : w i = w j
    · have h' : z i = z j := e.symm.trans (h.trans f)
      exact (joined_diag D ij hw h).trans
        ((congrArg (fun x _ => x) e).trans (joined_diag D ij hz h').symm)
    have h' : z i ≠ z j := fun r => h (e.trans (r.trans f.symm))
    obtain ⟨a,ha⟩ := joined_off D hw h
    obtain ⟨b,hb⟩ := joined_off D hz h'
    have eq : a = b := (design _ _ h).unique
      ⟨(D a).inside _ ha i,(D a).inside _ ha j⟩
      ⟨e.symm ▸ (D b).inside _ hb i,f.symm ▸ (D b).inside _ hb j⟩
    subst b
    exact (D a).sep i j ij _ _ ha hb e f

/-- Take the first two letters as the cell address. -/
theorem certify [Fintype X] (U : BlockArray (fun _ : X => True) (k+2))
    (size : Fintype.card X = n) : C (Fin k) n := by
  have ne : (0 : Fin (k+2)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (k+1))).symm
  have ex (p : X × X) := U.cover 0 1 ne p.1 p.2 trivial trivial
  let w (p : X × X) := Classical.choose (ex p)
  have hw (p : X × X) : U.word (w p) ∧ w p 0 = p.1 ∧ w p 1 = p.2 :=
    Classical.choose_spec (ex p)
  have inj : Function.Injective w := by
    intro x y he
    exact Prod.ext ((hw x).2.1.symm.trans ((congrFun he 0).trans (hw y).2.1))
      ((hw x).2.2.symm.trans ((congrFun he 1).trans (hw y).2.2))
  have one (i : Fin k) : (1 : Fin (k+2)) ≠ i.succ.succ :=
    fun e => i.succ_ne_zero (Fin.succ_inj.mp e.symm)
  suffices Nonempty (Latin (Fin k) X) from this.some.certify size
  refine ⟨⟨fun i x => w x i.succ.succ,?_,?_,?_⟩⟩
  · intro i x y a b
    exact inj (U.sep 0 _ i.succ.succ_ne_zero.symm _ _ (hw x).1 (hw y).1
      ((hw x).2.1.trans (a.trans (hw y).2.1.symm)) b)
  · intro i x y a b
    exact inj (U.sep 1 _ (one i) _ _ (hw x).1 (hw y).1
      ((hw x).2.2.trans (a.trans (hw y).2.2.symm)) b)
  · intro i j x y h a b
    have ne' : i.succ.succ ≠ j.succ.succ := by simpa only [ne_eq,Fin.succ_inj] using h
    exact inj (U.sep _ _ ne' _ _ (hw x).1 (hw y).1 a b)

end BlockArray

end QuantumLatin.ClassicalBase
