module

public import QuantumLatin.Core

/-! Relabeling preserves both notions of orthogonality and distinctness. -/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R A B : Type} {n : ℕ}

def Latin.relabel (L : Latin R A) (e : A ≃ B) : Latin R B where
  sym i x := e (L.sym i (e.symm x.1, e.symm x.2))
  row i _x _y h k := (e.symm.prodCongr e.symm).injective
    (L.row i _ _ (congrArg e.symm h) (e.injective k))
  col i _x _y h k := (e.symm.prodCongr e.symm).injective
    (L.col i _ _ (congrArg e.symm h) (e.injective k))
  pair i j _x _y h k l := (e.symm.prodCongr e.symm).injective
    (L.pair i j _ _ h (e.injective k) (e.injective l))

theorem Latin.certify [Fintype A] (L : Latin R A) (h : Fintype.card A = n) : C R n :=
  ⟨L.relabel (Fintype.equivFinOfCardEq h)⟩

def C.on [Fintype A] (L : C R n) (h : Fintype.card A = n) : Latin R A :=
  L.some.relabel (Fintype.equivFinOfCardEq h).symm

variable [Fintype A] [Fintype B]

theorem bracket_relabel (e : B ≃ A) (v w : A → ℂ) :
    bracket (fun a => v (e a)) (fun a => w (e a)) = bracket v w :=
  e.sum_comp (fun a => star (v a) * w a)

def Maximal.relabel (Q : Maximal R A) (e : A ≃ B) : Maximal R B where
  vec i x a := Q.vec i (e.symm x.1, e.symm x.2) (e.symm a)
  unit i x := (bracket_relabel e.symm _ _).trans (Q.unit i _)
  ray i x y z h := by
    apply (e.symm.prodCongr e.symm).injective
    apply Q.ray i _ _ z
    intro a
    obtain ⟨b, rfl⟩ := e.symm.surjective a
    exact h b
  row i x y h k := by
    rw [bracket_relabel] at k
    exact (e.symm.prodCongr e.symm).injective
      (Q.row i _ _ (congrArg e.symm h) k)
  col i x y h k := by
    rw [bracket_relabel] at k
    exact (e.symm.prodCongr e.symm).injective
      (Q.col i _ _ (congrArg e.symm h) k)
  pair i j x y h k l := by
    rw [bracket_relabel] at k l
    exact (e.symm.prodCongr e.symm).injective (Q.pair i j _ _ h k l)

theorem Maximal.certify (Q : Maximal R A) (h : Fintype.card A = n) : M R n :=
  ⟨Q.relabel (Fintype.equivFinOfCardEq h)⟩

def M.on (Q : M R n) (h : Fintype.card A = n) : Maximal R A :=
  Q.some.relabel (Fintype.equivFinOfCardEq h).symm

end QuantumLatin
