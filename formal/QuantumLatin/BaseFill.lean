module

public import QuantumLatin.HoleTransport

/-! # Filling a single classical hole on the given alphabet -/

@[expose] public section

namespace QuantumLatin.ClassicalBase
open Hole

variable {R A E : Type} {v s : ℕ}

def embed (z : E × E) : Cell A E := (.inr z.1,.inr z.2)

theorem location (x : Cell A E) : Present x ∨ ∃ z, x = embed z := by
  rcases x with ⟨a|e,b|f⟩
  · exact .inl (present_left _ _)
  · exact .inl (present_left _ _)
  · exact .inl (present_right _ _)
  · exact .inr ⟨(e,f),rfl⟩

variable (L : IncompleteLatin R A E) (D : Latin R E)

def fillSym (i : R) (x : Cell A E) : A ⊕ E :=
  match x with
  | (.inr a,.inr b) => .inr (D.sym i (a,b))
  | _ => L.sym i x

theorem fill_present {x : Cell A E} (p : Present x) (i : R) :
    fillSym L D i x = L.sym i x := by
  rcases x with ⟨a|e,b|f⟩ <;> first | rfl | exact False.elim (not_present e f p)

theorem fill_hole (i : R) (z : E × E) : fillSym L D i (embed z) = .inr (D.sym i z) := rfl

theorem cross {i : R} {x : Cell A E} {z : E × E} (p : Present x)
    (h : fillSym L D i x = fillSym L D i (embed z)) : Extra (L.sym i x) := by
  rw [fill_present L D p,fill_hole] at h
  rw [h]
  exact extra_inr _

/-- On a mixed comparison, an extra output on the present cell forces
both address letters to be ordinary. Two distinct outputs cannot be extra. -/
def filled : Latin R (A ⊕ E) where
  sym := fillSym L D
  row i x y r h := by
    rcases location x with p|⟨a,rfl⟩ <;> rcases location y with q|⟨b,rfl⟩
    · rw [fill_present L D p,fill_present L D q] at h
      exact L.row i x y p q r h
    · exact False.elim ((L.hit i _ p (cross L D p h)).1 (r.symm ▸ extra_inr _))
    · exact False.elim ((L.hit i _ q (cross L D q h.symm)).1 (r ▸ extra_inr _))
    · exact congrArg embed (D.row i a b (Sum.inr.inj r) (Sum.inr.inj h))
  col i x y c h := by
    rcases location x with p|⟨a,rfl⟩ <;> rcases location y with q|⟨b,rfl⟩
    · rw [fill_present L D p,fill_present L D q] at h
      exact L.col i x y p q c h
    · exact False.elim ((L.hit i _ p (cross L D p h)).2 (c.symm ▸ extra_inr _))
    · exact False.elim ((L.hit i _ q (cross L D q h.symm)).2 (c ▸ extra_inr _))
    · exact congrArg embed (D.col i a b (Sum.inr.inj c) (Sum.inr.inj h))
  pair i j x y ne h k := by
    rcases location x with p|⟨a,rfl⟩ <;> rcases location y with q|⟨b,rfl⟩
    · rw [fill_present L D p,fill_present L D q] at h k
      exact L.pair i j x y p q ne h k
    · exact False.elim (ne (L.unique _ _ _ p (cross L D p h) (cross L D p k)))
    · exact False.elim (ne (L.unique _ _ _ q (cross L D q h.symm) (cross L D q k.symm)))
    · exact congrArg embed (D.pair i j a b ne (Sum.inr.inj h) (Sum.inr.inj k))

theorem fill (h : IC R v s) (c : C R s) : C R (v+s) :=
  (filled h.some c.some).certify (by simp)

theorem c_one (R : Type) : C R 1 :=
  ⟨⟨fun _ _ => 0, fun _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩⟩

end QuantumLatin.ClassicalBase
