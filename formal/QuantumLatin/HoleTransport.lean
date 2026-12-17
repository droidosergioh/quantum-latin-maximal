module

public import QuantumLatin.HoleInterface
public import QuantumLatin.Transport

/-! # Relabeling the two alphabets and identifying the empty hole -/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R A E B F : Type} {m d : ℕ}

namespace Hole

@[simp] theorem not_extra_inl (a : A) : ¬ Extra (.inl a : A ⊕ E) := id
@[simp] theorem extra_inr (e : E) : Extra (.inr e : A ⊕ E) := trivial

@[simp] theorem present_left (a : A) (b : A ⊕ E) : Present (.inl a, b) :=
  fun h => h.1
@[simp] theorem present_right (b : A ⊕ E) (a : A) : Present (b, .inl a) :=
  fun h => h.2
@[simp] theorem not_present (e f : E) : ¬ Present (A := A) (.inr e, .inr f) :=
  fun h => h ⟨trivial, trivial⟩

theorem no_extra [IsEmpty E] (a : A ⊕ E) : ¬ Extra a := by
  cases a with
  | inl a => exact not_extra_inl a
  | inr e => exact isEmptyElim e

theorem all_present [IsEmpty E] (x : Cell A E) : Present x :=
  fun h => no_extra x.1 h.1

variable (f : A ≃ B) (g : E ≃ F)

@[simp] theorem extra_relabel (x : A ⊕ E) :
    Extra ((f.sumCongr g) x) ↔ Extra x := by cases x <;> rfl

abbrev pull (x : Cell B F) : Cell A E :=
  ((f.symm.sumCongr g.symm) x.1, (f.symm.sumCongr g.symm) x.2)

theorem pull_present {x : Cell B F} (h : Present x) : Present (pull f g x) :=
  fun p => h ⟨(extra_relabel _ _ _).mp p.1, (extra_relabel _ _ _).mp p.2⟩

theorem pull_injective : Function.Injective (pull f g) :=
  let e := f.symm.sumCongr g.symm
  (e.prodCongr e).injective

end Hole

/-- Transport both ordinary and extra classical labels. -/
def IncompleteLatin.relabel (L : IncompleteLatin R A E) (f : A ≃ B) (g : E ≃ F) :
    IncompleteLatin R B F where
  sym i x := (f.sumCongr g) (L.sym i (Hole.pull f g x))
  row i _ _ p q h k := Hole.pull_injective f g (L.row i _ _
    (Hole.pull_present f g p) (Hole.pull_present f g q)
    (congrArg (f.symm.sumCongr g.symm) h) ((f.sumCongr g).injective k))
  col i _ _ p q h k := Hole.pull_injective f g (L.col i _ _
    (Hole.pull_present f g p) (Hole.pull_present f g q)
    (congrArg (f.symm.sumCongr g.symm) h) ((f.sumCongr g).injective k))
  pair i j _ _ p q h k l := Hole.pull_injective f g (L.pair i j _ _
    (Hole.pull_present f g p) (Hole.pull_present f g q) h
    ((f.sumCongr g).injective k) ((f.sumCongr g).injective l))
  hit i x p h := by
    have H := L.hit i _ (Hole.pull_present f g p) ((Hole.extra_relabel f g _).mp h)
    exact ⟨mt (Hole.extra_relabel f.symm g.symm _).mpr H.1,
      mt (Hole.extra_relabel f.symm g.symm _).mpr H.2⟩
  unique i j x p h k := L.unique i j _ (Hole.pull_present f g p)
    ((Hole.extra_relabel f g _).mp h) ((Hole.extra_relabel f g _).mp k)

variable [Fintype A] [Fintype E]

theorem IncompleteLatin.certify (L : IncompleteLatin R A E)
    (ha : Fintype.card A = m) (he : Fintype.card E = d) : IC R m d :=
  ⟨L.relabel (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq he)⟩

def IC.on (h : IC R m d) (ha : Fintype.card A = m) (he : Fintype.card E = d) :
    IncompleteLatin R A E :=
  h.some.relabel (Fintype.equivFinOfCardEq ha).symm (Fintype.equivFinOfCardEq he).symm

/-- Transport the two coordinate subspaces separately. -/
def Incomplete.relabel [Fintype B] [Fintype F] (Q : Incomplete R A E)
    (f : A ≃ B) (g : E ≃ F) : Incomplete R B F where
  vec i x a := Q.vec i (Hole.pull f g x) ((f.symm.sumCongr g.symm) a)
  unit i x p := (bracket_relabel (f.symm.sumCongr g.symm) _ _).trans
    (Q.unit i _ (Hole.pull_present f g p))
  ray i x y z p q h := by
    apply Hole.pull_injective f g
    apply Q.ray i _ _ z (Hole.pull_present f g p) (Hole.pull_present f g q)
    intro a
    obtain ⟨b, rfl⟩ := (f.symm.sumCongr g.symm).surjective a
    exact h b
  row i x y p q h k := by
    rw [bracket_relabel] at k
    exact Hole.pull_injective f g (Q.row i _ _ (Hole.pull_present f g p)
      (Hole.pull_present f g q) (congrArg (f.symm.sumCongr g.symm) h) k)
  col i x y p q h k := by
    rw [bracket_relabel] at k
    exact Hole.pull_injective f g (Q.col i _ _ (Hole.pull_present f g p)
      (Hole.pull_present f g q) (congrArg (f.symm.sumCongr g.symm) h) k)
  pair i j x y p q h k l := by
    rw [bracket_relabel] at k l
    exact Hole.pull_injective f g (Q.pair i j _ _ (Hole.pull_present f g p)
      (Hole.pull_present f g q) h k l)
  nz i x p he h := by
    apply Q.nz i _ (Hole.pull_present f g p) ((Fintype.card_congr g).trans he)
    funext a
    obtain ⟨b, rfl⟩ := f.symm.surjective a
    exact congrFun h b
  hit i x p e h := by
    have H := Q.hit i _ (Hole.pull_present f g p) (g.symm e) h
    exact ⟨mt (Hole.extra_relabel f.symm g.symm _).mpr H.1,
      mt (Hole.extra_relabel f.symm g.symm _).mpr H.2⟩
  unique i j x p e t h k := Q.unique i j _ (Hole.pull_present f g p) (g.symm e) (g.symm t) h k

theorem Incomplete.certify (Q : Incomplete R A E) (hm : 2 ≤ m)
    (ha : Fintype.card A = m) (he : Fintype.card E = d) : I R m d :=
  ⟨hm, ⟨Q.relabel (Fintype.equivFinOfCardEq ha) (Fintype.equivFinOfCardEq he)⟩⟩

def I.on (h : I R m d) (ha : Fintype.card A = m) (he : Fintype.card E = d) :
    Incomplete R A E :=
  h.2.some.relabel (Fintype.equivFinOfCardEq ha).symm (Fintype.equivFinOfCardEq he).symm

section Empty
variable [IsEmpty E]

/-- View a complete family as one with an empty extra alphabet. -/
def Incomplete.ofEmpty (Q : Maximal R (A ⊕ E)) : Incomplete R A E where
  vec := Q.vec
  unit i x _ := Q.unit i x
  ray i x y z _ _ := Q.ray i x y z
  row i x y _ _ := Q.row i x y
  col i x y _ _ := Q.col i x y
  pair i j x y _ _ := Q.pair i j x y
  nz _ _ _ h := by simp at h
  hit _ _ _ e := isEmptyElim e
  unique _ _ _ _ e := isEmptyElim e

def Incomplete.complete (Q : Incomplete R A E) : Maximal R (A ⊕ E) where
  vec := Q.vec
  unit i x := Q.unit i x (Hole.all_present x)
  ray i x y z := Q.ray i x y z (Hole.all_present x) (Hole.all_present y)
  row i x y := Q.row i x y (Hole.all_present x) (Hole.all_present y)
  col i x y := Q.col i x y (Hole.all_present x) (Hole.all_present y)
  pair i j x y := Q.pair i j x y (Hole.all_present x) (Hole.all_present y)

omit [Fintype A] [Fintype E] in
def IncompleteLatin.ofEmpty (L : Latin R (A ⊕ E)) : IncompleteLatin R A E where
  sym := L.sym
  row i x y _ _ := L.row i x y
  col i x y _ _ := L.col i x y
  pair i j x y _ _ := L.pair i j x y
  hit i x _ h := (Hole.no_extra (L.sym i x) h).elim
  unique i _ x _ h := (Hole.no_extra (L.sym i x) h).elim

omit [Fintype A] [Fintype E] in
def IncompleteLatin.complete (L : IncompleteLatin R A E) : Latin R (A ⊕ E) where
  sym := L.sym
  row i x y := L.row i x y (Hole.all_present x) (Hole.all_present y)
  col i x y := L.col i x y (Hole.all_present x) (Hole.all_present y)
  pair i j x y := L.pair i j x y (Hole.all_present x) (Hole.all_present y)

end Empty

theorem M.incomplete (h : M R m) (hm : 2 ≤ m) : I R m 0 :=
  ⟨hm, ⟨Incomplete.ofEmpty (h.on (by simp))⟩⟩

theorem I.complete (h : I R m 0) : M R m := h.2.some.complete.certify (by simp)

theorem incomplete_zero_iff (hm : 2 ≤ m) : I R m 0 ↔ M R m :=
  ⟨I.complete, fun h => h.incomplete hm⟩

theorem C.incomplete (h : C R m) : IC R m 0 :=
  ⟨IncompleteLatin.ofEmpty (h.on (by simp))⟩

theorem IC.complete (h : IC R m 0) : C R m := h.some.complete.certify (by simp)

theorem incompleteLatin_zero_iff : IC R m 0 ↔ C R m := ⟨IC.complete, C.incomplete⟩

end QuantumLatin
