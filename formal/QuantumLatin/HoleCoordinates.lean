module

public import QuantumLatin.HoleTransport

/-! # Two-coordinate projections of classical words, with and without a hole -/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole

inductive Coord (R : Type) where
  | row
  | col
  | out (i : R)

variable {R K : Type}

namespace Coord

/-- A classical word consists of its row, column and output symbols. -/
def label (L : Latin R K) (b : K × K) : Coord R → K
  | .row => b.1
  | .col => b.2
  | .out i => L.sym i b

theorem determine (L : Latin R K) {b c : K × K} {i j : Coord R} (h : i ≠ j)
    (hi : label L b i = label L c i) (hj : label L b j = label L c j) : b = c := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact Prod.ext hi hj
  · exact L.row _ _ _ hi hj
  · exact Prod.ext hj hi
  · exact (h rfl).elim
  · exact L.col _ _ _ hi hj
  · exact L.row _ _ _ hj hi
  · exact L.col _ _ _ hj hi
  · exact L.pair _ _ _ _ (fun e => h (congrArg Coord.out e)) hi hj

end Coord
end Hole

namespace Hole

/-- The allowed pairs of symbols, also the index type of all filled cells. -/
abbrev Filled (A E : Type) := {x : Cell A E // Present x}

theorem Present.swap {A E : Type} {a b : A ⊕ E} (h : Present (a,b)) : Present (b,a) :=
  fun p => h ⟨p.2, p.1⟩

end Hole

namespace IncompleteLatin

variable {R A E : Type} (L : IncompleteLatin R A E)

/-- The row, column and classical outputs in a present word. -/
def label (b : Hole.Filled A E) : Hole.Coord R → A ⊕ E
  | .row => b.val.1
  | .col => b.val.2
  | .out i => L.sym i b.val

theorem valid (b : Hole.Filled A E) {i j : Hole.Coord R} (h : i ≠ j) :
    Hole.Present (L.label b i, L.label b j) := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact b.property
  · exact fun p => (L.hit _ _ b.property p.2).1 p.1
  · exact Hole.Present.swap b.property
  · exact (h rfl).elim
  · exact fun p => (L.hit _ _ b.property p.2).2 p.1
  · exact fun p => (L.hit _ _ b.property p.1).1 p.2
  · exact fun p => (L.hit _ _ b.property p.1).2 p.2
  · exact fun p => h (congrArg Hole.Coord.out (L.unique _ _ _ b.property p.1 p.2))

theorem determine {b c : Hole.Filled A E} {i j : Hole.Coord R} (h : i ≠ j)
    (hi : L.label b i = L.label c i) (hj : L.label b j = L.label c j) : b = c := by
  apply Subtype.ext
  cases i <;> cases j
  · exact (h rfl).elim
  · exact Prod.ext hi hj
  · exact L.row _ _ _ b.property c.property hi hj
  · exact Prod.ext hj hi
  · exact (h rfl).elim
  · exact L.col _ _ _ b.property c.property hi hj
  · exact L.row _ _ _ b.property c.property hj hi
  · exact L.col _ _ _ b.property c.property hj hi
  · exact L.pair _ _ _ _ b.property c.property (fun e => h (congrArg Hole.Coord.out e)) hi hj

/-- Every projection onto two distinct coordinates is a permutation of
the allowed pairs. This recovers the classical covering formulation. -/
def projection [Finite A] [Finite E] (i j : Hole.Coord R) (h : i ≠ j) :
    Equiv.Perm (Hole.Filled A E) := by
  let f : Hole.Filled A E → Hole.Filled A E :=
    fun b => ⟨(L.label b i, L.label b j), L.valid b h⟩
  have inj : Function.Injective f := by
    intro b c e
    exact L.determine h (congrArg (fun x => x.val.1) e) (congrArg (fun x => x.val.2) e)
  exact Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩

end IncompleteLatin
end QuantumLatin
