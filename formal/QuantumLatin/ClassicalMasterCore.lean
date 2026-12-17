module

public import QuantumLatin.Transport
public import Mathlib.Logic.Equiv.Fintype

/-!
# Classical families and the two-coordinate property

For a family indexed by R we use two coordinate labels for the row and
column, followed by one for each member of R. A table need not already
have the row and column in standard form. This allows independent symbol
permutations at all coordinates.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R R' A B : Type} {n m : ℕ}

/-- Restrict or rename the squares by an embedding of index types. -/
def Latin.reindex (L : Latin R A) (f : R' ↪ R) : Latin R' A where
  sym i := L.sym (f i)
  row i := L.row (f i)
  col i := L.col (f i)
  pair i j x y h := L.pair (f i) (f j) x y (fun e => h (f.injective e))

theorem C.reindex (H : C R n) (f : R' ↪ R) : C R' n :=
  ⟨H.some.reindex f⟩

theorem C.of_card_le [Fintype R] [Fintype R'] (H : C R n)
    (le : Fintype.card R' ≤ Fintype.card R) : C R' n :=
  H.reindex (Function.Embedding.nonempty_of_card_le le).some

theorem C.toPair (H : C (Fin 4) n) : C (Fin 2) n :=
  H.of_card_le (by simp)

theorem C.toOptionPair (H : C (Fin 4) n) : C (Option (Fin 2)) n :=
  H.of_card_le (by simp)

private def trivialLatin (R A : Type) [Subsingleton A] : Latin R A where
  sym _ x := x.1
  row _ _ _ _ _ := Subsingleton.elim _ _
  col _ _ _ _ _ := Subsingleton.elim _ _
  pair _ _ _ _ _ _ _ := Subsingleton.elim _ _

theorem C.zero (R : Type) : C R 0 := ⟨trivialLatin R _⟩

theorem C.one (R : Type) : C R 1 := ⟨trivialLatin R _⟩

private theorem prod_ext {x y : (A × B) × (A × B)}
    (a : (x.1.1, x.2.1) = (y.1.1, y.2.1))
    (b : (x.1.2, x.2.2) = (y.1.2, y.2.2)) : x = y := by
  simp only [Prod.mk.injEq] at a b
  exact Prod.ext (Prod.ext a.1 b.1) (Prod.ext a.2 b.2)

/-- Componentwise product of two families with the same square indices. -/
def Latin.prod (L : Latin R A) (P : Latin R B) : Latin R (A × B) where
  sym i x := (L.sym i (x.1.1, x.2.1), P.sym i (x.1.2, x.2.2))
  row i x y h e := by
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    have a := L.row i (x.1.1, x.2.1) (y.1.1, y.2.1) ha (congrArg Prod.fst e)
    have b := P.row i (x.1.2, x.2.2) (y.1.2, y.2.2) hb (congrArg Prod.snd e)
    exact prod_ext a b
  col i x y h e := by
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    have a := L.col i (x.1.1, x.2.1) (y.1.1, y.2.1) ha (congrArg Prod.fst e)
    have b := P.col i (x.1.2, x.2.2) (y.1.2, y.2.2) hb (congrArg Prod.snd e)
    exact prod_ext a b
  pair i j x y h e f := by
    have a := L.pair i j (x.1.1, x.2.1) (y.1.1, y.2.1) h (congrArg Prod.fst e) (congrArg Prod.fst f)
    have b := P.pair i j (x.1.2, x.2.2) (y.1.2, y.2.2) h (congrArg Prod.snd e) (congrArg Prod.snd f)
    exact prod_ext a b

theorem C.mul (H : C R m) (G : C R n) : C R (m*n) :=
  (H.some.prod G.some).certify (by simp)

namespace ClassicalMaster

/-- The row is none, the column is some none, and squares are doubly tagged. -/
abbrev Coord (R : Type) := Option (Option R)

/-- An orthogonal array with words indexed by the square of its alphabet. -/
structure Table (I A : Type) where
  read : I → A × A → A
  det : ∀ i j x y, i ≠ j → read i x = read i y → read j x = read j y → x = y

variable {I E : Type}

theorem Table.cover [Finite A] (T : Table I A) {i j : I} (h : i ≠ j) (a b : A) :
    ∃ x, T.read i x = a ∧ T.read j x = b := by
  let f : A × A → A × A := fun x => (T.read i x, T.read j x)
  have inj : Function.Injective f :=
    fun x y e => T.det i j x y h (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨x, e⟩ := Finite.surjective_of_injective inj (a,b)
  exact ⟨x, congrArg Prod.fst e, congrArg Prod.snd e⟩

def entry (L : Latin R A) : Coord R → A × A → A
  | none => Prod.fst
  | some none => Prod.snd
  | some (some i) => L.sym i

def table (L : Latin R A) : Table (Coord R) A where
  read := entry L
  det := by
    rintro (_ | (_ | i)) (_ | (_ | j)) x y h a b
    · exact (h rfl).elim
    · exact Prod.ext a b
    · exact L.row j x y a b
    · exact Prod.ext b a
    · exact (h rfl).elim
    · exact L.col j x y a b
    · exact L.row i x y b a
    · exact L.col i x y b a
    · exact L.pair i j x y (fun e => h (congrArg (some ∘ some) e)) a b

/-- A word set yields a family once every input pair occurs and no
two words agree in two distinct coordinates. -/
theorem of_words (W : (Coord R → A) → Prop)
    (hit : ∀ x : A × A, ∃ f, W f ∧ f none = x.1 ∧ f (some none) = x.2)
    (det : ∀ f g, W f → W g → ∀ i j, i ≠ j → f i = g i → f j = g j → f = g) :
    Nonempty (Latin R A) := by
  choose F hw hr hc using hit
  have inj : Function.Injective F := by
    intro x y h
    exact Prod.ext ((hr x).symm.trans ((congrFun h none).trans (hr y)))
      ((hc x).symm.trans ((congrFun h (some none)).trans (hc y)))
  exact ⟨{
    sym := fun i x => F x (some (some i))
    row := fun i x y h e => inj (det _ _ (hw x) (hw y) none (some (some i))
      (by simp) ((hr x).trans (h.trans (hr y).symm)) e)
    col := fun i x y h e => inj (det _ _ (hw x) (hw y) (some none) (some (some i))
      (by simp) ((hc x).trans (h.trans (hc y).symm)) e)
    pair := fun i j x y h e f => inj (det _ _ (hw x) (hw y) (some (some i)) (some (some j))
      (fun a => h (Option.some.inj (Option.some.inj a))) e f)
  }⟩

/-- Every extra symbol has a constant word to be removed at assembly. -/
structure Normal (I A E : Type) extends Table I (A ⊕ E) where
  diagonal : ∀ e : E, ∃ x, ∀ i, read i x = .inr e

/-- If the selected words differ everywhere, independent permutations at
each coordinate send them to the designated extra constant words. -/
theorem normalize [Finite E] (T : Table I (A ⊕ E))
    (d : E → (A ⊕ E) × (A ⊕ E)) (hd : ∀ i, Function.Injective fun e => T.read i (d e)) :
    Nonempty (Normal I A E) := by
  choose σ hσ using fun i => Equiv.Perm.exists_extending_pair
    (fun e => T.read i (d e)) Sum.inr (hd i) Sum.inr_injective
  exact ⟨{
    read := fun i x => σ i (T.read i x)
    det := fun i j x y h a b => T.det i j x y h ((σ i).injective a) ((σ j).injective b)
    diagonal := fun e => ⟨d e, fun i => hσ i e⟩
  }⟩

/-- Zero or one extra symbol needs no lower bound on the ordinary size. -/
theorem normalize_one [Finite E] [Subsingleton E] (T : Table I (A ⊕ E)) :
    Nonempty (Normal I A E) :=
  normalize T (fun e => (.inr e, .inr e)) (fun _ _ _ _ => Subsingleton.elim _ _)

end ClassicalMaster
end QuantumLatin
