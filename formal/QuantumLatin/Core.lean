module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Coordinate definitions

A cell is a pair of line labels. Vectors are functions on the same alphabet.
The equation `bracket v w = 0` says that two vectors are orthogonal. All entries
are normalized. There are exactly as many entries as dimensions on each line,
and likewise for the family of cellwise tensor products. The `pair` condition
uses the factorization of their scalar product.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R A : Type}

def bracket [Fintype A] (v w : A → ℂ) : ℂ := ∑ x, star (v x) * w x

/-- A classical family, in the two-coordinate uniqueness formulation. -/
structure Latin (R A : Type) where
  sym : R → A × A → A
  row : ∀ i x y, x.1 = y.1 → sym i x = sym i y → x = y
  col : ∀ i x y, x.2 = y.2 → sym i x = sym i y → x = y
  pair : ∀ i j x y, i ≠ j → sym i x = sym i y → sym j x = sym j y → x = y

/-- Mutually orthogonal quantum Latin squares, each with distinct rays. -/
structure Maximal (R A : Type) [Fintype A] where
  vec : R → A × A → A → ℂ
  unit : ∀ i x, bracket (vec i x) (vec i x) = 1
  ray : ∀ i x y (z : ℂ), (∀ a, vec i x a = z * vec i y a) → x = y
  row : ∀ i x y, x.1 = y.1 → bracket (vec i x) (vec i y) ≠ 0 → x = y
  col : ∀ i x y, x.2 = y.2 → bracket (vec i x) (vec i y) ≠ 0 → x = y
  pair : ∀ i j x y, i ≠ j → bracket (vec i x) (vec i y) ≠ 0 →
    bracket (vec j x) (vec j y) ≠ 0 → x = y

def C (R : Type) (n : ℕ) : Prop := Nonempty (Latin R (Fin n))

def M (R : Type) (n : ℕ) : Prop := Nonempty (Maximal R (Fin n))

end QuantumLatin
