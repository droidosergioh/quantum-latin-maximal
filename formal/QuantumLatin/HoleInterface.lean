module

public import QuantumLatin.Core

/-!
# Incomplete quantum and classical Latin families

The alphabet is `A ⊕ E`, with ordinary symbols on the left and extra
symbols on the right. Values in the omitted square are unconstrained.
The coordinate conditions use the same convention as `Maximal`.
-/

@[expose] public section

namespace QuantumLatin

namespace Hole

abbrev Cell (A E : Type) := (A ⊕ E) × (A ⊕ E)

variable {A E : Type}

/-- An extra symbol belongs to the right summand. -/
def Extra : A ⊕ E → Prop
  | .inl _ => False
  | .inr _ => True

/-- All addresses except extra-by-extra addresses are filled. -/
def Present (x : Cell A E) : Prop := ¬ (Extra x.1 ∧ Extra x.2)

def ordinary (v : A ⊕ E → ℂ) : A → ℂ := fun a => v (.inl a)
def extra (v : A ⊕ E → ℂ) : E → ℂ := fun e => v (.inr e)

end Hole

/-- A coordinate witness for an incomplete maximal family. The support
conditions place extra lines in the ordinary part and exclude extra-extra
components of products. For a one-dimensional hole, the ordinary projection
of each filled vector must be nonzero. -/
structure Incomplete (R A E : Type) [Fintype A] [Fintype E] where
  vec : R → Hole.Cell A E → A ⊕ E → ℂ
  unit : ∀ i x, Hole.Present x → bracket (vec i x) (vec i x) = 1
  ray : ∀ i x y (z : ℂ), Hole.Present x → Hole.Present y →
    (∀ a, vec i x a = z * vec i y a) → x = y
  row : ∀ i x y, Hole.Present x → Hole.Present y → x.1 = y.1 →
    bracket (vec i x) (vec i y) ≠ 0 → x = y
  col : ∀ i x y, Hole.Present x → Hole.Present y → x.2 = y.2 →
    bracket (vec i x) (vec i y) ≠ 0 → x = y
  pair : ∀ i j x y, Hole.Present x → Hole.Present y → i ≠ j →
    bracket (vec i x) (vec i y) ≠ 0 → bracket (vec j x) (vec j y) ≠ 0 → x = y
  nz : ∀ i x, Hole.Present x → Fintype.card E = 1 → Hole.ordinary (vec i x) ≠ 0
  hit : ∀ i x, Hole.Present x → ∀ e : E, vec i x (.inr e) ≠ 0 →
    ¬ Hole.Extra x.1 ∧ ¬ Hole.Extra x.2
  unique : ∀ i j x, Hole.Present x → ∀ e f : E,
    vec i x (.inr e) ≠ 0 → vec j x (.inr f) ≠ 0 → i = j

/-- The incomplete family predicate at ordinary size `m` and hole size `d`. -/
def I (R : Type) (m d : ℕ) : Prop :=
  2 ≤ m ∧ Nonempty (Incomplete R (Fin m) (Fin d))

/-- The incomplete classical analogue. Every two-coordinate projection
is injective and avoids the extra-extra square. For finite alphabets these
projections therefore cover every allowed pair. -/
structure IncompleteLatin (R A E : Type) where
  sym : R → Hole.Cell A E → A ⊕ E
  row : ∀ i x y, Hole.Present x → Hole.Present y → x.1 = y.1 → sym i x = sym i y → x = y
  col : ∀ i x y, Hole.Present x → Hole.Present y → x.2 = y.2 → sym i x = sym i y → x = y
  pair : ∀ i j x y, Hole.Present x → Hole.Present y → i ≠ j →
    sym i x = sym i y → sym j x = sym j y → x = y
  hit : ∀ i x, Hole.Present x → Hole.Extra (sym i x) → ¬ Hole.Extra x.1 ∧ ¬ Hole.Extra x.2
  unique : ∀ i j x, Hole.Present x → Hole.Extra (sym i x) → Hole.Extra (sym j x) → i = j

/-- Take `R = Fin 2` for the four-coordinate incomplete classical pair. -/
def IC (R : Type) (v s : ℕ) : Prop :=
  Nonempty (IncompleteLatin R (Fin v) (Fin s))

end QuantumLatin
