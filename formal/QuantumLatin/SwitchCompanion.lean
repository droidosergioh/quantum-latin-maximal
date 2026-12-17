module

public import QuantumLatin.Transport

/-!
# Maximal quantum squares with classical companions

The quantum square is a single released `Maximal` square. A companion
is classical and Latin. Its symbol classes consist of mutually
orthogonal entries, so each class is a basis in the finite alphabet.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

/-- A maximal square together with mutually orthogonal classical
companions. The last condition is orthogonality with the quantum square. -/
structure CompanionSquare (J A : Type) [Fintype A] where
  quantum : Maximal Unit A
  mates : Latin J A
  orth : ∀ j x y, mates.sym j x = mates.sym j y →
    bracket (quantum.vec () x) (quantum.vec () y) ≠ 0 → x = y

/-- A maximal square of order `n` with `m` mutually orthogonal classical
companions. The case `m = 2` is the predicate R in the manuscript. -/
def HasCompanions (m n : ℕ) := Nonempty (CompanionSquare (Fin m) (Fin n))

variable {J A B : Type} [Fintype A] [Fintype B] {m n : ℕ}

def CompanionSquare.relabel (S : CompanionSquare J A) (e : A ≃ B) : CompanionSquare J B where
  quantum := S.quantum.relabel e
  mates := S.mates.relabel e
  orth j x y h g := by
    change bracket (fun a => S.quantum.vec () (e.symm x.1,e.symm x.2) (e.symm a))
      (fun a => S.quantum.vec () (e.symm y.1,e.symm y.2) (e.symm a)) ≠ 0 at g
    rw [bracket_relabel] at g
    exact (e.symm.prodCongr e.symm).injective (S.orth j _ _ (e.injective h) g)

theorem CompanionSquare.certify (S : CompanionSquare (Fin m) A)
    (h : Fintype.card A = n) : HasCompanions m n :=
  ⟨S.relabel (Fintype.equivFinOfCardEq h)⟩

def HasCompanions.on (h : HasCompanions m n) (ha : Fintype.card A = n) :
    CompanionSquare (Fin m) A :=
  h.some.relabel (Fintype.equivFinOfCardEq ha).symm

/-- Restrict the family of classical companions to any smaller size. -/
theorem HasCompanions.restrict {l : ℕ} (h : HasCompanions m n) (hl : l ≤ m) :
    HasCompanions l n := by
  obtain ⟨S⟩ := h
  let e := Fin.castLEEmb hl
  exact ⟨{
    quantum := S.quantum
    mates := {
      sym := fun i => S.mates.sym (e i)
      row := fun i => S.mates.row (e i)
      col := fun i => S.mates.col (e i)
      pair := fun i j x y hij => S.mates.pair (e i) (e j) x y (e.injective.ne hij) }
    orth := fun i => S.orth (e i) }⟩

end QuantumLatin
