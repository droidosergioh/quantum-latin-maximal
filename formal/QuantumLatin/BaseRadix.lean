module

public import QuantumLatin.BaseIncomplete

/-! # Numbering a product of cyclic groups in lexicographic order -/

@[expose] public section

namespace QuantumLatin.ClassicalBase

/-- A concrete finite alphabet with inverse numbering on valid labels.
`read` is total so that all terms, even a malformed string, have a type. -/
structure Radix (G : Type) [Fintype G] where
  q : ℕ
  pos : 0 < q
  card : Fintype.card G = q
  read : ℕ → G
  index : G → ℕ
  bound : ∀ g, index g < q
  number : ∀ a, a < q → index (read a) = a

namespace Radix
variable {G : Type} [Fintype G]

def cyclic (m : ℕ) [NeZero m] : Radix (Fin m) where
  q := m
  pos := NeZero.pos _
  card := Fintype.card_fin m
  read := Fin.ofNat m
  index := Fin.val
  bound := Fin.isLt
  number _ h := Nat.mod_eq_of_lt h

/-- The newly added factor is the most significant digit. -/
def cons (m : ℕ) [NeZero m] (r : Radix G) : Radix (Fin m × G) where
  q := m*r.q
  pos := Nat.mul_pos (NeZero.pos _) r.pos
  card := by rw [Fintype.card_prod,Fintype.card_fin,r.card]
  read a := (Fin.ofNat m (a/r.q), r.read (a%r.q))
  index g := g.1.val*r.q + r.index g.2
  bound g := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right r.q g.1.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (r.bound g.2) _
  number a h := by
    change (Fin.ofNat m (a/r.q)).val*r.q + r.index (r.read (a%r.q)) = a
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul r.pos).mpr h),
      r.number _ (Nat.mod_lt _ r.pos),Nat.div_add_mod']

/-- In particular, re-reading the label of an element recovers that element. -/
theorem inverse (r : Radix G) (g : G) : r.read (r.index g) = g := by
  let f (z : G) : Fin r.q := ⟨r.index z,r.bound z⟩
  have surj : Function.Surjective f :=
    fun a => ⟨r.read a,Fin.ext (r.number a a.isLt)⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj,by rw [r.card,Fintype.card_fin]⟩).1
  exact inj (Fin.ext (r.number _ (r.bound g)))

end Radix

end QuantumLatin.ClassicalBase
