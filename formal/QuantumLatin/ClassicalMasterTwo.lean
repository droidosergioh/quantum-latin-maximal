module

public import QuantumLatin.ClassicalMasterOne

/-!
# Two truncated master coordinates

For two extras the local table needs two words differing at every
coordinate. There are fewer coordinates than letters. Counting at most
one alphabet of words agreeing with a fixed word per coordinate suffices.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalMaster

variable {R A E : Type} {m k s t : ℕ}

private def other : Coord R → Coord R
  | none => some none
  | some _ => none

private theorem other_ne (i : Coord R) : i ≠ other i := by
  cases i <;> simp [other]

/-- At most one alphabet of words can agree with x at a given coordinate.
A putative cover by these sets would inject all words into the product
of the coordinate set with the alphabet. -/
theorem avoiding [Fintype R] [Fintype A] (T : Table (Coord R) A)
    (room : Fintype.card (Coord R) < Fintype.card A) (x : A × A) :
    ∃ y, ∀ i, T.read i x ≠ T.read i y := by
  by_contra! h
  choose i hi using h
  let code := fun y => (i y, T.read (other (i y)) y)
  have inj : Function.Injective code := by
    intro y z e
    have a : i y = i z := congrArg Prod.fst e
    have b : T.read (other (i y)) y = T.read (other (i z)) z := congrArg Prod.snd e
    apply T.det (i y) (other (i y)) y z (other_ne _)
    · rw [← hi y, a, hi z]
    · rw [b, a]
  have bound := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_prod] at bound
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right room
    (Nat.zero_lt_of_lt room))) bound

/-- Two distinct letters can be made constant words simultaneously. -/
theorem normalize_two [Fintype R] [Fintype A] [Fintype E]
    (T : Table (Coord R) (A ⊕ E)) (he : Fintype.card E = 2)
    (room : Fintype.card (Coord R) < Fintype.card (A ⊕ E)) :
    Nonempty (Normal (Coord R) A E) := by
  let b : E ≃ Bool := Fintype.equivOfCardEq (by simp [he])
  let a : A ⊕ E := .inr (b.symm false)
  obtain ⟨y, hy⟩ := avoiding T room (a,a)
  let d : Bool → (A ⊕ E) × (A ⊕ E) := fun c => if c then y else (a,a)
  apply normalize T (d ∘ b)
  intro i
  have inj : Function.Injective (fun c => T.read i (d c)) := by
    rintro (_|_) (_|_) e
    · rfl
    · exact (hy i e).elim
    · exact (hy i e.symm).elim
    · rfl
  exact inj.comp b.injective

/-- With two selectors the three local orders are needed exactly according
to which combinations of selected master inputs can occur. -/
theorem two [Fintype R] (master : C (Coord R) k) (hs : s ≤ k) (ht : t ≤ k)
    (base : s < k → t < k → C R m)
    (single : (0 < s ∧ t < k) ∨ (s < k ∧ 0 < t) → C R (m+1))
    (both : 0 < s → 0 < t → Fintype.card R < m ∧ C R (m+2))
    (fs : C R s) (ft : C R t) :
    C R (m*k+s+t) := by
  apply assemble master hs ht fs ft
  intro i j E _ he
  unfold addend at he
  split at he <;> split at he
  · obtain ⟨room, h⟩ := both (by omega) (by omega)
    have size : Fintype.card E = 2 := he
    let L : Latin R (Fin m ⊕ E) := h.on (by simp [size])
    apply normalize_two (table L) size
    simp [Coord, size, room]
  · apply small (by omega)
    rw [he]
    exact single (.inl ⟨by omega, by omega⟩)
  · apply small (by omega)
    rw [he]
    exact single (.inr ⟨by omega, by omega⟩)
  · apply small (by omega)
    rw [he, Nat.add_zero]
    exact base (by omega) (by omega)

end ClassicalMaster

/-- The order m*k+s+t recursion for four squares over a six-square master.
Either or both groups of extra symbols may be empty. -/
theorem classical_master_two {m k s t : ℕ} (hm : 5 ≤ m)
    (base : C (Fin 4) m) (single : C (Fin 4) (m+1)) (both : C (Fin 4) (m+2))
    (fs : C (Fin 4) s) (ft : C (Fin 4) t)
    (master : C (Fin 6) k) (hs : s ≤ k) (ht : t ≤ k) :
    C (Fin 4) (m*k+s+t) :=
  ClassicalMaster.two (master.of_card_le (by simp [ClassicalMaster.Coord])) hs ht
    (fun _ _ => base) (fun _ => single)
    (fun _ _ => ⟨by rw [Fintype.card_fin]; omega, both⟩) fs ft

end QuantumLatin
