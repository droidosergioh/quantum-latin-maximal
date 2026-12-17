module

public import QuantumLatin.ClassicalMasterJoin

/-!
# A single truncated coordinate

The master has two input coordinates. Leave the second selection empty
and allow the first to select any initial segment. An unused local size
does not require a classical family.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalMaster

variable {R : Type} {m k s t : ℕ}

/-- The contribution from one truncated coordinate in a master word. -/
def addend (s : ℕ) (i : Fin k) : ℕ := if i.val < s then 1 else 0

theorem fiber_card (hs : s ≤ k) (i : Fin k) :
    Fintype.card {a : Fin s // Fin.castLEEmb hs a = i} = addend s i := by
  unfold addend
  split
  next h =>
    let x : Fin s := ⟨i.val, h⟩
    refine Fintype.card_eq_one_iff.mpr ⟨⟨x, Fin.ext rfl⟩, ?_⟩
    intro y
    have eq := congrArg Fin.val y.property
    exact Subtype.ext (Fin.ext eq)
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun y => h ?_⟩
    rw [← y.property]
    exact y.val.isLt

/-- Count the extra symbols supplied by the two selectors and assemble
the normalized tables. -/
theorem assemble (master : C (Coord R) k) (hs : s ≤ k) (ht : t ≤ k)
    (fs : C R s) (ft : C R t)
    (tiles : ∀ (i j : Fin k) (E : Type) [Fintype E],
      Fintype.card E = addend s i + addend t j →
      Nonempty (Normal (Coord R) (Fin m) E)) :
    C R (m*k+s+t) := by
  have blocks (u : Fin k × Fin k) :
      Nonempty (Normal (Coord R) (Fin m) (Extra (Fin.castLEEmb hs) (Fin.castLEEmb ht) u)) := by
    apply tiles u.1 u.2
    simp only [Extra, Fintype.card_sum, fiber_card]
  obtain ⟨L⟩ := join master.some (Fin.castLEEmb hs) (Fin.castLEEmb ht) blocks fs.some ft.some
  exact L.certify (by simp [Place, Nat.add_assoc])

theorem small {E : Type} [Fintype E] (he : Fintype.card E ≤ 1)
    (input : C R (m + Fintype.card E)) : Nonempty (Normal (Coord R) (Fin m) E) := by
  have := Fintype.card_le_one_iff_subsingleton.mp he
  let L : Latin R (Fin m ⊕ E) := input.on (by simp)
  exact normalize_one (table L)

/-- One selector, with the local orders required only when used. -/
theorem one (master : C (Coord R) k) (hs : s ≤ k)
    (base : s < k → C R m) (larger : 0 < s → C R (m+1)) (filler : C R s) :
    C R (m*k+s) := by
  apply assemble (m := m) master hs (Nat.zero_le k) filler (C.zero R)
  intro i j E _ he
  simp only [addend, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero] at he
  split at he
  next h =>
    apply small (by omega)
    rw [he]
    exact larger (by omega)
  next h =>
    apply small (by omega)
    rw [he, Nat.add_zero]
    exact base (by omega)

end ClassicalMaster

/-- Four squares at order m*k+s, allowing also the untruncated case s = 0. -/
theorem classical_master_one {m k s : ℕ}
    (base : C (Fin 4) m) (larger : C (Fin 4) (m+1)) (filler : C (Fin 4) s)
    (master : C (Fin 6) k) (hs : s ≤ k) :
    C (Fin 4) (m*k+s) :=
  ClassicalMaster.one (master.of_card_le (by simp [ClassicalMaster.Coord])) hs
    (fun _ => base) (fun _ => larger) filler

end QuantumLatin
