module

public import QuantumLatin.HoleTransport
public import QuantumLatin.Tile

/-! # Single-cell deletion using the release's alignment construction -/

@[expose] public section

noncomputable section
namespace QuantumLatin

variable {R A : Type} {m : ℕ}

namespace Hole

/-- Identify the unique extra symbol with the deleted coordinate. -/
def toOption (A : Type) : A ⊕ Unit ≃ Option A where
  toFun := Sum.elim some (fun _ => none)
  invFun
    | none => .inr ()
    | some a => .inl a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

abbrev optionCell (x : Cell A Unit) : QuantumLatin.Cell A :=
  (toOption A x.1, toOption A x.2)

theorem optionCell_injective : Function.Injective (optionCell (A := A)) :=
  ((toOption A).prodCongr (toOption A)).injective

theorem option_none {a : A ⊕ Unit} (h : Extra a) : toOption A a = none := by
  cases a with
  | inl a => exact (not_extra_inl a h).elim
  | inr _ => rfl

theorem option_present {x : Cell A Unit} (hx : Present x) :
    QuantumLatin.Present True (optionCell x) := by
  refine ⟨fun _ => trivial, fun _ => trivial, ?_⟩
  intro h
  have he : x = (.inr (), .inr ()) := optionCell_injective h
  exact hx (he.symm ▸ (show Extra (.inr () : A ⊕ Unit) ∧ Extra (.inr () : A ⊕ Unit)
    from ⟨trivial, trivial⟩))

end Hole

/-- A release tile with active extra axis satisfies all arbitrary-hole axioms. -/
def Tile.incomplete [Fintype A] (T : Tile R A True) : Incomplete R A Unit where
  vec i x a := T.vec i (Hole.optionCell x) (Hole.toOption A a)
  unit i x hx := (bracket_relabel (Hole.toOption A) _ _).trans
    (T.unit i _ (Hole.option_present hx))
  ray i x y z hx hy h := by
    apply Hole.optionCell_injective
    apply T.ray i _ _ z (Hole.option_present hx) (Hole.option_present hy)
    intro a
    obtain ⟨b, rfl⟩ := (Hole.toOption A).surjective a
    exact h b
  row i x y hx hy e h := by
    rw [bracket_relabel] at h
    exact Hole.optionCell_injective (T.row i _ _ (Hole.option_present hx) (Hole.option_present hy)
      (congrArg (Hole.toOption A) e) h)
  col i x y hx hy e h := by
    rw [bracket_relabel] at h
    exact Hole.optionCell_injective (T.col i _ _ (Hole.option_present hx) (Hole.option_present hy)
      (congrArg (Hole.toOption A) e) h)
  pair i j x y hx hy e h k := by
    rw [bracket_relabel] at h k
    exact Hole.optionCell_injective
      (T.pair i j _ _ (Hole.option_present hx) (Hole.option_present hy) e h k)
  nz i x hx _ := T.nz i _ (Hole.option_present hx)
  hit i x hx _ h := by
    obtain ⟨_, hr, hc⟩ := T.hit i _ (Hole.option_present hx) h
    exact ⟨fun he => hr (Hole.option_none he), fun he => hc (Hole.option_none he)⟩
  unique i j x hx _ _ h k := T.unique i j _ (Hole.option_present hx) h k

/-- Delete the bottom-right cell after aligning its vector in each output. -/
theorem M.delete (h : M R (m + 1)) (hm : 2 ≤ m) : I R m 1 := by
  let T : Tile R (Fin m) True := Tile.delete (h.on (by simp)) trivial
  exact T.incomplete.certify hm (Fintype.card_fin m) (by simp)

end QuantumLatin
