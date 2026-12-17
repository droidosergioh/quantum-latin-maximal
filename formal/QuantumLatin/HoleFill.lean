module

public import QuantumLatin.HoleWeighted
public import QuantumLatin.HoleDelete

/-!
# Filling arbitrary holes

Use two blocks. The first retains every filled address, while the
second covers exactly the extra-by-extra square. It is allowed to be a
fixed block with just one ordinary position.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole.Fill

variable {R : Type} (A E : Type)

def main : Bool → Type
  | false => A
  | true => E

def spare : Bool → Type
  | false => E
  | true => Fin 0

def place : ∀ b, main A E b ⊕ spare E b ↪ (A ⊕ E) ⊕ Fin 0
  | false => Function.Embedding.inl
  | true => Function.Embedding.inr.sumMap (Function.Embedding.refl (Fin 0))

theorem shared {u : A ⊕ E} {v : E ⊕ Fin 0} (h : place A E false u = place A E true v) :
    Extra u := by
  rcases v with e | e
  · have hu : u = .inr e := Sum.inl.inj h
    rw [hu]
    exact extra_inr e
  · exact Fin.elim0 e

/-- In every coordinate the new block uses just the old extra symbols. -/
def layout (R : Type) : Layout R (main A E) (spare E) (A ⊕ E) (Fin 0) where
  place b _ := place A E b
  valid _ _ _ _ _ _ _ := all_present _
  disjoint := by
    intro b c i j _ u v u' v' p q h k
    cases b <;> cases c
    · rfl
    · exact (p ⟨shared A E h, shared A E k⟩).elim
    · exact (q ⟨shared A E h.symm, shared A E k.symm⟩).elim
    · rfl
  cover := by
    rintro ⟨u | e, v | f⟩ _
    · rcases u with a | e
      · exact ⟨false, (.inl a, v), present_left _ _, rfl⟩
      rcases v with a | f
      · exact ⟨false, (.inr e, .inl a), present_right _ _, rfl⟩
      · exact ⟨true, (.inl e, .inl f), present_left _ _, rfl⟩
    · exact Fin.elim0 f
    · exact Fin.elim0 e
    · exact Fin.elim0 e

variable [Fintype A] [Fintype E]

private abbrev mainFinite : ∀ b, Fintype (main A E b)
  | false => inferInstanceAs (Fintype A)
  | true => inferInstanceAs (Fintype E)

private abbrev spareFinite : ∀ b, Fintype (spare E b)
  | false => inferInstanceAs (Fintype E)
  | true => inferInstanceAs (Fintype (Fin 0))

variable {A E}

theorem assemble [Nontrivial A] (Q : Incomplete R A E) (F : Maximal R E) :
    Nonempty (Maximal R (A ⊕ E)) := by
  let : ∀ b, Fintype (main A E b) := mainFinite A E
  let : ∀ b, Fintype (spare E b) := spareFinite E
  let T : ∀ b, Incomplete R (main A E b) (spare E b)
    | false => Q
    | true => Incomplete.ofEmpty (A := E) (E := Fin 0) (F.relabel (Equiv.sumEmpty E (Fin 0)).symm)
  have small : ∀ b c, ¬ Nontrivial (main A E b) → ¬ Nontrivial (main A E c) → b = c := by
    rintro (_|_) (_|_) h k
    · rfl
    · exact (h (inferInstanceAs (Nontrivial A))).elim
    · exact (k (inferInstanceAs (Nontrivial A))).elim
    · rfl
  obtain ⟨S⟩ := (layout A E R).assemble_with_fixed T small (by simp)
  exact ⟨S.complete.relabel (Equiv.sumEmpty _ _)⟩

end Hole.Fill

variable {R : Type} {m d k h : ℕ}

/-- The missing square may be filled by any maximal family of the hole order. -/
theorem I.fill (Q : I R m d) (F : M R d) : M R (m + d) := by
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; exact Q.1)
  obtain ⟨S⟩ := Hole.Fill.assemble Q.2.some F.some
  exact S.certify (by simp)

/-- The order-one filler is complete. Its ordinary size is too small
for an `I` predicate, which always requires at least two ordinary rows. -/
theorem M.one (R : Type) : M R 1 := by
  refine ⟨{
    vec := fun _ _ _ => 1
    unit := fun _ _ => by simp [bracket]
    ray := fun _ _ _ _ _ => Subsingleton.elim _ _
    row := fun _ _ _ _ _ => Subsingleton.elim _ _
    col := fun _ _ _ _ _ => Subsingleton.elim _ _
    pair := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _ }⟩

theorem I.fill_one (Q : I R m 1) : M R (m + 1) := Q.fill (M.one R)

theorem incomplete_one_iff (hm : 2 ≤ m) : I R m 1 ↔ M R (m + 1) :=
  ⟨I.fill_one, fun Q => Q.delete hm⟩

/-- For an empty hole, no filler hypothesis is needed. -/
theorem I.finish (Q : I R m d) (F : d = 0 ∨ M R d) : M R (m + d) := by
  rcases F with rfl | F
  · exact Q.complete
  · exact Q.fill F

/-- A direct public `M` endpoint for nonuniform weights with a prescribed sum. -/
theorem I.weighted_fill (hk : 0 < k) (master : C (Option R) k)
    (d : Fin k → ℕ) (input : ∀ a, I R m (d a))
    (hs : ∑ a, d a = h) (filler : h = 0 ∨ M R h) : M R (m * k + h) := by
  have Q := I.weighted hk master d input
  rw [hs] at Q
  exact Q.finish filler

end QuantumLatin
