module

public import QuantumLatin.HoleLayout

/-! # Inflation over an arbitrary incomplete classical family -/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole.Inflate

variable {R A E U : Type}

/-- Read off the original symbol and the position in its group. -/
def key : (A × U) ⊕ (E × U) → A ⊕ E := Sum.map Prod.fst Prod.fst
def index : (A × U) ⊕ (E × U) → U := Sum.elim Prod.snd Prod.snd

theorem key_extra (g : (A × U) ⊕ (E × U)) : Extra (key g) ↔ Extra g := by
  cases g <;> rfl

/-- All input blocks are complete. A block over an extra master symbol
is put entirely in the extra part of the output. -/
def place (U : Type) (a : A ⊕ E) : U ⊕ Fin 0 ↪ (A × U) ⊕ (E × U) where
  toFun u := (Equiv.sumProdDistrib A E U) (a, Equiv.sumEmpty U (Fin 0) u)
  inj' _ _ h := (Equiv.sumEmpty U (Fin 0)).injective
    (congrArg Prod.snd ((Equiv.sumProdDistrib A E U).injective h))

theorem key_place (a : A ⊕ E) (u : U ⊕ Fin 0) : key (place U a u) = a := by
  cases a <;> rfl

theorem recover (g : (A × U) ⊕ (E × U)) : place U (key g) (.inl (index g)) = g := by
  cases g <;> rfl

theorem shared {a b : A ⊕ E} {u v : U ⊕ Fin 0}
    (h : place U a u = place U b v) : a = b :=
  (key_place a u).symm.trans ((congrArg key h).trans (key_place b v))

def layout (L : IncompleteLatin R A E) (U : Type) :
    Layout R (fun _ : Filled A E => U) (fun _ => Fin 0) (A × U) (E × U) where
  place b i := place U (L.label b i)
  valid b i j hij u v _ := by
    intro h
    apply L.valid b hij
    have hu := (key_extra _).mpr h.1
    have hv := (key_extra _).mpr h.2
    rw [key_place] at hu hv
    exact ⟨hu, hv⟩
  disjoint _ _ _ _ hij _ _ _ _ _ _ h k := L.determine hij (shared h) (shared k)
  cover g hg := by
    have h : Present (key g.1, key g.2) :=
      fun p => hg ⟨(key_extra _).mp p.1, (key_extra _).mp p.2⟩
    exact ⟨⟨_, h⟩, (.inl (index g.1), .inl (index g.2)), present_left _ _,
      Prod.ext (recover _) (recover _)⟩

/-- A different maximal family may be used for every present word. -/
theorem assemble [Fintype A] [Fintype E] [Fintype U] [Nontrivial U]
    (L : IncompleteLatin R A E) (Q : Filled A E → Maximal R U) :
    Nonempty (Incomplete R (A × U) (E × U)) :=
  (layout L U).assemble
    (fun b => Incomplete.ofEmpty ((Q b).relabel (Equiv.sumEmpty U (Fin 0)).symm))
    (fun _ => inferInstance)

end Hole.Inflate

variable {R : Type} {a v s : ℕ}

/-- Inflate an incomplete classical family by a complete quantum family.
For `R = Fin 2` this is the inflation step of Lemma l:inflate. The classical
existence input is explicit and can also have zero hole size. -/
theorem IC.inflate (L : IC R v s) (Q : M R a) (ha : 2 ≤ a) (hv : 0 < v) :
    I R (a * v) (a * s) := by
  have : Nontrivial (Fin a) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; exact ha)
  obtain ⟨T⟩ := Hole.Inflate.assemble L.some (fun _ => Q.some)
  exact T.certify (ha.trans (Nat.le_mul_of_pos_right _ hv))
    (by simp [Fintype.card_prod, Nat.mul_comm]) (by simp [Fintype.card_prod, Nat.mul_comm])

end QuantumLatin
