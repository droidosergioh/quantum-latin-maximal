module

public import QuantumLatin.HoleTransport

/-! # From words to the public incomplete classical predicate -/

@[expose] public section
noncomputable section

namespace QuantumLatin.ClassicalBase
open Hole

variable {W A E : Type} {k d : ℕ}

abbrev Allowed (A E : Type) := {x : Hole.Cell A E // Present x}

/-- An allowed address is either ordinary in its first coordinate or
extra in its first coordinate and ordinary in its second. -/
def allowedEquiv (A E : Type) : (A × (A ⊕ E) ⊕ E × A) ≃ Allowed A E where
  toFun
    | .inl (a,b) => ⟨(.inl a,b),present_left _ _⟩
    | .inr (e,a) => ⟨(.inr e,.inl a),present_right _ _⟩
  invFun
    | ⟨(.inl a,b),_⟩ => .inl (a,b)
    | ⟨(.inr e,.inl a),_⟩ => .inr (e,a)
    | ⟨(.inr e,.inr f),h⟩ => False.elim (not_present e f h)
  left_inv x := by rcases x with ⟨a,b⟩|⟨e,a⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨a|e,b|f⟩,h⟩ <;> first | rfl | exact False.elim (not_present e f h)

def area (v s : ℕ) := v*(v+s)+s*v

/-- All two-column projections on a word family avoid the hole square
and separate any two different indices. -/
structure Valid (w : W → Fin d → A ⊕ E) : Prop where
  present : ∀ i j, i ≠ j → ∀ u, Present (w u i,w u j)
  separate : ∀ i j, i ≠ j → ∀ x y, w x i = w y i → w x j = w y j → x = y

namespace Valid
variable {w : W → Fin d → A ⊕ E} (h : Valid w)

def project (i j : Fin d) (ne : i ≠ j) (u : W) : Allowed A E :=
  ⟨(w u i,w u j),h.present i j ne u⟩

theorem projection [Fintype W] [Fintype A] [Fintype E]
    (count : Fintype.card W = area (Fintype.card A) (Fintype.card E))
    (i j : Fin d) (ne : i ≠ j) : Function.Bijective (h.project i j ne) := by
  let _ := Fintype.ofEquiv _ (allowedEquiv A E)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have eq := congrArg Subtype.val he
    exact h.separate i j ne x y (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · rw [count,← Fintype.card_congr (allowedEquiv A E)]
    simp only [Fintype.card_sum,Fintype.card_prod,area]

end Valid

variable {w : W → Fin (k+2) → A ⊕ E}

/-- Use a chosen row at every filled address. The omitted values are
assigned the first address symbol and never enter a condition. -/
theorem of_words [Fintype W] [Fintype A] [Fintype E] (h : Valid w)
    (count : Fintype.card W = area (Fintype.card A) (Fintype.card E)) :
    IC (Fin k) (Fintype.card A) (Fintype.card E) := by
  classical
  have ne : (0 : Fin (k+2)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (k+1))).symm
  let b := Equiv.ofBijective _ (h.projection count 0 1 ne)
  let pick (x : Hole.Cell A E) (p : Present x) := b.symm ⟨x,p⟩
  have addr (x) (p : Present x) : (w (pick x p) 0,w (pick x p) 1) = x :=
    congrArg Subtype.val (b.apply_symm_apply ⟨x,p⟩)
  let f (i : Fin k) (x : Hole.Cell A E) :=
    if p : Present x then w (pick x p) i.succ.succ else x.1
  have val (i : Fin k) (x) (p : Present x) : f i x = w (pick x p) i.succ.succ :=
    dite_eq_left p
  have eq {x y} (p : Present x) (q : Present y) (e : pick x p = pick y q) : x = y := by
    exact (addr x p).symm.trans ((congrArg (fun u => (w u 0,w u 1)) e).trans (addr y q))
  have one (i : Fin k) : (1 : Fin (k+2)) ≠ i.succ.succ :=
    fun e => i.succ_ne_zero (Fin.succ_inj.mp e.symm)
  suffices Nonempty (IncompleteLatin (Fin k) A E) from this.some.certify rfl rfl
  refine ⟨⟨f,?_,?_,?_,?_,?_⟩⟩
  · intro i x y p q row sym
    rw [val _ _ p,val _ _ q] at sym
    exact eq p q (h.separate 0 _ i.succ.succ_ne_zero.symm _ _
      ((congrArg Prod.fst (addr x p)).trans (row.trans (congrArg Prod.fst (addr y q)).symm)) sym)
  · intro i x y p q col sym
    rw [val _ _ p,val _ _ q] at sym
    exact eq p q (h.separate 1 _ (one i) _ _
      ((congrArg Prod.snd (addr x p)).trans (col.trans (congrArg Prod.snd (addr y q)).symm)) sym)
  · intro i j x y p q ij ei ej
    rw [val _ _ p,val _ _ q] at ei ej
    exact eq p q (h.separate _ _ (by simpa only [ne_eq,Fin.succ_inj] using ij) _ _ ei ej)
  · intro i x p extra
    rw [val _ _ p] at extra
    have e := addr x p
    have u : w (pick x p) 0 = x.1 := congrArg Prod.fst e
    have v : w (pick x p) 1 = x.2 := congrArg Prod.snd e
    rw [← u,← v]
    exact ⟨fun hx => h.present 0 _ i.succ.succ_ne_zero.symm _ ⟨hx,extra⟩,
      fun hx => h.present 1 _ (one i) _ ⟨hx,extra⟩⟩
  · intro i j x p ei ej
    rw [val _ _ p] at ei ej
    by_contra ij
    have d : i.succ.succ ≠ j.succ.succ := by simpa only [ne_eq,Fin.succ_inj] using ij
    exact h.present _ _ d _ ⟨ei,ej⟩

end QuantumLatin.ClassicalBase
