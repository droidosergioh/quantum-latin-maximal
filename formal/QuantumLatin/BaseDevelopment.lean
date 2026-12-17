module

public import QuantumLatin.BaseWords

/-! # Common translation in any finite additive group

Regular symbols carry an orbit label. All extra symbols are fixed.
The missing extra-extra pair is detected by the distinguished null key.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase
open Hole

abbrev Letter (O G E : Type) := (O × G) ⊕ E
abbrev Key (O G E : Type) := Option ((O × O × G) ⊕ (O × E) ⊕ (E × O))

variable {O G E : Type} {d k : ℕ}

def shift [Add G] (t : G) : Letter O G E → Letter O G E
  | .inl (a,x) => .inl (a,x+t)
  | .inr e => .inr e

def key [Sub G] : Letter O G E → Letter O G E → Key O G E
  | .inl (a,x), .inl (b,y) => some (.inl (a,b,x-y))
  | .inl (a,_), .inr f => some (.inr (.inl (a,f)))
  | .inr e, .inl (b,_) => some (.inr (.inr (e,b)))
  | .inr _, .inr _ => none

variable [AddCommGroup G]

theorem key_shift (x y : Letter O G E) (t : G) :
    key (shift t x) (shift t y) = key x y := by
  rcases x with ⟨a,x⟩|e <;> rcases y with ⟨b,y⟩|f <;> simp [key,shift]

theorem key_present (x y : Letter O G E) : key x y ≠ none ↔ Present (x,y) := by
  rcases x with ⟨a,x⟩|e <;> rcases y with ⟨b,y⟩|f <;> simp [key]

theorem shift_free {x y : Letter O G E} (p : key x y ≠ none) {t u : G}
    (a : shift t x = shift u x) (b : shift t y = shift u y) : t = u := by
  rcases x with ⟨i,x⟩|e
  · simpa only [shift,Sum.inl.injEq,Prod.mk.injEq,true_and,add_right_inj] using a
  rcases y with ⟨i,y⟩|f
  · simpa only [shift,Sum.inl.injEq,Prod.mk.injEq,true_and,add_right_inj] using b
  exact False.elim (p rfl)

theorem nodup_map_get {α β : Type} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) {a b : Fin l.length} (e : f (l.get a) = f (l.get b)) : a = b := by
  have hh (i : Fin l.length) :
      (l.map f).get ⟨i.val,by simp⟩ = f (l.get i) := by simp
  have eq := h.get_inj_iff.mp ((hh a).trans (e.trans (hh b).symm))
  exact Fin.ext (congrArg (@Fin.val (l.map f).length) eq)

abbrev Starters (d : ℕ) (O G E : Type) := List (Fin d → Letter O G E)

def keys (l : Starters d O G E) (i j : Fin d) : List (Key O G E) :=
  none :: l.map (fun r => key (r i) (r j))

def develop (l : Starters d O G E) (u : Fin l.length × G) (i : Fin d) :=
  shift u.2 (l.get u.1 i)

def test [DecidableEq G] [DecidableEq O] [DecidableEq E] (l : Starters d O G E) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j =>
    if i < j then decide (keys l i j).Nodup else true

theorem test_iff [DecidableEq G] [DecidableEq O] [DecidableEq E] (l : Starters d O G E) :
    test l = true ↔ ∀ i j, i < j → (keys l i j).Nodup := by
  simp [test,List.all_eq_true,imp_iff_not_or]

theorem good_pair {l : Starters d O G E} {i j : Fin d} (h : (keys l i j).Nodup) :
    (∀ u, Present (develop l u i,develop l u j)) ∧
    ∀ x y, develop l x i = develop l y i → develop l x j = develop l y j → x = y := by
  obtain ⟨no,dup⟩ := List.nodup_cons.mp h
  have ok (a : Fin l.length) : key (l.get a i) (l.get a j) ≠ none :=
    fun e => no (List.mem_map.mpr ⟨l.get a,List.get_mem l a,e⟩)
  constructor
  · intro u
    rw [← key_present,develop,develop,key_shift]
    exact ok _
  rintro ⟨a,t⟩ ⟨b,u⟩ ei ej
  have e : key (l.get a i) (l.get a j) = key (l.get b i) (l.get b j) := by
    rw [← key_shift _ _ t,← key_shift (l.get b i) (l.get b j) u]
    exact congrArg₂ key ei ej
  obtain rfl : a = b := nodup_map_get dup (a := a) (b := b) e
  exact Prod.ext rfl (shift_free (ok a) ei ej)

theorem valid_develop {l : Starters d O G E}
    (h : ∀ i j, i < j → (keys l i j).Nodup) : Valid (develop l) := by
  constructor
  · intro i j ne u
    rcases lt_or_gt_of_ne ne with a|a
    · exact (good_pair (h _ _ a)).1 u
    · exact fun both => (good_pair (h _ _ a)).1 u both.symm
  · intro i j ne x y ei ej
    rcases lt_or_gt_of_ne ne with a|a
    · exact (good_pair (h _ _ a)).2 _ _ ei ej
    · exact (good_pair (h _ _ a)).2 _ _ ej ei

theorem certify [Fintype O] [Fintype G] [Fintype E] {v s : ℕ}
    (l : Starters (k+2) O G E)
    (ord : Fintype.card O * Fintype.card G = v) (ext : Fintype.card E = s)
    (count : l.length * Fintype.card G = area v s)
    (h : ∀ i j, i < j → (keys l i j).Nodup) : IC (Fin k) v s := by
  have eq : Fintype.card (O × G) = v := (Fintype.card_prod _ _).trans ord
  rw [← eq,← ext]
  apply of_words (valid_develop h)
  rw [Fintype.card_prod,Fintype.card_fin,eq,ext,count]

end QuantumLatin.ClassicalBase
