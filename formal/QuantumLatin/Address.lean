module

public import QuantumLatin.Paste

/-!
# Address coverage for the weighted construction

For an ordinary row and column the master word is read off directly.
For a mixed address it is recovered by the Latin property of the final
classical square. Only pairs of extra positions use the filler.
-/

@[expose] public section

namespace QuantumLatin.Assembly

variable {K A E R : Type} {k k' h h' : K} {e : E ↪ K}

def slot (e : E ↪ K) (k h : K) (g : Place K A E) (x : Option A) : Prop :=
  match g with
  | .inl (l,a) => l = k ∧ x = some a
  | .inr u => e u = h ∧ x = none

theorem slot_read {g : Place K A E} {x y : Option A} (p : slot e k h g x)
    (q : slot e k' h' g y) : x = y ∧ (k = k' ∨ h = h' ∧ x = none) := by
  rcases g with ⟨l,a⟩ | u
  · exact ⟨p.2.trans q.2.symm, Or.inl (p.1.symm.trans q.1)⟩
  · exact ⟨p.2.trans q.2.symm, Or.inr ⟨p.1.symm.trans q.1, p.2⟩⟩

theorem slot_write {g g' : Place K A E} {x : Option A} (p : slot e k h g x)
    (q : slot e k h g' x) : g = g' := by
  rcases g with ⟨l,a⟩ | u <;> rcases g' with ⟨l',a'⟩ | u'
  · exact congrArg Sum.inl (Prod.ext (p.1.trans q.1.symm) (Option.some.inj (p.2.symm.trans q.2)))
  · cases p.2.symm.trans q.2
  · cases p.2.symm.trans q.2
  · exact congrArg Sum.inr (e.injective (p.1.trans q.1.symm))

abbrev Block (K A E : Type) := ((K × K) × Cell A) ⊕ (E × E)
abbrev Address (K A E : Type) := Place K A E × Place K A E

variable {L : Latin (Option R) K}

def active (L : Latin (Option R) K) (e : E ↪ K) (b : K × K) : Prop :=
  L.sym none b ∈ Set.range e

structure Fits (L : Latin (Option R) K) (e : E ↪ K) (g : Address K A E)
    (b : K × K) (x : Cell A) : Prop where
  valid : Present (active L e b) x
  row : slot e b.1 (L.sym none b) g.1 x.1
  col : slot e b.2 (L.sym none b) g.2 x.2

theorem Fits.write {g g' : Address K A E} {b : K × K} {x : Cell A}
    (p : Fits L e g b x) (q : Fits L e g' b x) : g = g' :=
  Prod.ext (slot_write p.row q.row) (slot_write p.col q.col)

def represents (L : Latin (Option R) K) (e : E ↪ K) (g : Address K A E) :
    Block K A E → Prop
  | .inl (b,x) => Fits L e g b x
  | .inr (s,t) => g = (.inr s, .inr t)

theorem covered [Finite K] (L : Latin (Option R) K) (e : E ↪ K) (g : Address K A E) :
    ∃ B, represents L e g B := by
  rcases g with ⟨⟨k,a⟩|s, ⟨l,c⟩|t⟩
  · refine ⟨.inl ((k,l), some a, some c), ?_⟩
    exact Fits.mk ⟨by simp, by simp, by simp⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  · have inj : Function.Injective (fun l => L.sym none (k,l)) :=
      fun a b H => congrArg Prod.snd (L.row none (k,a) (k,b) rfl H)
    obtain ⟨l, hl⟩ := Finite.surjective_of_injective inj (e t)
    refine ⟨.inl ((k,l), some a, none), ?_⟩
    exact Fits.mk ⟨by simp, fun _ => ⟨t,hl.symm⟩, by simp⟩ ⟨rfl,rfl⟩ ⟨hl.symm,rfl⟩
  · have inj : Function.Injective (fun k => L.sym none (k,l)) :=
      fun a b H => congrArg Prod.fst (L.col none (a,l) (b,l) rfl H)
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective inj (e s)
    refine ⟨.inl ((k,l), none, some c), ?_⟩
    exact Fits.mk ⟨fun _ => ⟨s,hk.symm⟩, by simp, by simp⟩ ⟨hk.symm,rfl⟩ ⟨rfl,rfl⟩
  · exact ⟨.inr (s,t), rfl⟩

end QuantumLatin.Assembly
