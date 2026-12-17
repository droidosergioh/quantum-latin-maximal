module

public import QuantumLatin.BaseColumns

/-! # The starter number as an additional, untranslated coordinate -/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase
open Hole

variable {d : ℕ} {O G : Type} [AddCommGroup G]
  {l : Starters d O G (Fin 0)}

def numbered (l : Starters d O G (Fin 0)) (name : Fin l.length ↪ O × G)
    (u : Fin l.length × G) : Fin (d+1) → Letter O G (Fin 0) :=
  Fin.lastCases (.inl (name u.1)) (develop l u)

/-- Once the starter number is known, any single translated entry determines the shift. -/
theorem recover (name : Fin l.length ↪ O × G) (x y : Fin l.length × G) (i : Fin d)
    (he : name x.1 = name y.1) (hi : develop l x i = develop l y i) : x = y := by
  rcases x with ⟨a,t⟩
  rcases y with ⟨b,u⟩
  obtain rfl : a = b := name.injective he
  have p : key (l.get a i) (l.get a i) ≠ none := (key_present _ _).mpr (all_present _)
  exact Prod.ext rfl (shift_free p hi hi)

theorem valid_numbered (name : Fin l.length ↪ O × G) (h : Valid (develop l)) :
    Valid (numbered l name) := by
  refine ⟨fun _ _ _ _ => all_present _,?_⟩
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    intro ne x y ei ej <;>
    simp only [numbered,Fin.lastCases_last,Fin.lastCases_castSucc,Sum.inl.injEq] at ei ej
  · exact False.elim (ne rfl)
  · exact recover name x y _ ei ej
  · exact recover name x y _ ej ei
  · exact h.separate _ _ (fun e => ne (congrArg Fin.castSucc e)) x y ei ej

def table_15 : String := "3b91860d75c42ae da73eb9641c8520 265a04c19d387be"

def five15 : Starters 5 (Fin 1) (Fin 15) (Fin 0) :=
  let r := Radix.cyclic 15
  match fields table_15 with
  | [a,b,c] =>
    let rows := (r.first 1 0).zip ((r.second 1 0).zip ((r.column 1 0 a).zip
      ((r.column 1 0 b).zip (r.column 1 0 c))))
    rows.map fun ⟨x,y,z,t,u⟩ => ![x,y,z,t,u]
  | _ => []

theorem pass_15 : (Radix.cyclic 15).shape 1 0 3 table_15 = true ∧
    five15.length = 15 ∧ check (encode 15 Fin.val) five15 = true := by decide +kernel

def name15 : Fin five15.length ↪ Fin 1 × Fin 15 where
  toFun i := (0,Fin.cast pass_15.2.1 i)
  inj' _ _ eq := Fin.cast_injective pass_15.2.1 (congrArg Prod.snd eq)

theorem valid_15 : Valid (numbered five15 name15) :=
  valid_numbered name15 (valid_develop (check_sound pass_15.2.2))

theorem count_15 : Fintype.card (Fin five15.length × Fin 15) =
    area (Fintype.card (Fin 1 × Fin 15)) (Fintype.card (Fin 0)) := by
  simp only [Fintype.card_prod,Fintype.card_fin,pass_15.2.1]
  decide

end ClassicalBase

open ClassicalBase

theorem c4_15 : C (Fin 4) 15 := by
  have h := of_words (k := 4) valid_15 count_15
  simp only [Fintype.card_prod,Fintype.card_fin,one_mul] at h
  exact h.complete

end QuantumLatin
