module

public import QuantumLatin.BaseIncomplete
public import QuantumLatin.BaseFields

/-! # The V(4,9) construction at order 46

Use all ninth roots of unity modulo 37, in increasing order. The zero
starter gives the 37 ordinary constant words. The remaining starters
are the six rotations of each root's row, with its own fixed label.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase

def roots37 : List ℕ := (List.range 37).filter fun t => t^9 % 37 == 1

theorem roots37_count : roots37.length = 9 := by decide +kernel

def rootRow (j : Fin 9) : Fin 6 → PairLetter 37 9 :=
  let t := roots37.get (Fin.cast roots37_count.symm j)
  let f (a : ℕ) : PairLetter 37 9 := regular (t*a)
  ![.inr j,f 0,f 1,f 3,f 2,f 8]

def vector46 : Starters 6 (Fin 1) (Fin 37) (Fin 9) :=
  (fun _ => regular 0) :: (List.finRange 9).flatMap fun j =>
    (List.finRange 6).map fun i k => rootRow j (i+k)

theorem vector46_count : vector46.length = 55 := by decide +kernel

theorem pass_46 : check (encode 37 Fin.val) vector46 = true := by decide +kernel

end ClassicalBase

open ClassicalBase

theorem table_ic_46 : IC (Fin 4) 37 9 :=
  checked vector46 (encode 37 Fin.val) (by simp) (Fintype.card_fin 9)
    (by rw [vector46_count,Fintype.card_fin]; decide) pass_46

theorem c4_46 : C (Fin 4) 46 := fill table_ic_46 c4_9

end QuantumLatin
