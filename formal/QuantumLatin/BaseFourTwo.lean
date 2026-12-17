module

public import QuantumLatin.BaseDevelopment

/-! # The early incomplete classical premise of ordinary size four and hole size two -/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase

def fourTwo : Starters 4 Unit (Fin 4) (Fin 2) :=
  let n (a : Fin 4) : Letter Unit (Fin 4) (Fin 2) := .inl ((),a)
  let e (a : Fin 2) : Letter Unit (Fin 4) (Fin 2) := .inr a
  [![e 0,n 0,n 1,n 2], ![e 1,n 0,n 2,n 1],
   ![n 0,e 0,n 2,n 2], ![n 0,e 1,n 3,n 1],
   ![n 0,n 1,e 0,n 0], ![n 0,n 3,e 1,n 3],
   ![n 0,n 0,n 0,e 0], ![n 0,n 2,n 1,e 1]]

theorem fourTwo_keys : ∀ i j, i < j → (keys fourTwo i j).Nodup :=
  (test_iff _).mp (by decide)

end ClassicalBase

/-- All 32 allowed pairs occur in each of the six projections.
The starter blocks are 1221, 2231, 1033 and 0021. -/
theorem ic_4_2 : IC (Fin 2) 4 2 :=
  ClassicalBase.certify ClassicalBase.fourTwo (by simp) (by simp)
    (by rw [Fintype.card_fin]; decide) ClassicalBase.fourTwo_keys

end QuantumLatin
