module

public import QuantumLatin.BaseFourTwo
public import QuantumLatin.BaseIncomplete

/-! # The 17 entries of INCOMPLETE in check_alt.py

Each string is interpreted by Lean. The check covers the input format,
word count and every pair of columns of the corresponding development.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase

def data_3_1 : String := "- 12 21 12 21"

theorem test_3_1 : incompleteTest 3 1 data_3_1 = true := by decide +kernel

def data_4_1 : String := "- 31 32 21 31"

theorem test_4_1 : incompleteTest 4 1 data_4_1 = true := by decide +kernel

def data_4_2 : String := "- 1221 2231 1033 0021"

theorem test_4_2 : incompleteTest 4 2 data_4_2 = true := by decide +kernel

def data_5_2 : String := "- 2134 2431 1342 2134"

theorem test_5_2 : incompleteTest 5 2 data_5_2 = true := by decide +kernel

def data_6_2 : String := "- 3143 3541 4254 2135"

theorem test_6_2 : incompleteTest 6 2 data_6_2 = true := by decide +kernel

def data_6_3 : String := "- 004351 042352 052051 133441"

theorem test_6_3 : incompleteTest 6 3 data_6_3 = true := by decide +kernel

def data_7_2 : String := "- 4153 5462 3165 4351"

theorem test_7_2 : incompleteTest 7 2 data_7_2 = true := by decide +kernel

def data_7_3 : String := "- 143156 213563 162462 354154"

theorem test_7_3 : incompleteTest 7 3 data_7_3 = true := by decide +kernel

def data_8_2 : String := "- 5175 3274 4765 5175"

theorem test_8_2 : incompleteTest 8 2 data_8_2 = true := by decide +kernel

def data_9_1 : String := "000136324487562715853 78 41 68 27"

theorem test_9_1 : incompleteTest 9 1 data_9_1 = true := by decide +kernel

def data_9_2 : String := "000146285654831 1426 6773 3278 4251"

theorem test_9_2 : incompleteTest 9 2 data_9_2 = true := by decide +kernel

def data_10_3 : String := "- 516597 387185 648792 415975"

theorem test_10_3 : incompleteTest 10 3 data_10_3 = true := by decide +kernel

def data_11_5 : String := "- 28597a87a1 182742859a 26798391a4 15364a5367"

theorem test_11_5 : incompleteTest 11 5 data_11_5 = true := by decide +kernel

def data_13_2 : String := "- 97c9 51ba 97c4 a7b9"

theorem test_13_2 : incompleteTest 13 2 data_13_2 = true := by decide +kernel

def data_13_3 : String := "- 75b7c9 1894ba 97abb1 7385c7"

theorem test_13_3 : incompleteTest 13 3 data_13_3 = true := by decide +kernel

def data_13_5 : String := "- 3b47536ca6 326a91a4b8 3b457cb7c9 5c618795a8"

theorem test_13_5 : incompleteTest 13 5 data_13_5 = true := by decide +kernel

def data_13_6 : String := "- 16344b6c72a7 263c6887b1ca 12256b7394c9 3149548aa5b7"

theorem test_13_6 : incompleteTest 13 6 data_13_6 = true := by decide +kernel

end ClassicalBase
open ClassicalBase

theorem ic_3_1 : IC (Fin 2) 3 1 :=
  incomplete_sound data_3_1 test_3_1

theorem ic_4_1 : IC (Fin 2) 4 1 :=
  incomplete_sound data_4_1 test_4_1

theorem ic_4_2_encoded : IC (Fin 2) 4 2 :=
  incomplete_sound data_4_2 test_4_2

theorem ic_5_2 : IC (Fin 2) 5 2 :=
  incomplete_sound data_5_2 test_5_2

theorem ic_6_2 : IC (Fin 2) 6 2 :=
  incomplete_sound data_6_2 test_6_2

theorem ic_6_3 : IC (Fin 2) 6 3 :=
  incomplete_sound data_6_3 test_6_3

theorem ic_7_2 : IC (Fin 2) 7 2 :=
  incomplete_sound data_7_2 test_7_2

theorem ic_7_3 : IC (Fin 2) 7 3 :=
  incomplete_sound data_7_3 test_7_3

theorem ic_8_2 : IC (Fin 2) 8 2 :=
  incomplete_sound data_8_2 test_8_2

theorem ic_9_1 : IC (Fin 2) 9 1 :=
  incomplete_sound data_9_1 test_9_1

theorem ic_9_2 : IC (Fin 2) 9 2 :=
  incomplete_sound data_9_2 test_9_2

theorem ic_10_3 : IC (Fin 2) 10 3 :=
  incomplete_sound data_10_3 test_10_3

theorem ic_11_5 : IC (Fin 2) 11 5 :=
  incomplete_sound data_11_5 test_11_5

theorem ic_13_2 : IC (Fin 2) 13 2 :=
  incomplete_sound data_13_2 test_13_2

theorem ic_13_3 : IC (Fin 2) 13 3 :=
  incomplete_sound data_13_3 test_13_3

theorem ic_13_5 : IC (Fin 2) 13 5 :=
  incomplete_sound data_13_5 test_13_5

theorem ic_13_6 : IC (Fin 2) 13 6 :=
  incomplete_sound data_13_6 test_13_6

def incompleteBases : List (ℕ × ℕ) :=
  [(3,1),(4,1),(4,2),(5,2),(6,2),(6,3),(7,2),(7,3),(8,2),
   (9,1),(9,2),(10,3),(11,5),(13,2),(13,3),(13,5),(13,6)]

theorem incomplete_bases : ∀ p ∈ incompleteBases, IC (Fin 2) p.1 p.2 := by
  simp only [incompleteBases,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true]
  exact ⟨ic_3_1,ic_4_1,ic_4_2_encoded,ic_5_2,ic_6_2,ic_6_3,ic_7_2,ic_7_3,ic_8_2,
    ic_9_1,ic_9_2,ic_10_3,ic_11_5,ic_13_2,ic_13_3,ic_13_5,ic_13_6⟩

end QuantumLatin
