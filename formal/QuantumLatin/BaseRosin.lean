module

public import QuantumLatin.BaseIncomplete
public import QuantumLatin.BaseFill

/-! # Rosin's order 22 construction

The parameters and the rotation are those of rosin22 in check_alt.py.
The value 21 is the fixed symbol. We also check the period of the action,
the length and the multiplicities separately from the difference test.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalBase

def rosinR : List (Fin 6 → ℕ) :=
  [![21,0,0,0,1,4],
   ![0,1,4,21,14,14],
   ![0,6,16,3,11,8],
   ![0,4,6,16,12,3],
   ![0,7,11,14,3,17],
   ![0,10,3,0,7,11]]

def rosinF : List (Fin 6 → ℕ) :=
  [![0,11,19,7,18,5],
   ![0,18,12,6,9,15],
   ![0,3,9,8,5,20],
   ![0,2,13,17,1,18],
   ![0,5,1,18,20,10]]

def rosinStep (x : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  let a := x (![2,0,1,5,3,4] i)
  if a = 21 then 21 else 16*a%21

def rosinRows : List (Fin 6 → ℕ) :=
  rosinF ++ rosinR.flatMap fun r => [r,rosinStep r,rosinStep (rosinStep r)]

def rosin : Starters 6 (Fin 1) (Fin 21) (Fin 1) :=
  rosinRows.map fun r i => if r i = 21 then .inr 0 else regular (r i)

theorem rosin_parameters :
    (rosinR.all fun r => (List.finRange 6).all fun i =>
      rosinStep (rosinStep (rosinStep r)) i == r i) = true ∧
    rosin.length = 23 ∧
    ((List.finRange 6).all fun i =>
      (rosinRows.map (fun x => x i)).count 21 == 1 &&
      rosinRows.all fun r => decide (r i ≤ 21)) = true := by decide +kernel

theorem pass_22 : check (encode 21 Fin.val) rosin = true := by decide +kernel

end ClassicalBase

open ClassicalBase

theorem table_ic_22 : IC (Fin 4) 21 1 :=
  checked rosin (encode 21 Fin.val) (by simp) (Fintype.card_fin 1)
    (by rw [rosin_parameters.2.1,Fintype.card_fin]; decide) pass_22

theorem c4_22 : C (Fin 4) 22 :=
  fill table_ic_22 (c_one _)

end QuantumLatin
