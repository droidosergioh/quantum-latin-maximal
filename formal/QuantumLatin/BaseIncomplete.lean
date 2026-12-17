module

public import QuantumLatin.BaseReflection

/-! # The four-coordinate cyclic starter format used by incomplete

A hyphen in the first field requests the arithmetic progression rows.
Each of the other four fields carries one pair of digits per fixed symbol.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

/-- Base 62 in the order 0-9, a-z, A-Z. Invalid characters get a sentinel. -/
def digit (c : Char) : ℕ :=
  let n := c.toNat
  if 48 ≤ n ∧ n < 58 then n-48 else
  if 97 ≤ n ∧ n < 123 then n-87 else
  if 65 ≤ n ∧ n < 91 then n-29 else 62

def splitFields : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: cs, acc =>
    if c == ' ' then acc.reverse :: splitFields cs [] else splitFields cs (c :: acc)

def fields (text : String) : List (List Char) := splitFields text.toList []

def validDigits (l : List Char) (len n : ℕ) : Bool :=
  l.length == len && l.all fun c => decide (digit c < n)

def pairFormat (u s : ℕ) (text : String) : Bool :=
  match fields text with
  | [f,a,b,c,d] =>
    decide (2*s ≤ u ∧ u ≤ 62) &&
      (f == ['-'] || validDigits f (3*(u-2*s)) u) &&
      [a,b,c,d].all (fun t => validDigits t (2*s) u)
  | _ => false

variable {u s : ℕ} [NeZero u]

abbrev PairLetter (u s : ℕ) := Letter (Fin 1) (Fin u) (Fin s)

def regular (m : ℕ) : PairLetter u s := .inl (0,Fin.ofNat u m)

/-- The finite-only group of starters. -/
def ordinaryRows (u s : ℕ) [NeZero u] (f : List Char) : Starters 4 (Fin 1) (Fin u) (Fin s) :=
  if f == ['-'] then
    (List.range (u-2*s)).map (fun i => ![regular 0,regular i,regular (2*i),regular (3*i)])
  else
    (List.range (u-2*s)).map fun i =>
      let val (j : ℕ) := regular (u := u) (s := s) (digit (f.getD (3*i+j) '0'))
      ![regular 0,val 0,val 1,val 2]

def holeRows (u s : ℕ) [NeZero u] (j : Fin 4) (f : List Char) :
    Starters 4 (Fin 1) (Fin u) (Fin s) :=
  (List.finRange s).map fun i =>
    let e : PairLetter u s := .inr i
    let a : PairLetter u s := regular (digit (f.getD (2*i.val) '0'))
    let b : PairLetter u s := regular (digit (f.getD (2*i.val+1) '0'))
    if j = 0 then ![e,regular 0,a,b] else
    if j = 1 then ![regular 0,e,a,b] else
    if j = 2 then ![regular 0,a,e,b] else ![regular 0,a,b,e]

def incomplete (u s : ℕ) [NeZero u] (text : String) : Starters 4 (Fin 1) (Fin u) (Fin s) :=
  match fields text with
  | [f,a,b,c,d] => ordinaryRows u s f ++ holeRows u s 0 a ++ holeRows u s 1 b ++
                    holeRows u s 2 c ++ holeRows u s 3 d
  | _ => []

def incompleteTest (u s : ℕ) [NeZero u] (text : String) : Bool :=
  let l := incomplete u s text
  pairFormat u s text && l.length * u == area u s && check (encode u Fin.val) l

theorem incomplete_keys (text : String) (h : incompleteTest u s text = true) :
    ∀ i j, i < j → (keys (incomplete u s text) i j).Nodup :=
  check_sound (Bool.and_eq_true_iff.mp h).2

theorem incomplete_sound (text : String) (h : incompleteTest u s text = true) :
    IC (Fin 2) u s := by
  apply certify (incomplete u s text) (by simp) (by simp) _ (incomplete_keys text h)
  rw [Fintype.card_fin]
  exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

end QuantumLatin.ClassicalBase
