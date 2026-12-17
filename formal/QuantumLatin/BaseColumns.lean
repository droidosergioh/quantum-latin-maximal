module

public import QuantumLatin.BaseRadix

/-! # The common six-coordinate starter format of complete

The first two columns are prescribed by the number of orbits and fixed
symbols. Each later column is a base-62 string, with the successive
hyphens of that column labelled by distinct fixed symbols in order.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

abbrev Label (o : ℕ) (G : Type) (s : ℕ) := Letter (Fin o) G (Fin s)

namespace Radix
variable {G : Type} [Fintype G] (r : Radix G) (o s : ℕ) [NeZero o]

def normal (x : ℕ) : Label o G s :=
  .inl (Fin.ofNat o (x/r.q),r.read (x%r.q))

/-- The order on the fixed labels restarts at the beginning of each column. -/
def decode : List Char → List (Fin s) → List (Label o G s)
  | [], _ => []
  | c :: cs, es =>
    if c == '-' then
      match es with
      | [] => []
      | e :: tail => .inr e :: decode cs tail
    else r.normal o s (digit c) :: decode cs es

def column (l : List Char) : List (Label o G s) := r.decode o s l (List.finRange s)

def first : List (Label o G s) :=
  if o = 2 then
    List.replicate (2*r.q) (r.normal o s 0) ++ List.replicate (2*r.q) (r.normal o s r.q)
  else
    List.replicate (r.q+s) (r.normal o s 0) ++ (List.finRange s).map Sum.inr

def second : List (Label o G s) :=
  if o = 2 then
    let range := (List.range (2*r.q)).map (r.normal o s)
    range ++ range
  else
    (List.range r.q).map (r.normal o s) ++ (List.finRange s).map Sum.inr ++
      List.replicate s (r.normal o s 0)

def shape (k : ℕ) (text : String) : Bool :=
  let n := if o = 2 then 4*r.q else r.q+2*s
  decide (o = 1 ∨ (o = 2 ∧ s = 0)) && decide (o*r.q ≤ 62) &&
    (fields text).length == k &&
    (fields text).all fun l => l.length == n && l.count '-' == s &&
      l.all (fun c => c == '-' || decide (digit c < o*r.q))

def six (text : String) : Starters 6 (Fin o) G (Fin s) :=
  match fields text with
  | [a,b,c,d] =>
    let rows := (r.first o s).zip ((r.second o s).zip ((r.column o s a).zip
      ((r.column o s b).zip ((r.column o s c).zip (r.column o s d)))))
    rows.map fun ⟨x,y,z,t,u,v⟩ => ![x,y,z,t,u,v]
  | _ => []

variable [AddCommGroup G]

def sixTest (text : String) : Bool :=
  let l := r.six o s text
  r.shape o s 4 text && l.length * r.q == area (o*r.q) s &&
    check (encode r.q r.index) l

theorem six_keys (text : String) (h : r.sixTest o s text = true) :
    ∀ i j, i < j → (keys (r.six o s text) i j).Nodup :=
  check_sound (Bool.and_eq_true_iff.mp h).2

theorem six_sound (text : String) (h : r.sixTest o s text = true) :
    IC (Fin 4) (o*r.q) s := by
  apply certify (r.six o s text) (by rw [Fintype.card_fin,r.card]) (Fintype.card_fin s) _
    (r.six_keys o s text h)
  rw [r.card]
  exact eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

end Radix

end QuantumLatin.ClassicalBase
