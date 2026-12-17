module

public import QuantumLatin.SwitchGraph

/-!
# Small prime companions

These explicit graph certificates use the identity on the squares and
multiplication by β on the nonsquares. The final parameter t witnesses
that the two graph points at 1 and t already detect every frequency.
-/

@[expose] public section

namespace QuantumLatin.Switch.Primes

variable {m n : ℕ} [NeZero n]

def piece (β x : ZMod n) : ZMod n :=
  if ∃ t : ZMod n, t * t = x then x else β * x

def Tests (f : ZMod n → ZMod n) (d : Fin m → ZMod n) (t : ZMod n) : Prop :=
  (∀ i a, d i * a = 0 → a = 0) ∧
  (∀ i j a, i ≠ j → d i * a = d j * a → a = 0) ∧
  f 0 = 0 ∧
  (∀ x y, f x = f y → x = y) ∧
  (∀ i x y, f x - d i * x = f y - d i * y → x = y) ∧
  (∀ r c, r + f 1 * c = 0 → t * r + f t * c = 0 → r = 0 ∧ c = 0)

theorem realize (β : ZMod n) (d : Fin m → ZMod n) (t : ZMod n)
    (h : Tests (piece β) d t) : HasCompanions m n := by
  obtain ⟨reg,dist,orig,perm,shifted,span⟩ := h
  exact Graph.zmod ⟨piece β,d,reg,dist,orig,perm,shifted⟩ t span

theorem seven : HasCompanions 1 7 :=
  realize 2 (fun _ => 3) 3 (by unfold Tests; decide +kernel)

theorem eleven : HasCompanions 2 11 :=
  realize 3 (fun i => if i = 0 then 4 else 9) 2 (by unfold Tests; decide +kernel)

theorem thirteen : HasCompanions 2 13 :=
  realize 3 (fun i => if i = 0 then 4 else 8) 2 (by unfold Tests; decide +kernel)

theorem seventeen : HasCompanions 2 17 :=
  realize 2 (fun i => if i = 0 then 3 else 8) 3 (by unfold Tests; decide +kernel)

theorem nineteen : HasCompanions 2 19 :=
  realize 4 (fun i => if i = 0 then 5 else 16) 2 (by unfold Tests; decide +kernel)

theorem twentyThree : HasCompanions 2 23 :=
  realize 2 (fun i => if i = 0 then 3 else 14) 5 (by unfold Tests; decide +kernel)

theorem twentyNine : HasCompanions 2 29 :=
  realize 4 (fun i => if i = 0 then 5 else 12) 2 (by unfold Tests; decide +kernel)

theorem fortyOne : HasCompanions 2 41 :=
  realize 2 (fun i => if i = 0 then 3 else 16) 3 (by unfold Tests; decide +kernel)

end QuantumLatin.Switch.Primes
