module

public import QuantumLatin.ClassicalMasterTail
public import QuantumLatin.ClassicalMasterTwo

/-!
# Finite closure for four classical squares

The twenty-two numerical bases are explicit hypotheses. For every other
order up to 487 the kernel checks a disjunction of elementary arithmetic
tests. The witnesses come from the choices in plan4 in check_alt.py.
Only the small lists of possible divisors and triples are needed here.
-/

@[expose] public section

namespace QuantumLatin
namespace ClassicalMaster

/-- The nineteen starter tables together with the separate orders 22, 46 and 74. -/
def bases : List ℕ :=
  [12, 14, 15, 18, 20, 21, 22, 24, 26, 28, 30, 33, 34, 36, 38, 39, 42, 44, 46, 48, 52, 74]

/-- The entire external premise, stated in the existing Latin formulation. -/
def Bases : Prop := ∀ n : ℕ, n ∈ bases → C (Fin 4) n

/-- Include the singleton as a filler. -/
abbrev allowed (n : ℕ) : Prop := n = 1 ∨ (5 ≤ n ∧ n ≠ 6 ∧ n ≠ 10)

private abbrev prior (n a : ℕ) : Prop := a < n ∧ allowed a

private def divisors : List ℕ := [5,7,8,9,11,12,13]

private def selectors : List (ℕ × ℕ × ℕ) :=
  [(7,1,0), (7,5,0), (7,1,1), (7,1,5), (7,5,5),
   (8,1,0), (8,5,0), (8,1,1), (8,1,5), (8,5,5), (8,5,7),
   (9,1,5), (9,5,7), (9,5,8)]

private abbrev productOK (n a : ℕ) : Prop :=
  a * (n/a) = n ∧ prior n a ∧ prior n (n/a)

private abbrev masterOK (n : ℕ) (d : ℕ × ℕ × ℕ) : Prop :=
  let k := d.1
  let s := d.2.1
  let t := d.2.2
  let m := (n-s-t)/k
  m*k+s+t = n ∧ primary 6 k ∧ s ≤ k ∧ t ≤ k ∧ 5 ≤ m ∧
    prior n m ∧ prior n (m+1) ∧ prior n s ∧
    (t = 0 ∨ (prior n (m+2) ∧ prior n t))

private abbrev step (n : ℕ) : Prop :=
  primary 4 n ∨ n ∈ bases ∨
    (∃ a ∈ divisors, productOK n a) ∨ (∃ d ∈ selectors, masterOK n d)

set_option synthInstance.maxSize 256 in
/-- This check contains no Latin families or other noncomputable predicates.
All order identities and all recursive preconditions are part of the test. -/
private theorem checked : ∀ i : Fin 488, allowed i.val → step i.val := by
  decide +kernel

private theorem close {n : ℕ} (input : Bases)
    (ih : ∀ a, prior n a → C (Fin 4) a) (ok : step n) : C (Fin 4) n := by
  rcases ok with field | direct | ⟨a, _, e, ha, hb⟩ | ⟨⟨k,s,t⟩, _, h⟩
  · exact of_primary (by decide) field
  · exact input n direct
  · exact e ▸ (ih a ha).mul (ih _ hb)
  · let m := (n-s-t)/k
    obtain ⟨e, h₆, hs, ht, hm, h₀, h₁, fs, extra⟩ := h
    have master : C (Fin 6) k := of_primary le_rfl h₆
    have L : C (Fin 4) (m*k+s+t) := by
      rcases extra with z | ⟨h₂,ft⟩
      · change t = 0 at z
        rw [z, Nat.add_zero]
        exact classical_master_one (ih m h₀) (ih _ h₁) (ih _ fs) master hs
      · exact classical_master_two hm (ih m h₀) (ih _ h₁) (ih _ h₂)
          (ih _ fs) (ih _ ft) master hs ht
    exact e ▸ L

/-- The complete finite range, with all recursive dependencies discharged. -/
theorem finite_four (input : Bases) :
    ∀ n : ℕ, n ≤ 487 → allowed n → C (Fin 4) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h hn
    apply close input _ (checked ⟨n, by omega⟩ hn)
    exact fun a ha => ih a ha.1 (ha.1.le.trans h) ha.2

end ClassicalMaster

/-- Four mutually orthogonal classical squares for every order from eleven,
conditional only on the list of twenty-two explicit small arrays. -/
theorem classical_four_ge_eleven (input : ClassicalMaster.Bases) :
    ∀ n : ℕ, 11 ≤ n → C (Fin 4) n := by
  apply classical_four_tail
  intro n hn h
  exact ClassicalMaster.finite_four input n h (.inr ⟨by omega, by omega, by omega⟩)

/-- The complete classical premise for the finite certificate and its continuation. -/
theorem classical_four_of_bases (input : ClassicalMaster.Bases) :
    ∀ n : ℕ, 5 ≤ n → n ≠ 6 → n ≠ 10 → C (Fin 4) n := by
  intro n hn h₆ h₁₀
  by_cases h : 11 ≤ n
  · exact classical_four_ge_eleven input n h
  · exact ClassicalMaster.finite_four input n (by omega) (.inr ⟨hn,h₆,h₁₀⟩)

end QuantumLatin
