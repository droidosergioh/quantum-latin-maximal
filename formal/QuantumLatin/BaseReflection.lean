module

public import QuantumLatin.BaseDevelopment

/-! # A kernel-reducible check for starter keys

A bit in a natural number records an already encountered code. Soundness
requires only that equal keys get equal codes, so even a coding collision
can never cause an invalid certificate to be accepted.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

variable {α G E O : Type} {k d : ℕ}

def fresh (code : α → ℕ) : ℕ → List α → Bool
  | _, [] => true
  | seen, x :: xs =>
    if seen.testBit (code x) then false else fresh code (seen ||| 2 ^ code x) xs

theorem fresh_sound (code : α → ℕ) (l : List α) (seen : ℕ) (h : fresh code seen l = true) :
    l.Nodup ∧ ∀ x ∈ l, seen.testBit (code x) = false := by
  induction l generalizing seen with
  | nil => simp
  | cons a l ih =>
    rw [fresh] at h
    split at h
    · contradiction
    rename_i missed
    have off := Bool.eq_false_iff.mpr missed
    obtain ⟨dist,unused⟩ := ih _ h
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not] at unused
    refine ⟨List.nodup_cons.mpr ⟨fun ha => (unused a ha).2 rfl,dist⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact off
    exact (unused x e).1

def pairs (d : ℕ) (p : Fin d → Fin d → Bool) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j => if i < j then p i j else true

theorem pairs_iff (p : Fin d → Fin d → Bool) :
    pairs d p = true ↔ ∀ i j, i < j → p i j = true := by
  simp [pairs,List.all_eq_true,imp_iff_not_or]

variable [AddCommGroup G]

def check (code : Key O G E → ℕ) (l : Starters d O G E) : Bool :=
  pairs d fun i j => fresh code 0 (keys l i j)

theorem check_sound {code : Key O G E → ℕ} {l : Starters d O G E} (h : check code l = true) :
    ∀ i j, i < j → (keys l i j).Nodup := by
  intro i j ij
  exact (fresh_sound code _ 0 ((pairs_iff _).mp h i j ij)).1

/-- Orbit pairs first, then the two possible sides of an extra letter. -/
def encode {o s : ℕ} (q : ℕ) (index : G → ℕ) : Key (Fin o) G (Fin s) → ℕ
  | none => 0
  | some (.inl (a,b,g)) => 1 + (a.val * o + b.val) * q + index g
  | some (.inr (.inl (a,e))) => 1 + o*o*q + a.val*s + e.val
  | some (.inr (.inr (e,a))) => 1 + o*o*q + o*s + e.val*o + a.val

theorem checked [Fintype O] [Fintype G] [Fintype E] {v s : ℕ}
    (l : Starters (k+2) O G E) (code : Key O G E → ℕ)
    (ord : Fintype.card O * Fintype.card G = v) (ext : Fintype.card E = s)
    (count : l.length * Fintype.card G = area v s)
    (pass : check code l = true) : IC (Fin k) v s :=
  certify l ord ext count (check_sound pass)

end QuantumLatin.ClassicalBase
