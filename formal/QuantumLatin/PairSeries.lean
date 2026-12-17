module

public import QuantumLatin.Cutoff
public import QuantumLatin.ClassicalMaster
public import QuantumLatin.Holes
public import QuantumLatin.SwitchCases
public import QuantumLatin.Hilbert

/-!
# Consecutive progressions for the pair bound

Each row checked in the finite part has conclusion M or I. For the infinite
part we work from the end of each finite list backwards. Its starting term
is then an ordinary natural number, with all modular arithmetic absorbed
in the checked equality between successive indices.
-/

@[expose] public section

namespace QuantumLatin.Pair

variable {a b k h i u : ℕ} {ps : List (ℕ × ℕ)}

/-- Supply one more witness for a run of equal weights. -/
theorem take (A : I (Fin 2) a b) (rest : Weights.Available (I (Fin 2) a) ps) :
    Weights.Available (I (Fin 2) a) ((b,i) :: ps) :=
  Weights.available_cons.mpr ⟨fun _ => A, rest⟩

/-- A list using all k positions has no zero-weight premise. -/
theorem exact_fit (eq : Weights.slots ps = k) :
    Weights.slots ps < k → M (Fin 2) a := by omega

/-- The order a and every subsequent order in its class. -/
def Series (a : ℕ) : Prop := ∀ t : ℕ, M (Fin 2) (a + 120 * t)

theorem begin_series (H : ClassicalMaster.Bases) (hk : 11 ≤ k)
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I (Fin 2) 120) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (Z : M (Fin 2) 120) (F : h = 0 ∨ M (Fin 2) h) :
    Series (120 * k + h) :=
  M.weighted_progression (by omega) (classical_three_progression H k hk)
    ps input fits sum (Z.incomplete (by decide)) F

theorem prepend (A : M (Fin 2) a) (rest : Series (a + 120)) : Series a := by
  intro t
  cases t with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using A
  | succ t =>
    rw [Nat.mul_succ, Nat.add_comm (120 * t), ← Nat.add_assoc]
    exact rest t

/-- Every series in an interval of consecutive starting values. -/
def Run (a k : ℕ) : Prop := ∀ i : ℕ, i < k → Series (a + i)

theorem singleton (A : Series a) : Run a 1 := by
  intro i hi
  have : i = 0 := by omega
  subst i
  exact A

theorem append (L : Run a k) (R : Run (a + k) h) : Run a (k + h) := by
  intro j hj
  by_cases lt : j < k
  · exact L j lt
  have e : a + j = a + k + (j - k) := by omega
  rw [e]
  exact R (j - k) (by omega)

theorem cover (A : Run a 120) {n : ℕ} (hn : a ≤ n) : M (Fin 2) n := by
  have e : n = a + (n-a)%120 + 120*((n-a)/120) := by
    have := Nat.mod_add_div (n-a) 120
    omega
  rw [e]
  exact A _ (Nat.mod_lt _ (by decide)) _

end QuantumLatin.Pair

