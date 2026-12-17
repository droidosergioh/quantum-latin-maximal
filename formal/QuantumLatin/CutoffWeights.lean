module

public import QuantumLatin.HoleFill
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted construction from a list of multiplicities

Each pair `(d,c)` occupies `c` slots of weight `d`. Repeated entries are
allowed. A zero multiplicity needs no witness. Additional zero weights
are required only when some of the master slots are unused.
-/

@[expose] public section

namespace QuantumLatin

namespace Weights

/-- Number of occupied slots, counted with multiplicity. -/
def slots : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.2 + slots ps

/-- Total hole size, counted with multiplicity. -/
def total : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.1 * p.2 + total ps

/-- The witness obligation for the entries of a list. -/
def Available (P : ℕ → Prop) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, 0 < p.2 → P p.1

variable {P : ℕ → Prop} {d c k : ℕ} {ps : List (ℕ × ℕ)}

@[simp] theorem available_nil : Available P [] := by simp [Available]

@[simp] theorem available_cons :
    Available P ((d,c) :: ps) ↔ (0 < c → P d) ∧ Available P ps := by
  simp [Available]

theorem Available.mono {Q : ℕ → Prop} (h : Available P ps) (f : ∀ d, P d → Q d) :
    Available Q ps := fun p hp hc => f _ (h p hp hc)

def expand (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap (fun p => List.replicate p.2 p.1)

@[simp] theorem length_expand (ps : List (ℕ × ℕ)) : (expand ps).length = slots ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (List.replicate p.2 p.1 ++ expand ps).length = p.2 + slots ps
    rw [List.length_append, List.length_replicate, ih]

@[simp] theorem sum_expand (ps : List (ℕ × ℕ)) : (expand ps).sum = total ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (List.replicate p.2 p.1 ++ expand ps).sum = p.1 * p.2 + total ps
    rw [List.sum_append, List.sum_replicate_nat, ih, Nat.mul_comm p.2]

/-- Pad to the master size, keeping the listed positive part unchanged. -/
def pad (ps : List (ℕ × ℕ)) (k : ℕ) : List ℕ :=
  expand ps ++ List.replicate (k - slots ps) 0

theorem length_pad (fits : slots ps ≤ k) : (pad ps k).length = k := by
  rw [pad, List.length_append, length_expand, List.length_replicate, Nat.add_sub_of_le fits]

@[simp] theorem sum_pad (ps : List (ℕ × ℕ)) (k : ℕ) : (pad ps k).sum = total ps := by
  rw [pad, List.sum_append, sum_expand, List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero]

theorem Available.pad (inputs : Available P ps) (zero : slots ps < k → P 0) :
    ∀ d ∈ Weights.pad ps k, P d := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · obtain ⟨p, hp, hd'⟩ := List.mem_flatMap.mp h
    obtain ⟨hc, rfl⟩ := List.mem_replicate.mp hd'
    exact inputs p hp (Nat.pos_of_ne_zero hc)
  · obtain ⟨hc, rfl⟩ := List.mem_replicate.mp h
    exact zero (by omega)

end Weights

variable {R : Type} {m k h : ℕ}

/-- The flat list form. The term `d.get` gives the weight at each master label. -/
theorem I.weighted_flat (hk : 0 < k) (master : C (Option R) k)
    (d : List ℕ) (len : d.length = k) (input : ∀ t ∈ d, I R m t) :
    I R (m * k) d.sum := by
  subst k
  have H := I.weighted hk master d.get (fun i => input _ (List.get_mem d i))
  rwa [← Fin.sum_ofFn, List.ofFn_get] at H

/-- The repeated-weight rule. A full allocation never requests `I R m 0`
as padding. In particular every recorded weight may be positive. -/
theorem I.weighted_list (hk : 0 < k) (master : C (Option R) k)
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I R m) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (zero : Weights.slots ps < k → I R m 0) : I R (m * k) h := by
  have H := I.weighted_flat hk master (Weights.pad ps k) (Weights.length_pad fits) (input.pad zero)
  rwa [Weights.sum_pad, sum] at H

/-- Convenient form when earlier complete orders are stored as `M`. -/
theorem I.weighted_list_of_M (hm : 2 ≤ m) (hk : 0 < k) (master : C (Option R) k)
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I R m) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (zero : Weights.slots ps < k → M R m) : I R (m * k) h :=
  I.weighted_list hk master ps input fits sum (fun needed => (zero needed).incomplete hm)

/-- Weighting followed by filling. The empty hole requires no filler. -/
theorem M.weighted_list (hk : 0 < k) (master : C (Option R) k)
    (ps : List (ℕ × ℕ)) (input : Weights.Available (I R m) ps)
    (fits : Weights.slots ps ≤ k) (sum : Weights.total ps = h)
    (zero : Weights.slots ps < k → I R m 0) (filler : h = 0 ∨ M R h) :
    M R (m * k + h) :=
  (I.weighted_list hk master ps input fits sum zero).finish filler

end QuantumLatin
