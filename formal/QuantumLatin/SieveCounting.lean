module

public import QuantumLatin.SieveProgression

/-!
# Exact upper and lower sieve recursion for a finite set of primes

At a prime p, the forbidden residues R p are ordinary representatives
in [0,p). The count is exact, with no asymptotic error at this step.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

/-- An odd prime and at most two forbidden residues. -/
def Valid (R : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧ (R p).card ≤ 2 ∧ ∀ b ∈ R p, b < p

/-- Sifting in one progression by primes in S. -/
def count (R : ℕ → Finset ℕ) (X d a : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ t ∈ range X, if t ≡ a [MOD d] ∧ ∀ p ∈ S, t % p ∉ R p then 1 else 0

def weight (R : ℕ → Finset ℕ) (p : ℕ) : ℝ :=
  ((R p).card : ℝ) / p

def density (R : ℕ → Finset ℕ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - weight R p)

variable {R : ℕ → Finset ℕ} {S T : Finset ℕ} {p d : ℕ}

lemma weight_nonneg (R : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ weight R p := by
  unfold weight
  positivity

lemma weight_lt_one (hp : Valid R p) : weight R p < 1 := by
  have he : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  exact (div_lt_one he).2 (by exact_mod_cast (show (R p).card < p from
    lt_of_le_of_lt hp.2.2.1 (lt_of_lt_of_le (by decide : 2 < 3) hp.2.1)))

lemma density_pos (h : ∀ p ∈ S, Valid R p) : 0 < density R S :=
  prod_pos fun p hp => sub_pos.mpr (weight_lt_one (h p hp))

lemma density_le_one (h : ∀ p ∈ S, Valid R p) : density R S ≤ 1 :=
  prod_le_one₀ (fun p hp => sub_nonneg.mpr (weight_lt_one (h p hp)).le)
    (fun p _ => sub_le_self _ (weight_nonneg R p))

lemma count_nonneg (R : ℕ → Finset ℕ) (X d a : ℕ) (S : Finset ℕ) :
    0 ≤ count R X d a S := by
  apply sum_nonneg
  intro t _
  split <;> norm_num

lemma count_antitone (R : ℕ → Finset ℕ) (X d a : ℕ) (hst : S ⊆ T) :
    count R X d a T ≤ count R X d a S := by
  apply sum_le_sum
  intro t _
  split
  · next ht =>
      rw [ite_eq_left (show t ≡ a [MOD d] ∧ ∀ p ∈ S, t % p ∉ R p from
        ⟨ht.1, fun p hp => ht.2 p (hst hp)⟩)]
  · split <;> norm_num

lemma exclude (hp : Valid R p) (cop : d.Coprime p)
    (X a : ℕ) (S : Finset ℕ) :
    count R X d a (insert p S) =
      count R X d a S -
        ∑ b ∈ R p, count R X (d*p) (Nat.chineseRemainder cop a b).val S := by
  unfold count
  rw [sum_comm (s := R p), ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have aux (b : ℕ) (hb : b ∈ R p) :
      t ≡ (Nat.chineseRemainder cop a b).val [MOD d*p] ↔
        t ≡ a [MOD d] ∧ t % p = b := by
    let c := Nat.chineseRemainder cop a b
    have eq : t % p = b ↔ t ≡ b [MOD p] := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt (hp.2.2.2 _ hb)]
    rw [eq, ← Nat.modEq_and_modEq_iff_modEq_mul cop]
    exact ⟨fun h => ⟨h.1.trans c.property.1, h.2.trans c.property.2⟩,
      fun h => ⟨h.1.trans c.property.1.symm, h.2.trans c.property.2.symm⟩⟩
  have e : (∑ b ∈ R p, if t ≡ (Nat.chineseRemainder cop a b).val [MOD d*p] ∧
        ∀ q ∈ S, t % q ∉ R q then (1:ℝ) else 0) =
      ∑ b ∈ R p, if t % p = b then
        (if t ≡ a [MOD d] ∧ ∀ q ∈ S, t % q ∉ R q then (1:ℝ) else 0) else 0 := by
    apply sum_congr rfl
    intro b hb
    simp only [aux b hb]
    by_cases h : t % p = b <;> simp [h]
  rw [e, sum_ite_eq]
  by_cases h : t % p ∈ R p <;> simp [h]

end QuantumLatin.Brun
