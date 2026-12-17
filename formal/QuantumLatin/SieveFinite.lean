module

public import QuantumLatin.SieveDepth

/-!
# An effective two-residue sieve

There is a surviving integer in [0,z^30) for any two classes
to be avoided at each odd prime up to z. We estimate the error
relative to the full product even for small z.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Brun
open Finset

variable {R : ℕ → Finset ℕ} {S : Finset ℕ} {z : ℕ}

/-- The bound is uniform in the residue choices and in the initial
progression, provided its modulus is coprime to the sifting primes. -/
theorem estimate (hz : 1 < z) (h : ∀ p ∈ S, Valid R p ∧ p ≤ z) (t : ℕ) :
    Accurate R S (z ^ exponent t) (tolerance t) := by
  induction z using Nat.strong_induction_on generalizing S t with
  | ind z ih =>
    by_cases hsmall : z ≤ 3
    · exact initial hz (fun p hp => ⟨(h p hp).1, (h p hp).2.trans hsmall⟩) t
    have hs : 1 < z.sqrt := Nat.le_sqrt.mpr (by omega)
    let A := S.filter (fun p => p ≤ z.sqrt)
    let B := S.filter (fun p => ¬ p ≤ z.sqrt)
    have hA : ∀ p ∈ A, Valid R p ∧ p ≤ z.sqrt := by
      intro p hp
      obtain ⟨hm,hle⟩ := mem_filter.mp hp
      exact ⟨(h p hm).1,hle⟩
    have hB : ∀ p ∈ B, Valid R p ∧ z.sqrt < p ∧ p ≤ z := by
      intro p hp
      obtain ⟨hm,hgt⟩ := mem_filter.mp hp
      exact ⟨(h p hm).1,Nat.lt_of_not_ge hgt,(h p hm).2⟩
    have hu : A ∪ B = S := filter_union_filter_not_eq _ _
    have hdj : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      (mem_filter.mp hb).2 (mem_filter.mp ha).2
    have base := ih z.sqrt (Nat.sqrt_lt_self hz) hs hA (t+1)
    rw [← hu]
    intro X d a hd cop hx
    have le : d * z ^ depth t * z.sqrt ^ exponent (t+1) ≤ X := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left d (depth_allocation z t)).trans hx
    have HA : ∀ p ∈ A, Valid R p := fun p hp => (hA p hp).1
    have HB : ∀ p ∈ B, Valid R p ∧ p ≤ z := fun p hp =>
      ⟨(hB p hp).1,(hB p hp).2.2⟩
    apply le_trans (truncate HA (tolerance_pos _).le base hz.le HB hdj X d a
      (depth t) hd cop le)
    have den : density R (A ∪ B) = density R A * density R B := prod_union hdj
    rw [den, ← mul_assoc, mul_assoc (length X d * density R A)]
    exact mul_le_mul_of_nonneg_left (block_budget hz hB t)
      (mul_nonneg (length_nonneg X d) (density_pos HA).le)

/-- Positive count for any admissible subset of odd primes. -/
theorem survives (hz : 1 < z) (h : ∀ p ∈ S, Valid R p ∧ p ≤ z) :
    ∃ t : ℕ, t < z^30 ∧ ∀ p ∈ S, t % p ∉ R p := by
  let X := z^30
  have H := estimate hz h 0 X 1 0 (by decide)
    (fun p _ => Nat.coprime_one_left p) (by simp [X,exponent])
  have main := density_pos (fun p hp => (h p hp).1)
  have hpos : 0 < length X 1 * density R S := by
    refine mul_pos ?_ main
    have : 0 < X := Nat.pow_pos (Nat.zero_lt_of_lt hz)
    unfold length
    positivity
  have e : tolerance 0 = 99/100 := by norm_num [tolerance]
  rw [e, discrepancy] at H
  have hc : 0 < count R X 1 0 S := by linarith [(abs_le.mp H).1]
  by_contra! hbad
  have he : count R X 1 0 S = 0 := by
    apply sum_eq_zero
    intro t ht
    obtain ⟨p,hp,hpt⟩ := hbad t (mem_range.mp ht)
    split
    · next ht' => exact (ht'.2 p hp hpt).elim
    · rfl
  exact hc.ne' he

/-- Two arbitrary residue functions, with coincident values allowed. -/
theorem avoid (hz : 1 < z) (f g : ℕ → ℕ) :
    ∃ t : ℕ, t < z^30 ∧ ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z →
      (¬ Nat.ModEq p t (f p)) ∧ (¬ Nat.ModEq p t (g p)) := by
  let S := (range (z+1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  let R : ℕ → Finset ℕ := fun p => {f p % p, g p % p}
  have h : ∀ p ∈ S, Valid R p ∧ p ≤ z := by
    intro p hp
    obtain ⟨hm,pr,lo⟩ := mem_filter.mp hp
    refine ⟨⟨pr,lo,?_,?_⟩, Nat.le_of_lt_succ (mem_range.mp hm)⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro b hb
      simp only [R, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl <;> exact Nat.mod_lt _ pr.pos
  obtain ⟨t,ht,good⟩ := survives hz h
  refine ⟨t,ht,?_⟩
  intro p hp hlo hhi
  have hh := good p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hhi),hp,hlo⟩)
  simpa only [R, mem_insert, mem_singleton, not_or, Nat.ModEq] using hh

end QuantumLatin.Brun
