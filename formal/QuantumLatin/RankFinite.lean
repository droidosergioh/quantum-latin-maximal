module

public import QuantumLatin.RankUpper
public import QuantumLatin.RankCover
public import QuantumLatin.RankEstimate

/-!
# The finite upper bound for several coordinates
-/

@[expose] public section
noncomputable section

namespace QuantumLatin
open Finset

variable {A R : Type} [Fintype A] [Fintype R] {v : R → A × A → Space A}

namespace Rank

local notation "n" => (Fintype.card A : ℝ)
local notation "r" => (Fintype.card R : ℝ)

section
variable [DecidableEq A]

private lemma family_growth (h : IsFamily v) (e : A) (k : ℕ) :
    (∑ z : R × A, (growth (v z.1) e z.2 (small (v z.1) e k) : ℝ)) +
      k * (r * (n - 1)) ≤ k * ((n - 1) * (n - 1)) := by
  have hn : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨e⟩
  have H := sum_le_sum (s := univ) (fun i _ => growth_budget h i e k)
  rw [← mul_sum] at H
  have K := Nat.mul_le_mul_left k (rank_excess h e)
  rw [Nat.mul_add] at K
  rw [Fintype.sum_prod_type, ← Nat.cast_pred hn]
  exact_mod_cast (Nat.add_le_add_right H _).trans K

private lemma family_mass (h : IsFamily v) (e : A) {k : ℕ} (hk : 2 ≤ k) :
    n * (n - 1) * (r * (k + 1 : ℝ)) ≤ n * (n - 1) * (n - 1) + (k - 1 : ℝ) *
      ∑ z : R × A, coordMass (v z.1) e z.2 (small (v z.1) e k) := by
  have hn : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨e⟩
  rw [Fintype.sum_prod_type, ← Nat.cast_pred hn, ← Nat.cast_pred (show 0 < k by omega)]
  simp_rw [coordMass_sum h]
  exact_mod_cast small_total h e k

end

variable [Nontrivial A] [Nonempty R]

/-- Basic inequalities between the two real parameters for a nonempty family. -/
theorem parameters (h : IsFamily v) :
    2 ≤ (n - 1) / r ∧ 1 < n / (r + 1) ∧ n / (r + 1) < (n - 1) / r := by
  have hr : 1 ≤ r := by exact_mod_cast (Fintype.card_pos (α := R))
  have hr' : 0 < r := by linarith
  have h3 : 3 * r ≤ n := by exact_mod_cast upper_rank h
  have hr1 : 0 < r + 1 := by linarith
  rw [le_div_iff₀ hr', lt_div_iff₀ hr1, div_lt_div_iff₀ hr1 hr']
  constructor
  · linarith
  constructor <;> linarith

end Rank

open Rank

/-- Equation (upper-finite). All division is real division, and the
binomial coefficient uses the natural ceiling of `C`. -/
theorem upper_finite [Nontrivial A] [Nonempty R] (h : IsFamily v)
    (k : ℕ) (hk : 2 ≤ k)
    (hpk : ((Fintype.card A : ℝ) - 1) / Fintype.card R < k + 1) :
    let n := (Fintype.card A : ℝ)
    let r := (Fintype.card R : ℝ)
    let p := (n - 1) / r
    let q := n / (r + 1)
    let α := (k + 1 - p) / (k - 1 : ℝ)
    let C := k * (p - 1) / α
    n ≤ C / (k - 1 : ℝ) * ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) * (q ^ (k - 1) - 1) := by
  classical
  intro n r p q α C
  have hn : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α := A))
  have hr : 0 < r := by unfold r; exact_mod_cast (Fintype.card_pos (α := R))
  obtain ⟨hp,hq,_⟩ := parameters h
  obtain ⟨e⟩ := (inferInstance : Nonempty A)
  let b (z : R × A) := coordMass (v z.1) e z.2 (small (v z.1) e k)
  let g (z : R × A) := growth (v z.1) e z.2 (small (v z.1) e k)
  have hn' : 0 < n := lt_trans zero_lt_one hn
  have hpr : p * r = n - 1 := div_mul_cancel₀ _ hr.ne'
  have H : (k : ℝ) ≤ C ∧ 0 < ∑ z, b z ∧ n * (∑ z, (g z : ℝ)) ≤ C * ∑ z, b z :=
    totals hn' (sub_pos.mpr hn) hr (by exact_mod_cast (show 1 < k from hk) : (1 : ℝ) < k)
      hp hpr hpk (Rank.family_mass h e hk) (Rank.family_growth h e k)
  obtain ⟨hc,hpos,ht⟩ := H
  obtain ⟨⟨i,a⟩,hb,hlo⟩ := pick_coordinate b g (fun z => coordMass_nonneg _ _ _ _)
    hn'.le hpos ht
  exact finite_estimate hq.le hk hc hb (coordMass_lt h i e a k) hlo
    (mass_growth h i e a hq.le k) (mass_cover h i e a hq.le k)

/-- Equation (upper-finite) for the released coordinate existence predicate. -/
theorem upper_finite_M [Nonempty R] {n : ℕ} (hn : 2 ≤ n) (h : M R n)
    (k : ℕ) (hk : 2 ≤ k) (hpk : ((n : ℝ) - 1) / Fintype.card R < k + 1) :
    let p := ((n : ℝ) - 1) / Fintype.card R
    let q := (n : ℝ) / (Fintype.card R + 1)
    let α := (k + 1 - p) / (k - 1 : ℝ)
    let C := k * (p - 1) / α
    (n : ℝ) ≤ C / (k - 1 : ℝ) * ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) * (q ^ (k - 1) - 1) := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
  simpa only [Fintype.card_fin] using upper_finite h.some.as_family k hk
    (by simpa only [Fintype.card_fin] using hpk)

end QuantumLatin
