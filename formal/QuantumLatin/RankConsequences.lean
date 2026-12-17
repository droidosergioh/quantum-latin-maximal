module

public import QuantumLatin.RankFinite

/-!
# Consequences of the finite bounds
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

namespace Rank

/-- An explicit cutoff obtained by treating the full range `p ≤ k`
at once. In particular `cutoff 3 = 480`. -/
def cutoff (k : ℕ) : ℕ :=
  k * (k - 1) * (k * (k - 1) ^ 2 - 2).choose (k - 2) * (k ^ (k - 1) - 1)

private lemma below_cutoff {n p q : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hp : p ≤ k) (hq : 1 < q) (hqp : q < p)
    (h : let α := (k + 1 - p) / (k - 1 : ℝ)
         let C := k * (p - 1) / α
         n ≤ C / (k - 1 : ℝ) * ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) * (q ^ (k - 1) - 1)) :
    n < (cutoff k : ℝ) := by
  let H := k * (k - 1) ^ 2
  let α := (k + 1 - p) / (k - 1 : ℝ)
  let C := k * (p - 1) / α
  have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from hk)
  have hk0 : 0 < k := by omega
  have hkm : 0 < (k : ℝ) - 1 := sub_pos.mpr hk'
  have he : α * (k - 1 : ℝ) = k + 1 - p := div_mul_cancel₀ _ hkm.ne'
  have hf : C / (k - 1 : ℝ) ≤ k * (k - 1 : ℝ) := by
    change (k * (p - 1) / α) / (k - 1 : ℝ) ≤ _
    rw [div_div, he]
    apply (div_le_iff₀ (by linarith : 0 < (k + 1 : ℝ) - p)).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hp 1) (Nat.cast_nonneg k)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hc : ⌈C⌉₊ ≤ H := by
    apply Nat.ceil_le.mpr
    unfold H
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pred hk0, pow_two, ← mul_assoc]
    exact (div_le_iff₀ hkm).mp hf
  have hb : ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) ≤ (H - 2).choose (k - 2) := by
    exact_mod_cast Nat.choose_le_choose (k - 2) (Nat.sub_le_sub_right hc 2)
  have hH : k ≤ H := by
    exact Nat.le_mul_of_pos_right _ (pow_pos (show 0 < k - 1 by omega) _)
  have hpos : (0 : ℝ) < (H - 2).choose (k - 2) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hH 2)
  have hpow : q ^ (k - 1) - 1 < (k : ℝ) ^ (k - 1) - 1 :=
    sub_lt_sub_right (pow_lt_pow_left₀ (hqp.trans_le hp) (by linarith) (by omega)) _
  have hs : (cutoff k : ℝ) =
      k * (k - 1 : ℝ) * ((H - 2).choose (k - 2) : ℝ) * ((k : ℝ) ^ (k - 1) - 1) := by
    unfold cutoff
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pred hk0,
      Nat.cast_pred (pow_pos hk0 _), Nat.cast_pow]
  rw [hs]
  refine lt_of_le_of_lt h ?_
  have hfac := mul_le_mul hf hb (Nat.cast_nonneg _) (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfac
      (sub_nonneg.mpr (one_le_pow₀ hq.le)))
    (mul_lt_mul_of_pos_left hpow (by positivity))

end Rank

open Rank

/-- Beyond the explicit cutoff for `k`, every family satisfies the
strict bound `k r < n - 1`. -/
theorem upper_cutoff {A R : Type} [Fintype A] [Fintype R] [Nontrivial A]
    {v : R → A × A → Space A} (h : IsFamily v)
    (k : ℕ) (hk : 2 ≤ k) (hc : cutoff k ≤ Fintype.card A) :
    k * Fintype.card R < Fintype.card A - 1 := by
  by_contra! hr
  have hn : 1 < Fintype.card A := Fintype.one_lt_card
  have ht : 0 < Fintype.card R := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hr
    omega
  have : Nonempty R := Fintype.card_pos_iff.mp ht
  have hp : ((Fintype.card A : ℝ) - 1) / Fintype.card R ≤ k := by
    apply (div_le_iff₀ (by exact_mod_cast ht : (0 : ℝ) < Fintype.card R)).mpr
    rw [← Nat.cast_pred (by omega : 0 < Fintype.card A)]
    exact_mod_cast hr
  obtain ⟨_,hq,hqp⟩ := parameters h
  have H := Rank.below_cutoff hk hp hq hqp (upper_finite h k hk (hp.trans_lt (lt_add_one _)))
  exact (not_lt.mpr hc) (by exact_mod_cast H)

/-- The numerical consequence recorded just after (upper-finite). -/
theorem upper_480 {A R : Type} [Fintype A] [Fintype R]
    {v : R → A × A → Space A} (h : IsFamily v)
    (hn : 480 ≤ Fintype.card A) : 3 * Fintype.card R < Fintype.card A - 1 := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply upper_cutoff h 3 (by decide)
  rwa [show cutoff 3 = 480 by decide]

/-- A version of the cutoff using the released existence predicate. -/
theorem upper_cutoff_M {n : ℕ} {R : Type} [Fintype R] (hn : 2 ≤ n) (h : M R n)
    (k : ℕ) (hk : 2 ≤ k) (hc : cutoff k ≤ n) :
    k * Fintype.card R < n - 1 := by
  have : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hn)
  simpa only [Fintype.card_fin] using upper_cutoff h.some.as_family k hk
    (by simpa only [Fintype.card_fin] using hc)

open Filter

/-- The parameter `p` tends to infinity along any sequence of nonempty
families whose orders tend to infinity. -/
theorem parameter_tendsto {n r : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hr : ∀ j, 0 < r j) (h : ∀ j, M (Fin (r j)) (n j)) :
    Tendsto (fun j => ((n j : ℝ) - 1) / (r j : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let k := max 2 ⌈b⌉₊
  have hb : b ≤ (k : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [tendsto_atTop.mp hn (max (cutoff k) 2)] with j hj
  obtain ⟨hc,hnj⟩ := max_le_iff.mp hj
  have H := upper_cutoff_M hnj (h j) k (le_max_left _ _) hc
  rw [Fintype.card_fin] at H
  refine hb.trans (le_div_iff₀ (by exact_mod_cast hr j : (0 : ℝ) < r j) |>.mpr ?_)
  rw [← Nat.cast_pred (show 0 < n j by omega)]
  exact_mod_cast H.le

end QuantumLatin
