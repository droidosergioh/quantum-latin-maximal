module

public import QuantumLatin.RankConsequences

/-!
# Passing from individual families to the maximum
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Filter
open scoped Topology

/-- Maximum family size at order `n ≥ 2`, using the released predicate
with `Fin r` indexing the squares. -/
def qmax (n : ℕ) := sSup {r : ℕ | M (Fin r) n}

private lemma empty_family (n : ℕ) : M (Fin 0) n :=
  ⟨{ vec := fun i => Fin.elim0 i
     unit := fun i => Fin.elim0 i
     ray := fun i => Fin.elim0 i
     row := fun i => Fin.elim0 i
     col := fun i => Fin.elim0 i
     pair := fun i => Fin.elim0 i }⟩

/-- The supremum defining `qmax` is attained, including when there are
no nonempty families. -/
theorem qmax_greatest {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {r : ℕ | M (Fin r) n} (qmax n) := by
  have hb : BddAbove {r : ℕ | M (Fin r) n} := by
    refine ⟨n, ?_⟩
    intro r hr
    have H := upper_rank_M hn (show M (Fin r) n from hr)
    rw [Fintype.card_fin] at H
    omega
  exact ⟨Nat.sSup_mem ⟨0,empty_family n⟩ hb, fun _ hr => le_csSup hb hr⟩

theorem qmax_rank {n : ℕ} (hn : 2 ≤ n) : 3 * qmax n ≤ n := by
  have H := upper_rank_M hn (show M (Fin (qmax n)) n from (qmax_greatest hn).1)
  rwa [Fintype.card_fin] at H

theorem qmax_cutoff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : 2 ≤ k) (hc : cutoff k ≤ n) :
    k * qmax n < n - 1 := by
  have H := upper_cutoff_M hn (show M (Fin (qmax n)) n from (qmax_greatest hn).1) k hk hc
  rwa [Fintype.card_fin] at H

theorem qmax_480 {n : ℕ} (hn : 480 ≤ n) : 3 * qmax n < n - 1 :=
  qmax_cutoff (by omega) 3 (by decide) (by rwa [show cutoff 3 = 480 by decide])

/-- Qualitative sublinearity follows already from (upper-finite). -/
theorem qmax_sublinear : Tendsto (fun n : ℕ => (qmax n : ℝ) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / ε)
  let k := max 2 j
  have hk : 2 ≤ k := le_max_left _ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he : 1 / (k : ℝ) < ε := (one_div_lt hk' hε).mpr
    (hj.trans_le (Nat.cast_le.mpr (le_max_right _ _)))
  filter_upwards [eventually_ge_atTop (max 2 (cutoff k))] with n hn
  obtain ⟨hn',hc⟩ := max_le_iff.mp hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have H : (k : ℝ) * qmax n < n := by
    exact_mod_cast (qmax_cutoff hn' k hk hc).trans_le (Nat.sub_le n 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_trans _ he
  rw [div_lt_div_iff₀ hn0 hk', one_mul, mul_comm]
  exact H

end QuantumLatin.Rank
