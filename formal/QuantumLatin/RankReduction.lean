module

public import QuantumLatin.RankStages

/-!
# Accumulated loss in reducing the set of coordinates

An extremal choice of a nonempty subset replaces an explicit iteration
over the stages. A logarithmic correction pays for the loss whenever the
dimension halves. Its value at the final dimension is retained.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Real Submodule Module

private lemma half_log {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x / 2) :
    log y + 1 / 2 ≤ log x := by
  have hx : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have : y / x ≤ 1 / 2 := (div_le_iff₀ hx).mpr (by linarith)
  linarith

private lemma correction {x y K : ℝ} (hK : 0 < K) (hy : 0 < y) (hyx : y ≤ x / 2) :
    log (1 + K / x) + K / (x + 2 * K) ≤ log (1 + K / y) := by
  have hx : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (x + K) / (x + 2 * K) by positivity)
  have he : (x + K) / (x + 2 * K) = (1 + K / x) / (1 + K / (x / 2)) := by
    field_simp
  have ht : (x + K) / (x + 2 * K) + K / (x + 2 * K) = 1 := by
    rw [← add_div, show x + K + K = x + 2 * K by ring, div_self (by positivity)]
  rw [he, log_div (by positivity) (by positivity), ← he] at hl
  have hle : log (1 + K / (x / 2)) ≤ log (1 + K / y) :=
    log_le_log (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_left hK.le hy hyx))
  linarith

private lemma pay_cost {x y H k : ℝ} (hh : 0 < H) (hk : 0 < k)
    (hy : 0 < y) (hyx : y ≤ x / 2) :
    k / 256 * log (1 + 4096 * H / x) + 4 * k * H / max (4096 * H) (x / 2) ≤
      k / 256 * log (1 + 4096 * H / y) := by
  have hx : 0 < x := by linarith
  have hK : 0 < 4096 * H := by positivity
  have hl := mul_le_mul_of_nonneg_left (correction hK hy hyx) (show 0 ≤ k / 256 by positivity)
  rw [mul_add] at hl
  refine le_trans (add_le_add le_rfl ?_) hl
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  let B := max (4096 * H) (x / 2)
  have he : x + 2 * (4096 * H) ≤ 4 * B := by
    have H1 : 4096 * H ≤ B := le_max_left _ _
    have H2 : x / 2 ≤ B := le_max_right _ _
    linarith
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 4 * k * H by positivity)).trans_eq (by
    unfold B
    ring)

/-- Logarithmic cost of the dimension reductions and the initial
restriction to vectors using one selected coordinate. -/
def reductionCost (k H : ℝ) :=
  let L := log (1 + H * (k * H))
  (2 * (L + 1) + 1) * log (k * H) + L + k / 1024

private lemma no_halving {u z x y k H : ℝ} (hk : 0 < k) (hh : 0 < H)
    (hy : 0 < y) (hd : x ≤ k * H)
    (hstage : u ≤ z + log (1 + H * x) + 4 * k * H / max (4096 * H) (x / 2))
    (hbest :
      let A := 2 * (log (1 + H * (k * H)) + 1)
      z - A * log y + k / 256 * log (1 + 4096 * H / y) ≤
        u - A * log x + k / 256 * log (1 + 4096 * H / x)) :
    ¬ y ≤ x / 2 := by
  intro he
  have hx : 0 < x := by linarith
  have hlog : log (1 + H * x) ≤ log (1 + H * (k * H)) :=
    log_le_log (by positivity) (by gcongr)
  have hL : 0 ≤ log (1 + H * (k * H)) := log_nonneg (by simp; positivity)
  have hl := mul_le_mul_of_nonneg_left (half_log hy he)
    (show 0 ≤ 2 * (log (1 + H * (k * H)) + 1) by positivity)
  dsimp only at hbest
  linarith only [hstage, hbest, hl, hlog, pay_cost hh hk hy he]

private lemma reduction_size {n t u z s x y k H : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hk : 0 < k) (hh : 0 < H) (hy : 0 < y) (hx : 1 ≤ x) (hxy : y ≤ x)
    (hxs : x ≤ s) (hs : s ≤ k * H) (hstart : n ≤ k * H * t)
    (hstage : u ≤ z + log (1 + H * x) + 4 * k * H / max (4096 * H) (x / 2))
    (hbest :
      let A := 2 * (log (1 + H * (k * H)) + 1)
      log t - A * log s + k / 256 * log (1 + 4096 * H / s) ≤
        u - A * log x + k / 256 * log (1 + 4096 * H / x)) :
    log n ≤ z + reductionCost k H + k / 256 * log (1 + 4096 * H / y) := by
  let L := log (1 + H * (k * H))
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := by linarith
  have hd := log_le_log hn hstart
  rw [log_mul (by positivity) ht.ne'] at hd
  have hL : 0 ≤ L := log_nonneg (by simp; positivity)
  have hc : log (1 + H * x) ≤ L := log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hxs.trans hs) hh.le))
  have hδ : 4 * k * H / max (4096 * H) (x / 2) ≤ k / 1024 := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < 4096 * H) (le_max_left _ _)) ?_
    apply le_of_eq
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_left (log_le_log hs0 hs)
    (show 0 ≤ 2 * (L + 1) by positivity)
  have h1 := mul_nonneg (show 0 ≤ 2 * (L + 1) by positivity) (log_nonneg hx)
  have h2 := mul_nonneg (show 0 ≤ k / 256 by positivity)
    (log_nonneg (show 1 ≤ 1 + 4096 * H / s by simp; positivity))
  have h3 := mul_le_mul_of_nonneg_left (log_le_log
    (by positivity : 0 < 1 + 4096 * H / x)
    (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hy hxy)))
    (show 0 ≤ k / 256 by positivity)
  dsimp only [reductionCost] at hbest ⊢
  unfold L at *
  linarith only [hd,hstage,hbest,hc,hδ,hl,h1,h2,h3]

variable {A R : Type} [Fintype A] [DecidableEq A] {v : R → A × A → Space A}

/-- Reduce the number of coordinates to `4096 H`, with explicit cost
depending on the projected dimension of the resulting set. -/
theorem reduce_coords (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    {k : ℕ} (hk : 0 < k) {H : ℝ} (hh : (k : ℝ) ≤ H)
    (T : Finset (A × A)) (ht : T.Nonempty)
    (hx : ∀ s ∈ T, v i s ∉ V) (hs : ∀ s ∈ T, (supp (v i) e s).card ≤ k)
    (hsize : (Fintype.card A : ℝ) ≤ k * H * T.card)
    (hm : (projectedDim (v i) V T : ℝ) ≤ k * H)
    (hr : ∀ U, (matrixIncrement (v i) e V U : ℝ) ≤ H * projectedDim (v i) V U) :
    ∃ Z ⊆ T, Z.Nonempty ∧ ((coords (v i) e Z).card : ℝ) ≤ 4096 * H ∧
      log (Fintype.card A) ≤ log Z.card + reductionCost k H +
        (k : ℝ) / 256 * log (1 + 4096 * H / projectedDim (v i) V Z) := by
  let m (U) := (projectedDim (v i) V U : ℝ)
  let A₀ := 2 * (log (1 + H * (k * H)) + 1)
  let f (U : Finset (A × A)) :=
    log U.card - A₀ * log (m U) + (k : ℝ) / 256 * log (1 + 4096 * H / m U)
  let P := T.powerset.filter Finset.Nonempty
  have mem (U) : U ∈ P ↔ U ⊆ T ∧ U.Nonempty := by simp [P]
  have htp : T ∈ P := (mem T).mpr ⟨Subset.rfl,ht⟩
  obtain ⟨U,hu,hbest⟩ := exists_max_image P f ⟨T,htp⟩
  obtain ⟨hut,hun⟩ := (mem U).mp hu
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hh' : 0 < H := hk'.trans_le hh
  have hm' : m U ≤ m T := Nat.cast_le.mpr (projectedDim_mono hut)
  have h1 : 1 ≤ m U := by
    unfold m
    exact_mod_cast (show 1 ≤ projectedDim (v i) V U from
      projectedDim_pos hun (fun s hu => hx s (hut hu)))
  obtain ⟨Z,hzu,hzn,hz,hstage⟩ := removal_stage h i e V hk
    (by linarith : 2 * (k : ℝ) ≤ 4096 * H) U hun
    (fun s hu => hx s (hut hu)) (fun s hu => hs s (hut hu)) (hr U)
  have hzt := hzu.trans hut
  have h0 : 0 < m Z := Nat.cast_pos.mpr (projectedDim_pos hzn (fun s hz => hx s (hzt hz)))
  have hb := hbest Z ((mem Z).mpr ⟨hzt,hzn⟩)
  have hno := no_halving hk' hh' h0 (hm'.trans hm) hstage hb
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e⟩
  exact ⟨Z,hzt,hzn,hz.resolve_left hno,reduction_size hn (Nat.cast_pos.mpr (card_pos.mpr ht))
    hk' hh' h0 h1 (Nat.cast_le.mpr (projectedDim_mono hzu)) hm' hm hsize hstage (hbest T htp)⟩

end QuantumLatin.Rank
