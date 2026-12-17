module

public import QuantumLatin.LayerFourier

/-!
# The switched output of the asymmetric construction

At zero in the last coordinate a phase labels the entire first cell.
At nonzero coordinates we select one of the two companions of the
second factor. The correction at zero is independent of this choice.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Switch
open Finset ThreeFactors Layers

abbrev Cell (n : ℕ) := ZMod n × ZMod n

variable {a b : ℕ} [NeZero a] [NeZero b]
  (X : Cell a → ZMod a) (L : Latin (Fin 2) (ZMod b))

def raw (p : Cell a) (q : Cell b) (t : ZMod a × ZMod b) : ℂ :=
  ZMod.stdAddChar (t.1 * X p) * pulse (number (Cell a) p)
    (fun z => z * L.sym (if t.1 = 0 then 0 else 1) q) t.2

def wave (p : Cell a) (q : Cell b) : ZMod a × ZMod b → ℂ :=
  scale (a*b) • raw X L p q

/-- It suffices that both companion symbols agree or both change.
The last-coordinate sum then has a common value for every first coordinate. -/
lemma raw_dot (p p' : Cell a) (q q' : Cell b)
    (sep : ∀ i, L.sym i q = L.sym i q' → q = q') :
    bracket (raw X L p q) (raw X L p' q') =
      (if X p = X p' then (a : ℂ) else 0) *
        (star (ZMod.stdAddChar (number (Cell a) p)) * ZMod.stdAddChar (number (Cell a) p') -
        1 + if q = q' then (b : ℂ) else 0) := by
  rw [bracket, Fintype.sum_prod_type, ← fourier, sum_mul]
  apply sum_congr rfl
  intro s _
  let i : Fin 2 := if s = 0 then 0 else 1
  let f (z : Cell b) (t : ZMod b) := t * L.sym i z
  have he := pulse_dot (number (Cell a) p) (number (Cell a) p')
    (show f q 0 = 0 by simp [f]) (show f q' 0 = 0 by simp [f])
  have hi : L.sym i q = L.sym i q' ↔ q = q' := ⟨sep i,congrArg (L.sym i)⟩
  unfold f at he
  simp only [fourier, hi] at he
  rw [← he, bracket, mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [raw, i, star_mul]
  ring

lemma wave_unit (p : Cell a) (q : Cell b) :
    bracket (wave X L p q) (wave X L p q) = 1 := by
  rw [wave, bracket_smul_left, bracket_smul_right,
    raw_dot X L p p q q (fun _ _ => rfl), ite_eq_left rfl,
    char_unit, sub_self, zero_add, ite_eq_left rfl, ← Nat.cast_mul, scale_unit]

/-- The nonzero frequencies at s = 0 determine the first companion
symbol and the common phase. The zero frequency then reads the first
cell, after which s = 1 gives the second companion symbol. -/
lemma wave_ray (ha : 2 ≤ a) (hb : 3 ≤ b) {p p' : Cell a} {q q' : Cell b}
    (c : ℂ) (h : ∀ t, wave X L p q t = c * wave X L p' q' t) : p = p' ∧ q = q' := by
  let : Fact (1 < a) := ⟨ha⟩
  let : Fact (1 < b) := ⟨by omega⟩
  have H (s : ZMod a) (t : ZMod b) : raw X L p q (s,t) = c * raw X L p' q' (s,t) := by
    apply mul_left_cancel₀ (scale_ne (a*b))
    rw [mul_left_comm _ c]
    exact h (s,t)
  obtain ⟨h₀,hc⟩ := read_frequency hb (x := L.sym 0 q) (y := L.sym 0 q') (c := c)
    (fun t ht => by simpa [raw, pulse, ht] using H 0 t)
  subst c
  have hp : p = p' := (number (Cell a)).injective
    (ZMod.injective_stdAddChar (by simpa [raw, pulse] using H 0 0))
  subst p'
  have h₁ : L.sym 1 q = L.sym 1 q' := ZMod.injective_stdAddChar (by
    simpa [raw, pulse, char_ne_zero] using H 1 1)
  exact ⟨rfl,L.pair 0 1 _ _ (by decide) h₀ h₁⟩

lemma wave_detect {p p' : Cell a} {q q' : Cell b}
    (hX : X p = X p' → p = p') (hL : ∀ i, L.sym i q = L.sym i q' → q = q')
    (h : bracket (wave X L p q) (wave X L p' q') ≠ 0) : p = p' ∧ q = q' := by
  rw [wave, wave, bracket_smul_left, bracket_smul_right, raw_dot X L p p' q q' hL] at h
  have hn := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  have he : X p = X p' := by
    by_contra e
    simp [e] at hn
  obtain rfl := hX he
  refine ⟨rfl,?_⟩
  by_contra hq
  exact hn (by rw [char_unit, sub_self, ite_eq_right hq, add_zero, mul_zero])

end QuantumLatin.Switch
