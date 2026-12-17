module

public import QuantumLatin.Cycle

/-!
# Character calculations for the layer construction

The first tensor factor carries a Fourier symbol and one independent
phase. In the last factor we reserve coordinate zero for a separate
symbol. The change to its inner product is a single correction term.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers
open ThreeFactors Finset

variable {u k : ℕ} [NeZero u] [NeZero k]

lemma char_unit (a : ZMod k) : star (ZMod.stdAddChar a) * ZMod.stdAddChar a = 1 := by
  rw [star_char, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

lemma fourier (x y : ZMod k) :
    (∑ t, star (ZMod.stdAddChar (t * x)) * ZMod.stdAddChar (t * y)) =
      if x = y then (k : ℂ) else 0 := by
  simp only [star_char, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k)]
  simp [neg_add_eq_zero, ZMod.card]

omit [NeZero k] in
lemma two_ne (hk : 3 ≤ k) : (2 : ZMod k) ≠ 0 ∧ (2 : ZMod k) ≠ 1 := by
  let : Fact (1 < k) := ⟨by omega⟩
  have h : (2 : ZMod k).val = 2 := by
    simpa only [Nat.cast_ofNat] using ZMod.val_natCast_of_lt (show 2 < k from hk)
  constructor
  · intro e
    rw [e, ZMod.val_zero] at h
    contradiction
  · intro e
    rw [e, ZMod.val_one] at h
    contradiction

lemma scale_ne (k : ℕ) [NeZero k] : scale k ≠ 0 :=
  left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one (scale_unit k))

/-- The extra symbol at the origin of a phase vector. -/
def pulse (Y : ZMod u) (g : ZMod k → ZMod k) (t : ZMod k) : ℂ :=
  if t = 0 then ZMod.stdAddChar Y else ZMod.stdAddChar (g t)

lemma pulse_ne (Y : ZMod u) (g : ZMod k → ZMod k) (t : ZMod k) : pulse Y g t ≠ 0 := by
  unfold pulse
  split <;> exact char_ne_zero _

lemma pulse_dot (Y Y' : ZMod u) {g h : ZMod k → ZMod k} (hg : g 0 = 0) (hh : h 0 = 0) :
    bracket (pulse Y g) (pulse Y' h) =
      star (ZMod.stdAddChar Y) * ZMod.stdAddChar Y' - 1 +
      ∑ t, star (ZMod.stdAddChar (g t)) * ZMod.stdAddChar (h t) := by
  let d := star (ZMod.stdAddChar Y) * ZMod.stdAddChar Y' - 1
  have step (t : ZMod k) :
      star (pulse Y g t) * pulse Y' h t =
      (if t = 0 then d else 0) +
        star (ZMod.stdAddChar (g t)) * ZMod.stdAddChar (h t) := by
    by_cases ht : t = 0
    · simp [ht, pulse, hg, hh, d]
    simp [pulse, ht]
  simp only [bracket, step, sum_add_distrib]
  simp [d]

/-- At frequencies 1 and 2, proportional Fourier characters already
agree. This avoids any choice of argument of a complex number. -/
lemma read_frequency (hk : 3 ≤ k) {x y : ZMod k} {c : ℂ}
    (h : ∀ t : ZMod k, t ≠ 0 →
      ZMod.stdAddChar (t * x) = c * ZMod.stdAddChar (t * y)) :
    x = y ∧ c = 1 := by
  let : Fact (1 < k) := ⟨by omega⟩
  have h₁ := h 1 one_ne_zero
  have h₂ := h 2 (two_ne hk).1
  simp only [one_mul] at h₁
  rw [two_mul, two_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← mul_assoc, ← h₁] at h₂
  have e := mul_left_cancel₀ (char_ne_zero _) h₂
  exact ⟨ZMod.injective_stdAddChar e,
    mul_right_cancel₀ (char_ne_zero _) (h₁.symm.trans (e.trans (one_mul _).symm))⟩

section Carrier

variable {B : Type} [Fintype B] [Nonempty B]

/-- Number the whole middle alphabet, including both blocks if present. -/
def number (B : Type) [Fintype B] [Nonempty B] : B ≃ ZMod (Fintype.card B) :=
  Fintype.equivOfCardEq (ZMod.card _).symm

def carrier (X : ZMod u) (W : B) : ZMod u → ℂ :=
  scale u • fun a => ZMod.stdAddChar (a * X) *
    if a = 2 then ZMod.stdAddChar (number B W) else 1

lemma carrier_dot (X X' : ZMod u) (W : B) :
    bracket (carrier X W) (carrier X' W) =
      star (scale u) * (scale u * if X = X' then (u : ℂ) else 0) := by
  rw [carrier, carrier, bracket_smul_left, bracket_smul_right, ← fourier]
  congr 2
  apply sum_congr rfl
  intro a _
  by_cases ha : a = 2
  · simp only [ha, ite_true, star_mul]
    rw [mul_comm (star (ZMod.stdAddChar (number B W))), mul_mul_mul_comm, char_unit, mul_one]
  simp [ha]

lemma carrier_unit (X : ZMod u) (W : B) : bracket (carrier X W) (carrier X W) = 1 := by
  rw [carrier_dot, ite_eq_left rfl, scale_unit]

lemma carrier_forces {X X' : ZMod u} {W W' : B}
    (h : bracket (carrier X W) (carrier X' W') ≠ 0) (e : W = W') : X = X' := by
  subst W'
  by_contra hn
  simp [carrier_dot, hn] at h

lemma carrier_ray (hu : 3 ≤ u) {X X' : ZMod u} {W W' : B} (c : ℂ)
    (h : ∀ a, carrier X W a = c * carrier X' W' a) : X = X' ∧ W = W' := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  obtain ⟨h20,h21⟩ := two_ne hu
  simp [carrier, h20.symm, h21.symm] at h₀ h₁ h₂
  have hc : c = 1 := mul_right_cancel₀ (scale_ne u) (h₀.symm.trans (one_mul _).symm)
  subst c
  rw [one_mul] at h₁ h₂
  have hx := ZMod.injective_stdAddChar (mul_left_cancel₀ (scale_ne u) h₁)
  rw [hx] at h₂
  exact ⟨hx, (number B).injective (ZMod.injective_stdAddChar
    (mul_left_cancel₀ (char_ne_zero _) (mul_left_cancel₀ (scale_ne u) h₂)))⟩

end Carrier
end QuantumLatin.Layers
