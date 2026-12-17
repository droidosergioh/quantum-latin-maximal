module

public import QuantumLatin.Transport
public import QuantumLatin.Motion

/-!
# The cycle construction on three factors

The symbol used at a coordinate depends on whether the *next* coordinate
is zero. Expanding about the three nonzero choices leaves just three
correction terms. This gives a scalar formula for the inner product.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
namespace ThreeFactors

/-- The four terms in the unnormalized inner product. -/
def total (a b c : Bool → ℂ) : ℂ :=
  a true * b true * c true + (a false - a true) * c true +
    a true * (b false - b true) + b true * (c false - c true)

section Expansion

variable {A B D : Type} [Zero A] [Zero B] [Zero D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

def mix (f : Bool → A → ℂ) (g : Bool → B → ℂ) (h : Bool → D → ℂ)
    (t : A × B × D) : ℂ :=
  f (decide (t.2.1 ≠ 0)) t.1 * g (decide (t.2.2 ≠ 0)) t.2.1 *
    h (decide (t.1 ≠ 0)) t.2.2

/-- Each correction requires a zero in the next coordinate, which makes
the next correction vanish. Any two positions on a three-cycle are adjacent. -/
lemma expand (f : Bool → A → ℂ) (g : Bool → B → ℂ) (h : Bool → D → ℂ)
    (hf : ∀ b, f b 0 = 1) (hg : ∀ b, g b 0 = 1) (hh : ∀ b, h b 0 = 1)
    (x : A) (y : B) (z : D) :
    mix f g h (x, y, z) =
      f true x * g true y * h true z +
      (f false x - f true x) * (if y = 0 then 1 else 0) * h true z +
      f true x * (g false y - g true y) * (if z = 0 then 1 else 0) +
      (if x = 0 then 1 else 0) * g true y * (h false z - h true z) := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp [mix, hx, hy, hz, hf, hg, hh] <;> ring

lemma sum_mix [Fintype A] [Fintype B] [Fintype D]
    (f : Bool → A → ℂ) (g : Bool → B → ℂ) (h : Bool → D → ℂ)
    (hf : ∀ b, f b 0 = 1) (hg : ∀ b, g b 0 = 1) (hh : ∀ b, h b 0 = 1) :
    ∑ t, mix f g h t =
      total (fun b => ∑ x, f b x) (fun b => ∑ y, g b y) (fun b => ∑ z, h b z) := by
  simp only [Fintype.sum_prod_type, expand f g h hf hg hh,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [total, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]

end Expansion

variable {R : Type} {p q r : ℕ}

abbrev Local (R : Type) (p : ℕ) := Latin (R × Bool) (ZMod p)
abbrev Cell (A : Type) := A × A

section Characters

variable [NeZero p]

def phase (L : Local R p) (i : R) (x : Cell (ZMod p))
    (b : Bool) (t : ZMod p) : ℂ :=
  ZMod.stdAddChar (t * L.sym (i, b) x)

def ratio (L : Local R p) (i : R) (x y : Cell (ZMod p))
    (b : Bool) (t : ZMod p) : ℂ :=
  star (phase L i x b t) * phase L i y b t

lemma ratio_zero (L : Local R p) (i : R) (x y : Cell (ZMod p)) (b : Bool) :
    ratio L i x y b 0 = 1 := by
  simp [ratio, phase]

lemma star_char (t : ZMod p) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, Complex.star_def,
    ← Circle.coe_inv_eq_conj, Circle.coe_inv]

/-- The local character sum records agreement in one classical symbol. -/
def score (L : Local R p) (i : R) (x y : Cell (ZMod p)) (b : Bool) : ℂ :=
  if L.sym (i, b) x = L.sym (i, b) y then (p : ℂ) else 0

lemma sum_ratio (L : Local R p) (i : R) (x y : Cell (ZMod p)) (b : Bool) :
    ∑ t, ratio L i x y b t = score L i x y b := by
  simp only [ratio, phase, star_char, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [score, neg_add_eq_zero, ZMod.card]

end Characters

/-- A local test that covers rows, columns and pairs of squares. -/
def Detects (L : Local R p) (i j : R) (x y : Cell (ZMod p)) : Prop :=
  score L i x y ≠ 0 → score L j x y ≠ 0 → x = y

section Detection

variable {L : Local R p} {i j : R} {x y : Cell (ZMod p)}

lemma hit (h : score L i x y ≠ 0) :
    ∃ b, L.sym (i, b) x = L.sym (i, b) y := by
  by_contra hn
  apply h
  funext b
  exact ite_eq_right (fun e => hn ⟨b, e⟩)

lemma detect_row (h : x.1 = y.1) : Detects L i i x y := by
  intro hi _
  obtain ⟨b, hb⟩ := hit hi
  exact L.row (i, b) _ _ h hb

lemma detect_col (h : x.2 = y.2) : Detects L i i x y := by
  intro hi _
  obtain ⟨b, hb⟩ := hit hi
  exact L.col (i, b) _ _ h hb

lemma detect_pair (h : i ≠ j) : Detects L i j x y := by
  intro hi hj
  obtain ⟨b, hb⟩ := hit hi
  obtain ⟨c, hc⟩ := hit hj
  exact L.pair (i, b) (j, c) _ _ (fun e => h (Prod.mk.inj e).1) hb hc

lemma Detects.symm (h : Detects L i j x y) : Detects L j i x y :=
  fun hj hi => h hi hj

/-- If one score is nonzero, the other score is constant in the bit.
Indeed it either vanishes or comes from an unchanged cell. -/
lemma Detects.constant (h : Detects L i j x y) (hi : score L i x y ≠ 0) :
    score L j x y false = score L j x y true := by
  by_cases zj : score L j x y = 0
  · rw [zj]
    rfl
  · simp [score, h hi zj]

end Detection

lemma rotate {a b c : Bool → ℂ} (h : total a b c ≠ 0) :
    total b c a ≠ 0 := by
  rwa [show total b c a = total a b c by unfold total; ring]

/-- If the first score vanishes, the nonzero total forces a nonzero
second score and a nonconstant third score. In the other square the
second score is then constant and the third vanishes, killing its total. -/
lemma first_ne_zero {a b c d e f : Bool → ℂ}
    (h : total a b c ≠ 0) (k : total d e f ≠ 0)
    (hb : b ≠ 0 → e false = e true) (hf : f ≠ 0 → c false = c true) : a ≠ 0 := by
  intro za
  have nb : b ≠ 0 := by
    intro zb
    exact h (by simp [total, za, zb])
  have zf : f = 0 := by
    by_contra nf
    exact h (by simp [total, za, hf nf])
  exact k (by simp [total, zf, hb nb])

lemma detect_first {U : Local R p} {V : Local R q} {W : Local R r}
    {i j : R} {x x' : Cell (ZMod p)} {y y' : Cell (ZMod q)} {z z' : Cell (ZMod r)}
    (hx : Detects U i j x x') (hy : Detects V i j y y') (hz : Detects W i j z z')
    (h : total (score U i x x') (score V i y y') (score W i z z') ≠ 0)
    (k : total (score U j x x') (score V j y y') (score W j z z') ≠ 0) :
    x = x' :=
  hx (first_ne_zero h k hy.constant hz.symm.constant)
    (first_ne_zero k h hy.symm.constant hz.constant)

abbrev Grid (p q r : ℕ) := ZMod p × ZMod q × ZMod r

def part₀ (x : Cell (Grid p q r)) : Cell (ZMod p) := (x.1.1, x.2.1)
def part₁ (x : Cell (Grid p q r)) : Cell (ZMod q) := (x.1.2.1, x.2.2.1)
def part₂ (x : Cell (Grid p q r)) : Cell (ZMod r) := (x.1.2.2, x.2.2.2)

lemma cell_ext {x y : Cell (Grid p q r)}
    (h₀ : part₀ x = part₀ y) (h₁ : part₁ x = part₁ y) (h₂ : part₂ x = part₂ y) :
    x = y := by
  obtain ⟨a₀, b₀⟩ := Prod.mk.inj h₀
  obtain ⟨a₁, b₁⟩ := Prod.mk.inj h₁
  obtain ⟨a₂, b₂⟩ := Prod.mk.inj h₂
  exact Prod.ext (Prod.ext a₀ (Prod.ext a₁ a₂)) (Prod.ext b₀ (Prod.ext b₁ b₂))

def scale (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)⁻¹

lemma scale_unit (n : ℕ) [NeZero n] :
    star (scale n) * (scale n * (n : ℂ)) = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold scale
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
    inv_mul_cancel₀ hn]

section Vectors

variable [NeZero p] [NeZero q] [NeZero r]
  (U : Local R p) (V : Local R q) (W : Local R r)

/-- The three local character factors before normalization. -/
def wave (i : R) (x : Cell (Grid p q r)) : Grid p q r → ℂ :=
  mix (phase U i (part₀ x)) (phase V i (part₁ x)) (phase W i (part₂ x))

lemma wave_bracket (i : R) (x y : Cell (Grid p q r)) :
    bracket (wave U V W i x) (wave U V W i y) =
      total (score U i (part₀ x) (part₀ y)) (score V i (part₁ x) (part₁ y))
        (score W i (part₂ x) (part₂ y)) := by
  calc
    _ = ∑ t, mix (ratio U i (part₀ x) (part₀ y)) (ratio V i (part₁ x) (part₁ y))
          (ratio W i (part₂ x) (part₂ y)) t := by
      unfold bracket
      apply Finset.sum_congr rfl
      intro t _
      simp only [wave, mix, ratio, star_mul]
      ring
    _ = _ := by
      rw [sum_mix _ _ _ (ratio_zero U i _ _) (ratio_zero V i _ _) (ratio_zero W i _ _)]
      simp only [sum_ratio]

def entry (i : R) (x : Cell (Grid p q r)) : Grid p q r → ℂ :=
  scale (p * q * r) • wave U V W i x

lemma entry_unit (i : R) (x : Cell (Grid p q r)) :
    bracket (entry U V W i x) (entry U V W i x) = 1 := by
  unfold entry
  rw [bracket_smul_left, bracket_smul_right, wave_bracket]
  simpa [total, score, Nat.cast_mul] using scale_unit (p * q * r)


/-- Two nonzero global inner products force equality at each local cell. -/
lemma identify (i j : R) (x y : Cell (Grid p q r))
    (h₀ : Detects U i j (part₀ x) (part₀ y))
    (h₁ : Detects V i j (part₁ x) (part₁ y))
    (h₂ : Detects W i j (part₂ x) (part₂ y))
    (hi : bracket (entry U V W i x) (entry U V W i y) ≠ 0)
    (hj : bracket (entry U V W j x) (entry U V W j y) ≠ 0) : x = y := by
  simp only [entry, bracket_smul_left, bracket_smul_right, wave_bracket] at hi hj
  have a := right_ne_zero_of_mul (right_ne_zero_of_mul hi)
  have b := right_ne_zero_of_mul (right_ne_zero_of_mul hj)
  exact cell_ext (detect_first h₀ h₁ h₂ a b)
    (detect_first h₁ h₂ h₀ (rotate a) (rotate b))
    (detect_first h₂ h₀ h₁ (rotate (rotate a)) (rotate (rotate b)))

lemma char_ne_zero (t : ZMod p) : ZMod.stdAddChar t ≠ 0 :=
  Circle.coe_ne_zero (ZMod.toCircle t)

variable [Fact (1 < p)] [Fact (1 < q)] [Fact (1 < r)]

/-- The zero coordinate fixes the common scalar. Singleton coordinates
recover the false symbols, and pairs of adjacent coordinates recover
the true symbols after cancellation of a known nonzero factor. -/
lemma entry_ray (i : R) (x y : Cell (Grid p q r)) (z : ℂ)
    (h : ∀ t, entry U V W i x t = z * entry U V W i y t) : x = y := by
  have hs : scale (p * q * r) ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one (scale_unit _))
  have e (t) : wave U V W i x t = z * wave U V W i y t := by
    apply mul_left_cancel₀ hs
    rw [mul_left_comm _ z]
    exact h t
  have hz : z = 1 := by simpa [wave, mix, phase] using (e (0, 0, 0)).symm
  subst z
  have h₀ := e (1, 0, 0)
  have h₁ := e (0, 1, 0)
  have h₂ := e (0, 0, 1)
  have h₀₁ := e (1, 1, 0)
  have h₁₂ := e (0, 1, 1)
  have h₂₀ := e (1, 0, 1)
  simp [wave, mix, phase] at h₀ h₁ h₂ h₀₁ h₁₂ h₂₀
  rw [h₁] at h₀₁
  rw [h₂] at h₁₂
  rw [h₀] at h₂₀
  apply cell_ext
  · exact U.pair (i, false) (i, true) _ _ (by simp) (ZMod.injective_stdAddChar h₀)
      (ZMod.injective_stdAddChar (mul_right_cancel₀ (char_ne_zero _) h₀₁))
  · exact V.pair (i, false) (i, true) _ _ (by simp) (ZMod.injective_stdAddChar h₁)
      (ZMod.injective_stdAddChar (mul_right_cancel₀ (char_ne_zero _) h₁₂))
  · exact W.pair (i, false) (i, true) _ _ (by simp) (ZMod.injective_stdAddChar h₂)
      (ZMod.injective_stdAddChar (mul_left_cancel₀ (char_ne_zero _) h₂₀))

def construct : Maximal R (Grid p q r) where
  vec := entry U V W
  unit := entry_unit U V W
  ray := entry_ray U V W
  row i x y h k :=
    identify U V W i i x y (detect_row (congrArg (fun a : Grid p q r => a.1) h))
      (detect_row (congrArg (fun a : Grid p q r => a.2.1) h))
      (detect_row (congrArg (fun a : Grid p q r => a.2.2) h)) k k
  col i x y h k :=
    identify U V W i i x y (detect_col (congrArg (fun a : Grid p q r => a.1) h))
      (detect_col (congrArg (fun a : Grid p q r => a.2.1) h))
      (detect_col (congrArg (fun a : Grid p q r => a.2.2) h)) k k
  pair i j x y h :=
    identify U V W i j x y (detect_pair h) (detect_pair h) (detect_pair h)

end Vectors
end ThreeFactors

/-- Proposition 3 for three possibly different orders. Each input supplies
two classical squares per output index, labeled by the two Booleans. -/
theorem cycle_three {R : Type} {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (U : C (R × Bool) p) (V : C (R × Bool) q) (W : C (R × Bool) r) :
    M R (p * q * r) := by
  let : NeZero p := NeZero.of_gt (show 1 < p from hp)
  let : NeZero q := NeZero.of_gt (show 1 < q from hq)
  let : NeZero r := NeZero.of_gt (show 1 < r from hr)
  let : Fact (1 < p) := ⟨hp⟩
  let : Fact (1 < q) := ⟨hq⟩
  let : Fact (1 < r) := ⟨hr⟩
  apply (ThreeFactors.construct (U.on (ZMod.card p)) (V.on (ZMod.card q))
    (W.on (ZMod.card r))).certify
  simp [ThreeFactors.Grid, Fintype.card_prod, ZMod.card, Nat.mul_assoc]

/-- The equal-order specialization used for the cube input. -/
theorem cycle {R : Type} {p : ℕ} (hp : 2 ≤ p) (L : C (R × Bool) p) : M R (p^3) := by
  simpa [pow_succ] using cycle_three hp hp hp L L L

end QuantumLatin
