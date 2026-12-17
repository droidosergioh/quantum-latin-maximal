module

public import QuantumLatin.Cycle
public import QuantumLatin.Hilbert

/-!
# An explicit pair of order 27

The four directions in a local plane over the field of three elements are
all used for symbols. Rows and columns live on the product of the three
planes. We retain the cycle expansion from `QuantumLatin.Cycle` without
requiring the symbols to be Latin squares on an individual plane.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
namespace Order27
open ThreeFactors

abbrev K := ZMod 3
abbrev T := K × K × K
abbrev Plane := K × K
abbrev H := Plane × Plane × Plane

def J (a : Plane) : Plane := (a.1 + a.2, a.1 - a.2)
def J₃ (a : H) : H := (J a.1, J a.2.1, J a.2.2)
def D (t : T) : H := ((t.1, -t.2.2), (t.2.1, -t.1), (t.2.2, -t.2.1))
def label (x : T × T) : H := D x.1 + J₃ (D x.2)

lemma label_sub (x y : T × T) : label (x - y) = label x - label y := by
  ext <;> simp [label, D, J₃, J] <;> ring

/-- The two index spaces are complementary. Test the kernel on 3^6 inputs. -/
lemma label_injective : Function.Injective label := by
  have ker : ∀ a b c d e f : K,
      label ((a,b,c),(d,e,f)) = 0 → ((a,b,c),(d,e,f)) = (0 : T × T) := by decide +kernel
  intro x y he
  exact sub_eq_zero.mp (ker _ _ _ _ _ _ (show label (x - y) = 0 by rw [label_sub, he, sub_self]))

/-- The two choices of direction for each output. -/
def dir (i : Fin 2) (b : Bool) : Plane :=
  let d : Plane := if b then (0, 1) else (1, 0)
  if i = 0 then d else J d

def sym (i : Fin 2) (a : Plane) (b : Bool) : K :=
  a.1 * (dir i b).1 + a.2 * (dir i b).2

def exponent (i : Fin 2) (a : H) (x : T) : K :=
  x.1 * sym i a.1 (decide (x.2.1 ≠ 0)) +
  x.2.1 * sym i a.2.1 (decide (x.2.2 ≠ 0)) +
  x.2.2 * sym i a.2.2 (decide (x.1 ≠ 0))

def raw (i : Fin 2) (a : H) (x : T) : ℂ := ZMod.stdAddChar (exponent i a x)
def entry (i : Fin 2) (x : T × T) : T → ℂ := scale 27 • raw i (label x)

lemma raw_sub (i : Fin 2) (a b : H) (x : T) :
    star (raw i a x) * raw i b x = raw i (b - a) x := by
  unfold raw
  rw [star_char, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [exponent, sym, Prod.fst_sub, Prod.snd_sub]
  ring

lemma scalar (i : Fin 2) (x y : T × T) :
    bracket (entry i x) (entry i y) =
      star (scale 27) * (scale 27 * ∑ t, raw i (label (y - x)) t) := by
  rw [entry, entry, bracket_smul_left, bracket_smul_right, label_sub]
  simp only [bracket, raw_sub]

lemma entry_unit (i : Fin 2) (x : T × T) :
    bracket (entry i x) (entry i x) = 1 := by
  rw [scalar, label_sub, sub_self]
  simpa [raw, exponent, sym, T, K, ZMod.card] using
    (show star (scale 27) * (scale 27 * (27 : ℂ)) = 1 from scale_unit 27)

lemma nonzero {i : Fin 2} {x y : T × T}
    (h : bracket (entry i x) (entry i y) ≠ 0) : ∑ t, raw i (label (y - x)) t ≠ 0 := by
  rw [scalar] at h
  exact right_ne_zero_of_mul (right_ne_zero_of_mul h)

/-- The origin fixes the phase. Singletons recover the first symbol,
and the three adjacent pairs then recover the second symbol. -/
lemma ray (i : Fin 2) (x y : T × T) (z : ℂ)
    (h : ∀ t, entry i x t = z * entry i y t) : x = y := by
  have hs : scale 27 ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one (scale_unit _))
  have hz : z = 1 := by
    have e : scale 27 = z * scale 27 := by
      simpa [entry, raw, exponent] using h (0, 0, 0)
    exact mul_right_cancel₀ hs (e.symm.trans (one_mul _).symm)
  subst z
  have eq (t) : exponent i (label x) t = exponent i (label y) t :=
    ZMod.injective_stdAddChar (mul_left_cancel₀ hs ((h t).trans (one_mul _)))
  have e₀ := eq (1, 0, 0)
  have e₁ := eq (0, 1, 0)
  have e₂ := eq (0, 0, 1)
  have e₀₁ := eq (1, 1, 0)
  have e₁₂ := eq (0, 1, 1)
  have e₂₀ := eq (1, 0, 1)
  simp [exponent] at e₀ e₁ e₂ e₀₁ e₁₂ e₂₀
  rw [e₁] at e₀₁
  rw [e₂] at e₁₂
  rw [e₀] at e₂₀
  have recover : ∀ j : Fin 2, ∀ a b : Plane,
      sym j a false = sym j b false → sym j a true = sym j b true → a = b := by decide
  exact label_injective (Prod.ext (recover i _ _ e₀ (add_right_cancel e₀₁))
    (Prod.ext (recover i _ _ e₁ (add_right_cancel e₁₂)) (recover i _ _ e₂ (add_left_cancel e₂₀))))

section Lines

/-- The projections of A and B, and of their images under J.
The flag indicates variation along JD instead of D. -/
def axis (i : Fin 2) (tw : Bool) (x y : K) : Plane :=
  let d := dir i (decide (y ≠ 0))
  let v := if tw then J d else d
  (x * v.1, x * v.2)

/-- The two lists A and B in the original coordinates of H. -/
def point (i : Fin 2) (x : T) : H :=
  (axis i false x.1 x.2.1, axis i false x.2.1 x.2.2, axis i false x.2.2 x.1)

lemma point_J (x : T) : point 1 x = J₃ (point 0 x) := by
  ext <;> simp [point, axis, dir, J₃, J] <;> ring

def pairing (a b : H) : K :=
  a.1.1 * b.1.1 + a.1.2 * b.1.2 + a.2.1.1 * b.2.1.1 + a.2.1.2 * b.2.1.2 +
  a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

lemma exponent_eq (i : Fin 2) (a : H) (x : T) :
    exponent i a x = pairing a (point i x) := by
  simp [exponent, sym, point, pairing, axis]
  ring

def proj (i : Fin 2) (tw : Bool) (x : T) : T :=
  let a := axis i tw x.1 x.2.1
  let b := axis i tw x.2.1 x.2.2
  let c := axis i tw x.2.2 x.1
  (a.1 - b.2, b.1 - c.2, c.1 - a.2)

lemma proj_bijective (i : Fin 2) (tw : Bool) : Function.Bijective (proj i tw) := by
  have check : ∀ j : Fin 2, ∀ b : Bool, ∀ a c d e f g : K,
      proj j b (a,c,d) = proj j b (e,f,g) → (a,c,d) = (e,f,g) := by
    decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y =>
    check i tw x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2, rfl⟩

lemma point_injective (i : Fin 2) : Function.Injective (point i) := by
  intro x y he
  apply (proj_bijective i false).1
  exact congrArg (fun a : H =>
    (a.1.1 - a.2.1.2, a.2.1.1 - a.2.2.2, a.2.2.1 - a.1.2)) he

def line (tw : Bool) (t : T) : H := if tw then J₃ (D t) else D t
def dot (x t : T) : K := x.1 * t.1 + x.2.1 * t.2.1 + x.2.2 * t.2.2

lemma project (i : Fin 2) (tw : Bool) (t x : T) :
    exponent i (line tw t) x = dot (proj i tw x) t := by
  cases tw <;> simp [line, exponent, sym, dot, proj, axis, D, J₃, J] <;> ring

lemma fourier (t : T) (h : ∑ x, ZMod.stdAddChar (dot x t) ≠ 0) : t = 0 := by
  simp only [Fintype.sum_prod_type, dot, AddChar.map_add_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 3)] at h
  have a : t.1 = 0 := by by_contra hn; simp [hn] at h
  have b : t.2.1 = 0 := by by_contra hn; simp [hn] at h
  have c : t.2.2 = 0 := by by_contra hn; simp [hn] at h
  exact Prod.ext a (Prod.ext b c)

lemma on_line (i : Fin 2) (tw : Bool) (t : T)
    (h : ∑ x, raw i (line tw t) x ≠ 0) : t = 0 := by
  let e := Equiv.ofBijective _ (proj_bijective i tw)
  simp only [raw, project] at h
  apply fourier
  rw [← e.sum_comp (fun x => ZMod.stdAddChar (dot x t))]
  exact h

lemma row (i : Fin 2) (x y : T × T) (h : x.1 = y.1)
    (k : bracket (entry i x) (entry i y) ≠ 0) : x = y := by
  have e : label (y - x) = line true (y.2 - x.2) := by
    simp [label, line, h, show D 0 = 0 by ext <;> simp [D]]
  have hn := nonzero k
  rw [e] at hn
  exact Prod.ext h (sub_eq_zero.mp (on_line i true _ hn)).symm

lemma col (i : Fin 2) (x y : T × T) (h : x.2 = y.2)
    (k : bracket (entry i x) (entry i y) ≠ 0) : x = y := by
  have e : label (y - x) = line false (y.1 - x.1) := by
    simp [label, line, h, show J₃ (D 0) = 0 by ext <;> simp [D, J₃, J]]
  have hn := nonzero k
  rw [e] at hn
  exact Prod.ext (sub_eq_zero.mp (on_line i false _ hn)).symm h

end Lines

section Products

def weight (i : Fin 2) (a : Plane) (b : Bool) : ℂ :=
  if sym i a b = 0 then 3 else 0

def factor (i : Fin 2) (a : Plane) (b : Bool) (x : K) : ℂ :=
  ZMod.stdAddChar (x * sym i a b)

lemma sum_factor (i : Fin 2) (a : Plane) (b : Bool) :
    ∑ x, factor i a b x = weight i a b := by
  unfold factor
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 3)]
  simp [weight, ZMod.card]

lemma sum_raw (i : Fin 2) (a : H) :
    ∑ x, raw i a x = total (weight i a.1) (weight i a.2.1) (weight i a.2.2) := by
  have f (p : Plane) (b : Bool) : factor i p b 0 = 1 := by simp [factor]
  calc
    _ = ∑ x, mix (factor i a.1) (factor i a.2.1) (factor i a.2.2) x := by
      simp only [raw, exponent, AddChar.map_add_eq_mul, mix, factor]
    _ = _ := by
      rw [sum_mix _ _ _ (f _) (f _) (f _)]
      simp only [sum_factor]

lemma weight_hit {i : Fin 2} {a : Plane} (h : weight i a ≠ 0) : ∃ b, sym i a b = 0 := by
  by_contra hn
  apply h
  funext b
  exact ite_eq_right (fun e => hn ⟨b, e⟩)

/-- Any two directions belonging to different outputs are independent. -/
lemma cross {i j : Fin 2} (h : i ≠ j) {a : Plane}
    (hi : weight i a ≠ 0) (hj : weight j a ≠ 0) : a = 0 := by
  have test : ∀ i j : Fin 2, i ≠ j → ∀ a : Plane, ∀ b c : Bool,
      sym i a b = 0 → sym j a c = 0 → a = 0 := by decide
  obtain ⟨b, hb⟩ := weight_hit hi
  obtain ⟨c, hc⟩ := weight_hit hj
  exact test i j h a b c hb hc

lemma constant {i j : Fin 2} (h : i ≠ j) (a : Plane) (hi : weight i a ≠ 0) :
    weight j a false = weight j a true := by
  by_cases hj : weight j a = 0
  · rw [hj]; rfl
  · simp [cross h hi hj, weight, sym]

lemma first {i j : Fin 2} (h : i ≠ j) {a b c : Plane}
    (hi : total (weight i a) (weight i b) (weight i c) ≠ 0)
    (hj : total (weight j a) (weight j b) (weight j c) ≠ 0) : a = 0 :=
  cross h (first_ne_zero hi hj (constant h b) (constant h.symm c))
    (first_ne_zero hj hi (constant h.symm b) (constant h c))

lemma pair (i j : Fin 2) (x y : T × T) (h : i ≠ j)
    (hi : bracket (entry i x) (entry i y) ≠ 0)
    (hj : bracket (entry j x) (entry j y) ≠ 0) : x = y := by
  have a := nonzero hi
  have b := nonzero hj
  rw [sum_raw] at a b
  apply label_injective
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← label_sub]
  exact Prod.ext (first h a b) (Prod.ext (first h (rotate a) (rotate b))
    (first h (rotate (rotate a)) (rotate (rotate b))))

end Products

def construct : Maximal (Fin 2) T where
  vec := entry
  unit := entry_unit
  ray := ray
  row := row
  col := col
  pair := pair

theorem card : Fintype.card T = 27 := by
  simp [T, K, ZMod.card]

/-- The same explicit pair on the standard alphabet. -/
def squares : Maximal (Fin 2) (Fin 27) :=
  construct.relabel (Fintype.equivFinOfCardEq card)

end Order27

theorem order27 : IsFamily Order27.squares.state := Order27.squares.as_family

theorem order27_hilbert :
    ∃ v : Fin 2 → Fin 27 × Fin 27 → Space (Fin 27), IsFamily v :=
  ⟨Order27.squares.state, order27⟩

end QuantumLatin
