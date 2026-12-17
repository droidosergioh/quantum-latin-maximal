module

public import QuantumLatin.Cycle
public import QuantumLatin.Hilbert

/-!
# An explicit pair of order 32

Two bits select a block of the vector and three bits index its eight
coordinates. Complex amplitudes use fourth and third roots of unity.
The checks on the two lists and the allowed bit flips are finite
propositions verified by kernel reduction.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
namespace Order32
open ThreeFactors (scale scale_unit char_ne_zero star_char)

abbrev Bit := ZMod 2
abbrev Q := ZMod 4
abbrev U := ZMod 3
abbrev Pair := Bit × Bit
abbrev T := Bit × Bit × Bit
abbrev A := Pair × T
abbrev Cell := A × A
abbrev G := Q × Q × Bit × Bit

def twice (x : Bit) : Q := 2 * (x.val : Q)
def code (r ρ : Bit) : Q := (r.val : Q) + twice ρ
def parity (x : Q) : Bit := (x.val : Bit)

lemma twice_add : ∀ a b : Bit, twice (a + b) = twice a + twice b := by decide
lemma twice_sub : ∀ a b : Bit, twice (a - b) = twice a - twice b := by decide
lemma twice_zero : twice 0 = 0 := by decide
lemma read_code : ∀ a b c d : Bit, code a b = code c d → a = c ∧ b = d := by decide
lemma parity_sub : ∀ a b c d : Bit, parity (code a b - code c d) = a - c := by decide

/-- Two lists in (x,y,z,w) coordinates. On A the index is (p,q,u),
and on B it is (q,p,u), where p and q are the parities and u = z + w. -/
def listed (i : Fin 2) (t : T) : G :=
  let (p,q,u) := t
  if i = 0 then
    if p = 0 then
      if q = 0 then (if u = 0 then (0,0,0,0) else (0,0,0,1))
      else (if u = 0 then (0,1,0,0) else (0,3,0,1))
    else
      if q = 0 then (if u = 0 then (1,0,0,0) else (3,0,0,1))
      else (if u = 0 then (3,3,1,1) else (1,1,1,0))
  else
    if p = 0 then
      if q = 0 then (if u = 0 then (0,0,0,0) else (0,0,1,0))
      else (if u = 0 then (1,2,0,0) else (3,2,1,0))
    else
      if q = 0 then (if u = 0 then (2,3,0,0) else (2,1,1,0))
      else (if u = 0 then (1,3,1,1) else (3,1,0,1))

def swap (g : G) : G := (g.2.1, g.1, g.2.2)

/-- Use z,u in place of z,w. On B swap the first two coordinates
and make the same swap on frequencies. This unifies the line proofs. -/
def point (i : Fin 2) (x : T) : G :=
  let a := listed i x
  let k := if i = 0 then a else swap a
  (k.1, k.2.1, k.2.2.1, k.2.2.1 + k.2.2.2)

lemma origin : ∀ i : Fin 2, point i 0 = 0 := by decide
lemma point_index : ∀ i : Fin 2, ∀ x : T,
    (parity (point i x).1, parity (point i x).2.1, (point i x).2.2.2) = x := by decide

/-- The additive pairing valued in Z/4. -/
def dot (f a : G) : Q :=
  f.1 * a.1 + f.2.1 * a.2.1 + twice (f.2.2.1 * a.2.2.1 + f.2.2.2 * a.2.2.2)

lemma dot_add (f a b : G) : dot f (a + b) = dot f a + dot f b := by
  simp only [dot, Prod.fst_add, Prod.snd_add, mul_add]
  rw [add_add_add_comm (f.2.2.1 * a.2.2.1), twice_add]
  ring

lemma dot_sub (f g a : G) : dot (f - g) a = dot f a - dot g a := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub, sub_mul]
  rw [sub_add_sub_comm (f.2.2.1 * a.2.2.1), twice_sub]
  ring

lemma dot_swap (f a : G) : dot (swap f) a = dot f (swap a) := by
  simp only [dot, swap]
  ring

/-- Either list detects every nontrivial character. -/
lemma detects : ∀ i : Fin 2, ∀ f : G, (∀ x : T, dot f (point i x) = 0) → f = 0 := by
  decide +kernel

/-- Return to the common order of x,y when adding one point from each list. -/
def tile (v : T × T) : G := point 0 v.1 + swap (point 1 v.2)

lemma tiling : Function.Bijective tile := by
  have check : ∀ x y v w : T, tile (x,y) = tile (v,w) → (x,y) = (v,w) := by
    decide +kernel
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨fun x y => check x.1 x.2 y.1 y.2, by simp [T, G, Q, Bit, ZMod.card]⟩

section Phases

/-- Sign and third-root exponents of the manuscript's L factor. -/
def sign (l : Pair) (x : T) : Bit :=
  l.1 * x.1 + l.2 * (x.2.1 + x.2.2 * x.1)

def tint (l : Pair) (x : T) : U :=
  (l.1.val : U) * (x.2.2.val : U) + (l.2.val : U) * (x.1.val : U)

def power (i : Fin 2) (f : G) (l : Pair) (x : T) : Q :=
  dot f (point i x) + twice (sign l x)

def wave (i : Fin 2) (f : G) (l : Pair) (x : T) : ℂ :=
  ZMod.stdAddChar (power i f l x) * ZMod.stdAddChar (tint l x)

def ratio (i : Fin 2) (f : G) (l m : Pair) (x : T) : ℂ :=
  ZMod.stdAddChar (power i f (m - l) x) * ZMod.stdAddChar (tint m x - tint l x)

lemma wave_zero (i : Fin 2) (f : G) (l : Pair) : wave i f l 0 = 1 := by
  simp [wave, power, origin, dot, sign, tint, twice_zero]

lemma sign_sub (a b : Pair) (x : T) : sign (a - b) x = sign a x - sign b x := by
  simp only [sign, Prod.fst_sub, Prod.snd_sub]
  ring

lemma wave_ratio (i : Fin 2) (f g : G) (l m : Pair) (x : T) :
    star (wave i f l x) * wave i g m x = ratio i (g - f) l m x := by
  have hp : power i (g - f) (m - l) x = power i g m x - power i f l x := by
    simp only [power, dot_sub, sign_sub, twice_sub]
    ring
  rw [ratio, hp]
  simp only [wave, sub_eq_add_neg, AddChar.map_add_eq_mul, star_mul, star_char]
  ring

lemma ratio_same (i : Fin 2) (f : G) (l : Pair) (x : T) :
    ratio i f l l x = ZMod.stdAddChar (dot f (point i x)) := by
  simp [ratio, power, sign, twice_zero]

/-- Fourth powers erase precisely the fourth-root factor. -/
lemma split_roots {a b : Q} {c d : U}
    (h : ZMod.stdAddChar a * ZMod.stdAddChar c = ZMod.stdAddChar b * ZMod.stdAddChar d) :
    a = b ∧ c = d := by
  have q : ∀ x : Q, (4 : ℕ) • x = 0 := by decide
  have u : ∀ x : U, (4 : ℕ) • x = x := by decide
  have e := congrArg (fun z : ℂ => z ^ 4) h
  simp only [mul_pow, ← AddChar.map_nsmul_eq_pow, q, u, AddChar.map_zero_eq_one, one_mul] at e
  have hc := ZMod.injective_stdAddChar e
  subst d
  exact ⟨ZMod.injective_stdAddChar (mul_right_cancel₀ (char_ne_zero _) h), rfl⟩

lemma read_wave (i : Fin 2) (f g : G) (l m : Pair)
    (h : ∀ x, wave i f l x = wave i g m x) : f = g ∧ l = m := by
  have split (x : T) := split_roots (a := power i f l x) (b := power i g m x)
    (c := tint l x) (d := tint m x) (h x)
  have read : ∀ a b : Pair,
      tint a (0,0,1) = tint b (0,0,1) → tint a (1,0,0) = tint b (1,0,0) → a = b := by decide
  have he := read l m (split (0,0,1)).2 (split (1,0,0)).2
  subst m
  refine ⟨sub_eq_zero.mp (detects i (f - g) ?_), rfl⟩
  intro x
  rw [dot_sub, sub_eq_zero]
  exact add_right_cancel (split x).1

end Phases

section Cancellation

/-- A nonzero sum cannot acquire a nontrivial fourth root of unity
under a translation of its summation variable. -/
lemma shift {X : Type} [AddCommGroup X] [Fintype X] (g : X → ℂ)
    (h : ∑ x, g x ≠ 0) (v : X) (q : Q)
    (hv : ∀ x, g (v + x) = ZMod.stdAddChar q * g x) : q = 0 := by
  have e : ∑ x, g (v + x) = ∑ x, g x := Equiv.sum_comp (Equiv.addLeft v) g
  simp only [hv, ← Finset.mul_sum] at e
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ h (e.trans (one_mul _).symm)

/-- A legal flip keeps the third-root ratio and reverses the sign
of the fourth-root ratio. Its parameters are differences of labels. -/
def Flip (i : Fin 2) (f : G) (l : Pair) (v : T) : Prop :=
  (l.1 = 0 ∨ v.2.2 = 0) ∧ (l.2 = 0 ∨ v.1 = 0) ∧
  ∀ x : T, power i f l (v + x) = 2 + power i f l x

def rowShift (l : Pair) : T :=
  if l.2 ≠ 0 then (0,1,0) else if l.1 ≠ 0 then (1,0,0) else (0,0,1)

def colShift (f : G) (l : Pair) : T :=
  if l.2 ≠ 0 then (0,0,1) else if f.1 ≠ 0 then (1,0,0) else (0,1,0)

def OnRow (f : G) : Prop := f.1 = 0 ∧ f.2.1 = 0 ∧ f.2.2.1 = 0

def OnCol (f : G) (l : Pair) : Prop :=
  l.1 = 0 ∧ f.2.2.1 = 0 ∧ f.2.2.2 = l.2 ∧ parity f.1 = l.2 ∧ parity f.2.1 = 0

/-- On a row toggle Q, P or u in that order of priority. -/
lemma row_flip : ∀ i : Fin 2, ∀ f : G, ∀ l : Pair, OnRow f →
    ¬(f = 0 ∧ l = 0) → Flip i f l (rowShift l) := by
  unfold OnRow Flip
  decide +kernel

local instance (f : G) (l : Pair) : Decidable (OnCol f l) := by
  unfold OnCol
  infer_instance

/-- On a column toggle u first when the second label bit changes.
Otherwise use the nonzero even frequency on P or Q. -/
lemma col_flip : ∀ i : Fin 2, ∀ f : G, ∀ l : Pair, OnCol f l →
    ¬(f = 0 ∧ l = 0) → Flip i f l (colShift f l) := by
  unfold Flip
  decide +kernel

lemma cancel_line (i : Fin 2) (f : G) (l m : Pair)
    (h : ∑ x, ratio i f l m x ≠ 0) (v : T)
    (hv : ¬(f = 0 ∧ m - l = 0) → Flip i f (m - l) v) : f = 0 ∧ m = l := by
  suffices he : f = 0 ∧ m - l = 0 from ⟨he.1, sub_eq_zero.mp he.2⟩
  by_contra hn
  obtain ⟨ha,hb,hp⟩ := hv hn
  have keep : ∀ a b w x : Bit, (a - b = 0 ∨ w = 0) →
      (a.val : U) * ((w+x).val : U) - (b.val : U) * ((w+x).val : U) =
      (a.val : U) * (x.val : U) - (b.val : U) * (x.val : U) := by decide
  have ht (x : T) : tint m (v + x) - tint l (v + x) = tint m x - tint l x := by
    simp only [tint, Prod.fst_add, Prod.snd_add]
    rw [add_sub_add_comm, keep m.1 l.1 _ _ ha, keep m.2 l.2 _ _ hb, ← add_sub_add_comm]
  apply (show (2 : Q) ≠ 0 by decide)
  apply shift _ h v
  intro x
  rw [ratio, ratio, hp, ht, AddChar.map_add_eq_mul, mul_assoc]

end Cancellation

section Products

lemma full_sum (f : G) (h : ∑ a, ZMod.stdAddChar (dot f a) ≠ 0) : f = 0 := by
  apply detects 0
  intro t
  apply shift _ h (point 0 t)
  intro x
  rw [dot_add, AddChar.map_add_eq_mul]

/-- With both outer labels fixed the two L factors disappear. Their
product sum is the sum of a character on the whole group. -/
lemma product_sum (f : G) (l m : Pair)
    (ha : ∑ x, ratio 0 f l l x ≠ 0)
    (hb : ∑ y, ratio 1 (swap f) m m y ≠ 0) : f = 0 := by
  let e := Equiv.ofBijective tile tiling
  apply full_sum
  rw [← e.sum_comp (fun a => ZMod.stdAddChar (dot f a))]
  change ∑ v : T × T, ZMod.stdAddChar (dot f (tile v)) ≠ 0
  rw [Fintype.sum_prod_type]
  simp only [tile, dot_add, AddChar.map_add_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [ratio_same, dot_swap] at ha hb
  exact mul_ne_zero ha hb

end Products

section Labels

/-- Write a row as ((r,s),(t,ρ,σ)), and invert the column coordinates
((r+b,s+c),(t+g,g+h,d+b+c)) over the two-element field. -/
def bitB (x : Cell) : Bit := x.2.1.1 - x.1.1.1
def bitC (x : Cell) : Bit := x.2.1.2 - x.1.1.2
def bitG (x : Cell) : Bit := x.2.2.1 - x.1.2.1
def bitH (x : Cell) : Bit := x.2.2.2.1 - bitG x
def bitD (x : Cell) : Bit := x.2.2.2.2 - bitB x - bitC x

def left (x : Cell) : Pair := (bitG x, bitC x)
def right (x : Cell) : Pair := (bitH x, bitB x)
def outer (i : Fin 2) (x : Cell) : Pair := if i = 0 then left x else right x
def phaseLabel (i : Fin 2) (x : Cell) : Pair := if i = 0 then right x else left x

/-- Frequencies in the x,y,z,u coordinates, with u = z + w. -/
def base (x : Cell) : G :=
  (code x.1.1.1 x.1.2.2.1, code x.1.1.2 x.1.2.2.2, x.1.2.1, bitD x)

def freq (i : Fin 2) (x : Cell) : G := if i = 0 then base x else swap (base x)

/-- The fourth-root exponent of χ in the original (x,y,z,w) coordinates. -/
def chiExp (c : Cell) (a : G) : Q :=
  (c.1.1.1.val : Q) * a.1 + (c.1.1.2.val : Q) * a.2.1 +
  twice (c.1.2.1 * a.2.2.1 + c.1.2.2.1 * parity a.1 + c.1.2.2.2 * parity a.2.1 +
    bitD c * (a.2.2.1 + a.2.2.2))

/-- The coordinate convention above gives precisely χ times the L factor. -/
lemma wave_formula (i : Fin 2) (c : Cell) (x : T) :
    wave i (freq i c) (phaseLabel i c) x =
      ZMod.stdAddChar (chiExp c (listed i x)) *
        (ZMod.stdAddChar (tint (phaseLabel i c) x) *
         ZMod.stdAddChar (twice (sign (phaseLabel i c) x))) := by
  have cm : ∀ r ρ : Bit, ∀ a : Q,
      code r ρ * a = (r.val : Q) * a + twice (ρ * parity a) := by decide
  have he : dot (freq i c) (point i x) = chiExp c (listed i x) := by
    by_cases hi : i = 0 <;>
      simp [point, freq, base, swap, hi, dot, chiExp, cm, twice_add] <;> ring
  rw [wave, power, he, AddChar.map_add_eq_mul]
  ring

def column (r : A) (a b : Pair) (d : Bit) : A :=
  ((b.2 + r.1.1, a.2 + r.1.2), (a.1 + r.2.1, b.1 + a.1, d + a.2 + b.2))

lemma reconstruct (x : Cell) : column x.1 (left x) (right x) (bitD x) = x.2 := by
  simp [column, left, right, bitD, bitH, bitG, bitB, bitC]

lemma read_cell {x y : Cell} (ha : left x = left y) (hb : right x = right y)
    (hf : base x = base y) : x = y := by
  simp only [base, Prod.mk.injEq] at hf
  obtain ⟨er,es,ht,hd⟩ := hf
  obtain ⟨hr,hρ⟩ := read_code _ _ _ _ er
  obtain ⟨hs,hσ⟩ := read_code _ _ _ _ es
  have row : x.1 = y.1 := Prod.ext (Prod.ext hr hs) (Prod.ext ht (Prod.ext hρ hσ))
  apply Prod.ext row
  rw [← reconstruct x, ← reconstruct y, row, ha, hb, hd]

lemma read_labels (i : Fin 2) {x y : Cell} (ho : outer i x = outer i y)
    (hf : freq i x = freq i y) (hl : phaseLabel i x = phaseLabel i y) : x = y := by
  by_cases hi : i = 0
  · simp only [outer, phaseLabel, freq, hi, ite_true] at ho hf hl
    exact read_cell ho hl hf
  · simp only [outer, phaseLabel, freq, ite_eq_right hi] at ho hf hl
    exact read_cell hl ho (congrArg swap hf)

lemma row_delta (i : Fin 2) {x y : Cell} (h : x.1 = y.1) :
    OnRow (freq i y - freq i x) := by
  by_cases hi : i = 0 <;> simp [OnRow, freq, hi, swap, base, h]

lemma col_delta (i : Fin 2) {x y : Cell} (h : x.2 = y.2) (ho : outer i x = outer i y) :
    OnCol (freq i y - freq i x) (phaseLabel i y - phaseLabel i x) := by
  have diff : ∀ a b c : Bit, (a - b) - (a - c) = b - c := by decide
  have db : bitB y - bitB x = y.1.1.1 - x.1.1.1 := by
    rw [bitB, bitB, h, diff]
  have dc : bitC y - bitC x = y.1.1.2 - x.1.1.2 := by
    rw [bitC, bitC, h, diff]
  have dg : bitG y - bitG x = y.1.2.1 - x.1.2.1 := by
    rw [bitG, bitG, h, diff]
  have dh : bitH y - bitH x = bitG y - bitG x := by
    rw [bitH, bitH, h, diff]
  have dd : bitD y - bitD x = (bitB y - bitB x) + (bitC y - bitC x) := by
    have d : ∀ a b c e f : Bit, (a - b - c) - (a - e - f) = (b - e) + (c - f) := by decide
    rw [bitD, bitD, h, d]
  by_cases hi : i = 0
  · simp only [outer, hi, ite_true, left, Prod.mk.injEq] at ho
    simp only [OnCol, freq, phaseLabel, hi, ite_true, right, base,
      Prod.fst_sub, Prod.snd_sub, parity_sub]
    rw [dh, ← dg, dd, ← db, ← dc, ho.1, ho.2]
    simp
  · simp only [outer, ite_eq_right hi, right, Prod.mk.injEq] at ho
    simp only [OnCol, freq, phaseLabel, ite_eq_right hi, left, base, swap,
      Prod.fst_sub, Prod.snd_sub, parity_sub]
    rw [← dg, ← dh, dd, ← db, ← dc, ho.1, ho.2]
    simp

end Labels

section Entries

/-- The factor e_{outer} embeds an eight-component vector into one block. -/
def block (a : Pair) (v : T → ℂ) (z : A) : ℂ := if z.1 = a then v z.2 else 0

def entry (i : Fin 2) (x : Cell) : A → ℂ :=
  scale 8 • block (outer i x) (wave i (freq i x) (phaseLabel i x))

lemma block_bracket (a b : Pair) (v w : T → ℂ) :
    bracket (block a v) (block b w) = if a = b then bracket v w else 0 := by
  unfold bracket
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [block, h]
  · intro c _ hc
    simp [block, hc]
  · simp

lemma scalar (i : Fin 2) (x y : Cell) :
    bracket (entry i x) (entry i y) =
      star (scale 8) * (scale 8 *
        (if outer i x = outer i y then
          ∑ t, ratio i (freq i y - freq i x) (phaseLabel i x) (phaseLabel i y) t
        else 0)) := by
  rw [entry, entry, bracket_smul_left, bracket_smul_right, block_bracket]
  simp only [bracket, wave_ratio]

lemma unit (i : Fin 2) (x : Cell) : bracket (entry i x) (entry i x) = 1 := by
  rw [scalar]
  simpa [ratio_same, dot, twice_zero, T, Bit, ZMod.card] using
    (show star (scale 8) * (scale 8 * (8 : ℂ)) = 1 from scale_unit 8)

lemma active {i : Fin 2} {x y : Cell} (h : bracket (entry i x) (entry i y) ≠ 0) :
    outer i x = outer i y ∧
    ∑ t, ratio i (freq i y - freq i x) (phaseLabel i x) (phaseLabel i y) t ≠ 0 := by
  rw [scalar] at h
  have hn := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  split at hn
  · exact ⟨by assumption, hn⟩
  · exact False.elim (hn rfl)

lemma ray (i : Fin 2) (x y : Cell) (z : ℂ)
    (h : ∀ a, entry i x a = z * entry i y a) : x = y := by
  have hs : scale 8 ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one (scale_unit _))
  have eq (a : A) : block (outer i x) (wave i (freq i x) (phaseLabel i x)) a =
      z * block (outer i y) (wave i (freq i y) (phaseLabel i y)) a := by
    apply mul_left_cancel₀ hs
    rw [mul_left_comm _ z]
    exact h a
  have atZero := eq (outer i x, 0)
  have ho : outer i x = outer i y := by
    by_contra hn
    simp [block, wave_zero, hn] at atZero
  have hz : z = 1 := by simpa [block, wave_zero, ho] using atZero.symm
  subst z
  have he (t : T) : wave i (freq i x) (phaseLabel i x) t =
      wave i (freq i y) (phaseLabel i y) t := by
    simpa [block, ho] using eq (outer i x, t)
  obtain ⟨hf,hl⟩ := read_wave i _ _ _ _ he
  exact read_labels i ho hf hl

lemma row (i : Fin 2) (x y : Cell) (h : x.1 = y.1)
    (k : bracket (entry i x) (entry i y) ≠ 0) : x = y := by
  obtain ⟨ho,hn⟩ := active k
  obtain ⟨hf,hl⟩ := cancel_line _ _ _ _ hn _ (row_flip _ _ _ (row_delta i h))
  exact read_labels i ho (sub_eq_zero.mp hf).symm hl.symm

lemma col (i : Fin 2) (x y : Cell) (h : x.2 = y.2)
    (k : bracket (entry i x) (entry i y) ≠ 0) : x = y := by
  obtain ⟨ho,hn⟩ := active k
  obtain ⟨hf,hl⟩ := cancel_line _ _ _ _ hn _ (col_flip _ _ _ (col_delta i h ho))
  exact read_labels i ho (sub_eq_zero.mp hf).symm hl.symm

lemma pair01 (x y : Cell) (ha : bracket (entry 0 x) (entry 0 y) ≠ 0)
    (hb : bracket (entry 1 x) (entry 1 y) ≠ 0) : x = y := by
  obtain ⟨hl,hn⟩ := active ha
  obtain ⟨hr,hm⟩ := active hb
  change left x = left y at hl
  change right x = right y at hr
  change ∑ t, ratio 0 (base y - base x) (right x) (right y) t ≠ 0 at hn
  change ∑ t, ratio 1 (swap (base y - base x)) (left x) (left y) t ≠ 0 at hm
  rw [hr] at hn
  rw [hl] at hm
  exact read_cell hl hr (sub_eq_zero.mp (product_sum _ _ _ hn hm)).symm

lemma pair (i j : Fin 2) (x y : Cell) (h : i ≠ j)
    (hi : bracket (entry i x) (entry i y) ≠ 0)
    (hj : bracket (entry j x) (entry j y) ≠ 0) : x = y := by
  have two : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases two i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pair01 x y hi hj
  · exact pair01 x y hj hi

end Entries

def construct : Maximal (Fin 2) A where
  vec := entry
  unit := unit
  ray := ray
  row := row
  col := col
  pair := pair

theorem card : Fintype.card A = 32 := by
  simp [A, Pair, T, Bit, ZMod.card]

/-- The explicit pair on the standard alphabet. -/
def squares : Maximal (Fin 2) (Fin 32) :=
  construct.relabel (Fintype.equivFinOfCardEq card)

end Order32

theorem order32 : IsFamily Order32.squares.state := Order32.squares.as_family

theorem order32_hilbert :
    ∃ v : Fin 2 → Fin 32 × Fin 32 → Space (Fin 32), IsFamily v :=
  ⟨Order32.squares.state, order32⟩

end QuantumLatin
