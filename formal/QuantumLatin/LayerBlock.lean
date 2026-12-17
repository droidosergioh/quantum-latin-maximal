module

public import QuantumLatin.LayerFourier

/-!
# The middle and last factors of a layer

A packet records only the overlap tests needed by the two outputs.
On a block of size at least two the exception in the switch test is
impossible. The extra clause allows the same argument to be used on
a singleton block after changing its last factor.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers
open ThreeFactors Finset

abbrev Last (k : ℕ) := Latin (Fin 2 × Bool) (ZMod k)
abbrev Point (k : ℕ) := ZMod k × ZMod k

variable {u v k : ℕ}

/-- The two last symbols of output `i` both change. -/
def Miss (L : Last k) (i : Fin 2) (x y : Point k) : Prop :=
  ∀ d : Bool, L.sym (i,d) x ≠ L.sym (i,d) y

lemma rev_ne (i : Fin 2) : i ≠ i.rev := (by decide : ∀ j : Fin 2, j ≠ j.rev) i

lemma other {i j : Fin 2} (h : i ≠ j) : j = i.rev :=
  (by decide : ∀ a b : Fin 2, a ≠ b → b = a.rev) i j h

lemma miss_pair (L : Last k) (i : Fin 2) {x y : Point k} (h : x ≠ y) :
    Miss L i x y ∨ Miss L i.rev x y := by
  by_cases hm : Miss L i x y
  · exact Or.inl hm
  unfold Miss at hm
  push Not at hm
  obtain ⟨b,hb⟩ := hm
  exact Or.inr fun c hc => h (L.pair (i,b) (i.rev,c) _ _
    (fun e => rev_ne i (congrArg Prod.fst e)) hb hc)

variable [NeZero k]

/-- The factor indexed by the middle symbol, the opposite first
symbol and the last cell. The predicate `single` marks symbols in
a singleton block, if there is one. -/
structure Packet (u : ℕ) (B : Type) [Fintype B] (L : Last k) (single : B → Prop) where
  vec : Fin 2 → B → ZMod u → Point k → B × ZMod k → ℂ
  unit : ∀ i Z Y x, bracket (vec i Z Y x) (vec i Z Y x) = 1
  ray : ∀ i {Z Z' Y Y' x y} (c : ℂ), (∀ t, vec i Z Y x t = c * vec i Z' Y' y t) →
    Z = Z' ∧ Y = Y' ∧ x = y
  middle : ∀ i {Z Z' Y Y' x y}, bracket (vec i Z Y x) (vec i Z' Y' y) ≠ 0 →
    x = y ∨ Miss L i x y → Z = Z'
  switch : ∀ i {Z Z' Y Y' x y}, bracket (vec i Z Y x) (vec i Z' Y' y) ≠ 0 →
    Miss L i x y → Y = Y' → single Z ∧ Miss L i.rev x y ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2

section Regular

variable [NeZero u] [NeZero v]
  (L : Last k) (i : Fin 2)

/-- The unnormalized vector on a single block of the middle alphabet. -/
def strip (Z : ZMod v) (Y : ZMod u) (x : Point k) (a : ZMod v × ZMod k) : ℂ :=
  ZMod.stdAddChar (a.1 * Z) *
    pulse Y (fun t => t * L.sym (i,decide (a.1 ≠ 0)) x) a.2

/-- If the two choices of classical symbol have the same score, summing
over the block coordinate is a single Fourier orthogonality test. -/
lemma strip_dot (Z Z' : ZMod v) (Y Y' : ZMod u) (x y : Point k)
    (D : ℂ) (hD : ∀ d, score L i x y d = D) :
    bracket (strip L i Z Y x) (strip L i Z' Y' y) =
      (if Z = Z' then (v : ℂ) else 0) *
        (star (ZMod.stdAddChar Y) * ZMod.stdAddChar Y' - 1 + D) := by
  rw [bracket, Fintype.sum_prod_type, ← fourier, sum_mul]
  apply sum_congr rfl
  intro b _
  let f (z : Point k) (t : ZMod k) := t * L.sym (i,decide (b ≠ 0)) z
  have he : bracket (pulse Y (f x)) (pulse Y' (f y)) =
      star (ZMod.stdAddChar Y) * ZMod.stdAddChar Y' - 1 + D := by
    rw [pulse_dot Y Y' (show f x 0 = 0 by simp [f]) (show f y 0 = 0 by simp [f])]
    unfold f
    rw [fourier]
    exact congrArg (_ + ·) (hD (decide (b ≠ 0)))
  rw [← he, bracket, mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [strip, f, star_mul]
  ring

def block (Z : ZMod v) (Y : ZMod u) (x : Point k) : ZMod v × ZMod k → ℂ :=
  scale (v * k) • strip L i Z Y x

lemma block_unit (Z : ZMod v) (Y : ZMod u) (x : Point k) :
    bracket (block L i Z Y x) (block L i Z Y x) = 1 := by
  rw [block, bracket_smul_left, bracket_smul_right,
    strip_dot L i Z Z Y Y x x k (by simp [score]), ite_eq_left rfl,
    char_unit, sub_self, zero_add, ← Nat.cast_mul, scale_unit]

variable {L i} {Z Z' : ZMod v} {Y Y' : ZMod u} {x y : Point k}

lemma block_test (h : bracket (block L i Z Y x) (block L i Z' Y' y) ≠ 0)
    {D : ℂ} (hD : ∀ d, score L i x y d = D) :
    Z = Z' ∧ star (ZMod.stdAddChar Y) * ZMod.stdAddChar Y' - 1 + D ≠ 0 := by
  rw [block, block, bracket_smul_left, bracket_smul_right,
    strip_dot L i Z Z' Y Y' x y D hD] at h
  have he := right_ne_zero_of_mul (right_ne_zero_of_mul h)
  refine ⟨?_,right_ne_zero_of_mul he⟩
  by_contra hn
  simp [hn] at he

lemma block_miss (h : bracket (block L i Z Y x) (block L i Z' Y' y) ≠ 0)
    (hm : Miss L i x y) : Z = Z' ∧ Y ≠ Y' := by
  obtain ⟨hz,hn⟩ := block_test h (D := 0) (fun d => ite_eq_right (hm d))
  refine ⟨hz,fun e => hn ?_⟩
  rw [e, char_unit, sub_self, add_zero]

lemma block_ray (hv : 2 ≤ v) (hk : 3 ≤ k) (c : ℂ)
    (h : ∀ t, block L i Z Y x t = c * block L i Z' Y' y t) :
    Z = Z' ∧ Y = Y' ∧ x = y := by
  let : Fact (1 < v) := ⟨hv⟩
  let : Fact (1 < k) := ⟨by omega⟩
  have eq (b : ZMod v) (t : ZMod k) :
      strip L i Z Y x (b,t) = c * strip L i Z' Y' y (b,t) := by
    apply mul_left_cancel₀ (scale_ne (v * k))
    rw [mul_left_comm _ c]
    exact h (b,t)
  obtain ⟨h₀,hc⟩ := read_frequency hk (x := L.sym (i,false) x) (y := L.sym (i,false) y)
    (c := c) (fun t ht => by simpa [strip, pulse, ht] using eq 0 t)
  subst c
  have hy : Y = Y' := ZMod.injective_stdAddChar (by simpa [strip, pulse] using eq 0 0)
  subst Y'
  have hz : Z = Z' := ZMod.injective_stdAddChar (by
    simpa [strip, pulse, char_ne_zero] using eq 1 0)
  subst Z'
  have h₁ : L.sym (i,true) x = L.sym (i,true) y := ZMod.injective_stdAddChar (by
    simpa [strip, pulse, char_ne_zero] using eq 1 1)
  exact ⟨rfl,rfl,L.pair (i,false) (i,true) _ _ (by simp) h₀ h₁⟩

/-- A block of any size at least two, with no exceptional symbols. -/
def regular (u v : ℕ) [NeZero u] [NeZero v] (L : Last k) (hv : 2 ≤ v) (hk : 3 ≤ k) :
    Packet u (ZMod v) L (fun _ => False) where
  vec := block L
  unit := block_unit L
  ray _ _ _ _ _ _ _ := block_ray hv hk
  middle i _ _ _ _ x y h e := by
    rcases e with rfl | hm
    · exact (block_test h (D := k) (by simp [score])).1
    exact (block_miss h hm).1
  switch _ _ _ _ _ _ _ h hm he := ((block_miss h hm).2 he).elim

end Regular
end QuantumLatin.Layers
