module

public import QuantumLatin.SwitchCompanion
public import QuantumLatin.SwitchWave
public import QuantumLatin.LayerGrid

/-!
# An asymmetric switch with classical companions

The first output is a tensor of quantum entries. The second is the
switched wave. A common line or a nonzero first inner product ensures
that the classical symbols detect changes of their local cells.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

namespace Switch
open Layers

abbrev Grid (a b : ℕ) := ZMod a × ZMod b
abbrev Site (a b : ℕ) := Grid a b × Grid a b

variable {a b : ℕ}

def left (x : Site a b) : Cell a := (x.1.1,x.2.1)
def right (x : Site a b) : Cell b := (x.1.2,x.2.2)

lemma site_eq {x y : Site a b} (h : left x = left y ∧ right x = right y) : x = y :=
  Prod.ext (Prod.ext (Prod.mk.inj h.1).1 (Prod.mk.inj h.2).1)
    (Prod.ext (Prod.mk.inj h.1).2 (Prod.mk.inj h.2).2)

variable [NeZero a] [NeZero b]
  (V : CompanionSquare (Fin 1) (ZMod a)) (W : CompanionSquare (Fin 2) (ZMod b))

def direct (x : Site a b) : Grid a b → ℂ :=
  tensor (V.quantum.vec () (left x)) (W.quantum.vec () (right x))

def switched (x : Site a b) : Grid a b → ℂ :=
  wave (V.mates.sym 0) W.mates (left x) (right x)

lemma direct_unit (x : Site a b) : bracket (direct V W x) (direct V W x) = 1 := by
  rw [direct, tensor_dot, V.quantum.unit, W.quantum.unit, mul_one]

lemma direct_ray (x y : Site a b) (c : ℂ)
    (h : ∀ t, direct V W x t = c * direct V W y t) : x = y := by
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := tensor_ray (V.quantum.unit _ _) (W.quantum.unit _ _) c h
  exact site_eq ⟨V.quantum.ray () _ _ d hd,W.quantum.ray () _ _ e he⟩

lemma components {x y : Site a b} (h : bracket (direct V W x) (direct V W y) ≠ 0) :
    bracket (V.quantum.vec () (left x)) (V.quantum.vec () (left y)) ≠ 0 ∧
    bracket (W.quantum.vec () (right x)) (W.quantum.vec () (right y)) ≠ 0 := by
  rw [direct, direct, tensor_dot] at h
  exact mul_ne_zero_iff.mp h

lemma product_test (x y : Site a b) (h : bracket (direct V W x) (direct V W y) ≠ 0)
    (g : bracket (switched V W x) (switched V W y) ≠ 0) : x = y := by
  obtain ⟨hv,hw⟩ := components V W h
  exact site_eq (wave_detect (V.mates.sym 0) W.mates
    (fun e => V.orth 0 _ _ e hv) (fun i e => W.orth i _ _ e hw) g)

def entry (i : Fin 2) : Site a b → Grid a b → ℂ :=
  if i = 0 then direct V W else switched V W

lemma row_test (i : Fin 2) (x y : Site a b) (e : x.1 = y.1)
    (h : bracket (entry V W i x) (entry V W i y) ≠ 0) : x = y := by
  have hp : (left x).1 = (left y).1 := congrArg (fun z : Grid a b => z.1) e
  have hq : (right x).1 = (right y).1 := congrArg (fun z : Grid a b => z.2) e
  unfold entry at h
  split at h
  · obtain ⟨hv,hw⟩ := components V W h
    exact site_eq ⟨V.quantum.row () _ _ hp hv,W.quantum.row () _ _ hq hw⟩
  exact site_eq (wave_detect (V.mates.sym 0) W.mates
    (V.mates.row 0 _ _ hp) (fun i => W.mates.row i _ _ hq) h)

lemma col_test (i : Fin 2) (x y : Site a b) (e : x.2 = y.2)
    (h : bracket (entry V W i x) (entry V W i y) ≠ 0) : x = y := by
  have hp : (left x).2 = (left y).2 := congrArg (fun z : Grid a b => z.1) e
  have hq : (right x).2 = (right y).2 := congrArg (fun z : Grid a b => z.2) e
  unfold entry at h
  split at h
  · obtain ⟨hv,hw⟩ := components V W h
    exact site_eq ⟨V.quantum.col () _ _ hp hv,W.quantum.col () _ _ hq hw⟩
  exact site_eq (wave_detect (V.mates.sym 0) W.mates
    (V.mates.col 0 _ _ hp) (fun i => W.mates.col i _ _ hq) h)

/-- The product array with the two outputs in the order of the manuscript. -/
def construct (ha : 2 ≤ a) (hb : 3 ≤ b) : Maximal (Fin 2) (Grid a b) where
  vec := entry V W
  unit i x := by
    unfold entry
    split
    · exact direct_unit V W x
    exact wave_unit _ _ _ _
  ray i x y c h := by
    unfold entry at h
    split at h
    · exact direct_ray V W x y c h
    exact site_eq (wave_ray (V.mates.sym 0) W.mates ha hb c h)
  row := row_test V W
  col := col_test V W
  pair i j x y h e f := by
    have H : ∀ l m : Fin 2, l ≠ m → (l = 0 ∧ m = 1) ∨ (l = 1 ∧ m = 0) := by decide
    rcases H i j h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact product_test V W x y e f
    exact product_test V W x y f e

end Switch

/-- Lemma (asym-switch). One companion in the first factor and two
mutually orthogonal companions in the second suffice. -/
theorem asym_switch {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b)
    (A : HasCompanions 1 a) (B : HasCompanions 2 b) : M (Fin 2) (a * b) := by
  let : NeZero a := NeZero.of_gt (show 1 < a from ha)
  let : NeZero b := NeZero.of_gt (show 2 < b from hb)
  exact (Switch.construct (A.on (ZMod.card a)) (B.on (ZMod.card b)) ha hb).certify
    (by simp [Switch.Grid, Fintype.card_prod, ZMod.card])

end QuantumLatin
