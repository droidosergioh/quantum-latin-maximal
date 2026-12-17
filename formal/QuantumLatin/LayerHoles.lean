module

public import QuantumLatin.LayerFull
public import QuantumLatin.LayerSum
public import QuantumLatin.HoleTransport

/-!
# Layers with a nonempty middle hole

Split the row, column and output alphabets according to the middle
index. An entry uses only the block named by its middle classical
symbol. Thus the support tests for incomplete arrays follow directly
from the incomplete classical pair.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

namespace Layers

variable {B E : Type} {u k : ℕ} {S : E → Prop}

lemma single_extra {Z : B ⊕ E} (h : Sum.elim (fun _ => False) S Z) :
    Hole.Extra Z := by
  cases Z
  · exact h.elim
  · trivial

def holeMiddle (V : IncompleteLatin (Fin 2) B E) (S : E → Prop) :
    Middle (B ⊕ E) Hole.Present (Sum.elim (fun _ => False) S) where
  sym := V.sym
  row := V.row
  col := V.col
  pair i x y hx hy := V.pair i i.rev x y hx hy (rev_ne i)
  unique i x hx h g := rev_ne i (V.unique i i.rev x hx (single_extra h) (single_extra g))

/-- Moving the block choice to the middle coordinate. -/
def splitGrid : Grid u B k ⊕ Grid u E k ≃ Grid u (B ⊕ E) k where
  toFun
    | .inl (a,b,t) => (a,.inl b,t)
    | .inr (a,e,t) => (a,.inr e,t)
  invFun
    | (a,.inl b,t) => .inl (a,b,t)
    | (a,.inr e,t) => .inr (a,e,t)
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a,(b|e),t⟩ <;> rfl

lemma extra_split (a : Grid u B k ⊕ Grid u E k) :
    Hole.Extra (splitGrid a).2.1 ↔ Hole.Extra a := by cases a <;> rfl

abbrev Address (u : ℕ) (B E : Type) (k : ℕ) := Hole.Cell (Grid u B k) (Grid u E k)

def liftCell (x : Address u B E k) : Site u (B ⊕ E) k := (splitGrid x.1,splitGrid x.2)

lemma lift_injective : Function.Injective (liftCell (u := u) (B := B) (E := E) (k := k)) :=
  (splitGrid.prodCongr splitGrid).injective

lemma filled {x : Address u B E k} (h : Hole.Present x) : Hole.Present (mid (liftCell x)) :=
  fun e => h ⟨(extra_split x.1).mp e.1,(extra_split x.2).mp e.2⟩

variable [NeZero u] [NeZero k] [Fintype B] [Fintype E] [Nonempty B]
  {L : Last k} (U : Latin (Fin 2) (ZMod u)) (V : IncompleteLatin (Fin 2) B E)
  (P : Packet u B L (fun _ => False)) (Q : Packet u E L S)

lemma uses_extra (i : Fin 2) (x : Address u B E k) (t : Grid u E k)
    (h : entry U (holeMiddle V S) (P.join Q) i (liftCell x) (splitGrid (.inr t)) ≠ 0) :
    Hole.Extra (V.sym i (mid (liftCell x))) := by
  apply of_not_not
  intro hn
  apply h
  have he : (P.join Q).vec i (V.sym i (mid (liftCell x)))
      (U.sym i.rev (first (liftCell x))) (last (liftCell x)) (.inr t.2.1,t.2.2) = 0 := by
    cases e : V.sym i (mid (liftCell x))
    · rfl
    · exact (hn (by rw [e]; trivial)).elim
  exact (congrArg (fun z => carrier (U.sym i (first (liftCell x)))
    (V.sym i.rev (mid (liftCell x))) t.1 * z) he).trans (mul_zero _)

/-- Construct an incomplete quantum pair from two packets. Only the
extra packet may have exceptional symbols. -/
def incomplete (hu : 3 ≤ u) : Incomplete (Fin 2) (Grid u B k) (Grid u E k) where
  vec i x t := entry U (holeMiddle V S) (P.join Q) i (liftCell x) (splitGrid t)
  unit i x _ := (bracket_relabel splitGrid _ _).trans (entry_unit _ _ _ i (liftCell x))
  ray i x y c hx hy h := by
    apply lift_injective
    apply entry_ray U (holeMiddle V S) (P.join Q) hu i _ _ c (filled hx) (filled hy)
    intro a
    obtain ⟨b,rfl⟩ := splitGrid.surjective a
    exact h b
  row i x y hx hy e h := by
    rw [bracket_relabel] at h
    exact lift_injective (entry_row (filled hx) (filled hy) (congrArg splitGrid e) h)
  col i x y hx hy e h := by
    rw [bracket_relabel] at h
    exact lift_injective (entry_col (filled hx) (filled hy) (congrArg splitGrid e) h)
  pair i j x y hx hy e h g := by
    rw [bracket_relabel] at h g
    exact lift_injective (entry_pair (filled hx) (filled hy) e h g)
  nz i x _ h := by
    rw [grid_card] at h
    have := Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_right h)
    omega
  hit i x hx e h := by
    obtain ⟨hr,hc⟩ := V.hit i _ (filled hx) (uses_extra U V P Q i x e h)
    exact ⟨mt (extra_split x.1).mpr hr, mt (extra_split x.2).mpr hc⟩
  unique i j x hx e f h g :=
    V.unique i j _ (filled hx) (uses_extra U V P Q i x e h) (uses_extra U V P Q j x f g)

lemma ordinary_size {u v k : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : 3 ≤ k) :
    2 ≤ u * v * k :=
  ((show 2 ≤ u by omega).trans (Nat.le_mul_of_pos_right _ (show 0 < v by omega))).trans
    (Nat.le_mul_of_pos_right _ (show 0 < k by omega))

/-- An arbitrary valid packet on the right summand suffices. -/
theorem of_packet {v s : ℕ} [NeZero v] [NeZero s]
    (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : 3 ≤ k)
    (a : C (Fin 2) u) (b : IC (Fin 2) v s)
    (L : Last k) {single : ZMod s → Prop} (R : Packet u (ZMod s) L single) :
    I (Fin 2) (u * v * k) (u * s * k) :=
  (incomplete (a.on (ZMod.card u)) (b.on (ZMod.card v) (ZMod.card s))
    (regular u v L hv hk) R hu).certify (ordinary_size hu hv hk)
      (by rw [grid_card, ZMod.card]) (by rw [grid_card, ZMod.card])

end Layers

/-- Lemma (layers) when both middle blocks have size at least two. -/
theorem layers_large {u v s k : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) (hs : 2 ≤ s) (hk : 5 ≤ k)
    (U : C (Fin 2) u) (V : IC (Fin 2) v s) (K : C (Fin 4) k) :
    I (Fin 2) (u * v * k) (u * s * k) := by
  let : NeZero u := NeZero.of_gt (show 2 < u from hu)
  let : NeZero v := NeZero.of_gt (show 1 < v from hv)
  let : NeZero s := NeZero.of_gt (show 1 < s from hs)
  let : NeZero k := NeZero.of_gt (show 4 < k from hk)
  exact Layers.of_packet hu hv (by omega : 3 ≤ k) U V (Layers.lastSquares K)
    (Layers.regular u s _ hs (by omega))

end QuantumLatin
