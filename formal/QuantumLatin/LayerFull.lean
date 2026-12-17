module

public import QuantumLatin.LayerGrid

/-!
# Layers with no hole

Two classical squares on each of the first two factors and four on
the last give a pair of maximal quantum squares on the product.
This file depends only on the released cycle construction and the
small group of layer modules, independently of any hole interface.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

namespace Layers

variable {u v k : ℕ} [NeZero u] [NeZero v] [NeZero k]

/-- Group the four classical outputs into two pairs, one per output. -/
def lastSquares (K : C (Fin 4) k) : Last k :=
  let e : Fin 2 × Bool ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let L := K.on (ZMod.card k)
  { sym := fun i => L.sym (e i)
    row := fun i => L.row (e i)
    col := fun i => L.col (e i)
    pair := fun i j x y h => L.pair (e i) (e j) x y (e.injective.ne h) }

def fullMiddle {B : Type} (V : Latin (Fin 2) B) :
    Middle B (fun _ => True) (fun _ => False) where
  sym := V.sym
  row i x y _ _ := V.row i x y
  col i x y _ _ := V.col i x y
  pair i x y _ _ := V.pair i i.rev x y (rev_ne i)
  unique _ _ _ h := h.elim

/-- A concrete coordinate witness on the three product alphabets. -/
def full (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : 3 ≤ k)
    (U : Latin (Fin 2) (ZMod u)) (V : Latin (Fin 2) (ZMod v)) (L : Last k) :
    Maximal (Fin 2) (Grid u (ZMod v) k) :=
  let W := fullMiddle V
  let P := regular u v L hv hk
  { vec := entry U W P
    unit := entry_unit U W P
    ray := fun i x y z => entry_ray U W P hu i x y z trivial trivial
    row := fun _ _ _ e h => entry_row trivial trivial e h
    col := fun _ _ _ e h => entry_col trivial trivial e h
    pair := fun _ _ _ _ e h g => entry_pair trivial trivial e h g }

lemma grid_card {B : Type} [Fintype B] :
    Fintype.card (Grid u B k) = u * Fintype.card B * k := by
  simp [Grid, Fintype.card_prod, ZMod.card, Nat.mul_assoc]

end Layers

/-- Lemma (layers), full case. The middle order only needs to be at least
two when the classical pair is supplied. -/
theorem layers_full {u v k : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : 5 ≤ k)
    (U : C (Fin 2) u) (V : C (Fin 2) v) (K : C (Fin 4) k) :
    M (Fin 2) (u * v * k) := by
  let : NeZero u := NeZero.of_gt (show 2 < u from hu)
  let : NeZero v := NeZero.of_gt (show 1 < v from hv)
  let : NeZero k := NeZero.of_gt (show 4 < k from hk)
  exact (Layers.full hu hv (by omega : 3 ≤ k) (U.on (ZMod.card u))
    (V.on (ZMod.card v)) (Layers.lastSquares K)).certify (by rw [Layers.grid_card, ZMod.card])

end QuantumLatin
