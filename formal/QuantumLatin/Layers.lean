module

public import QuantumLatin.LayerHoles
public import QuantumLatin.LayerSingleton
public import QuantumLatin.LayerSmallFields

/-!
# The layer construction for an arbitrary middle hole

The case of a one-symbol middle hole constructs its own four classical
squares at the final order. In the zero-hole case, `layers_full` gives
the conclusion directly using the released predicate `M`.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin

/-- Lemma (layers) for one extra middle symbol. No classical input
at the last order is needed in this case. -/
theorem layers_single {u v k : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : k = 11 ∨ k = 13)
    (U : C (Fin 2) u) (V : IC (Fin 2) v 1) :
    I (Fin 2) (u * v * k) (u * k) := by
  let : NeZero u := NeZero.of_gt (show 2 < u from hu)
  let : NeZero v := NeZero.of_gt (show 1 < v from hv)
  let : NeZero k := NeZero.of_gt (show 3 < k by omega)
  obtain ⟨D⟩ := Layers.SmallFields.available hk
  simpa only [Nat.mul_one] using Layers.of_packet hu hv (by omega : 3 ≤ k)
    U V D.squares (D.packet u (by omega))

/-- Lemma (layers) in the shared incomplete-family interface.
For `s = 0` the middle hypothesis follows from `C.incomplete`. -/
theorem layers {u v s k : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) (hk : 5 ≤ k)
    (one : s = 1 → k = 11 ∨ k = 13)
    (U : C (Fin 2) u) (V : IC (Fin 2) v s) (K : C (Fin 4) k) :
    I (Fin 2) (u * v * k) (u * s * k) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Nat.mul_zero, Nat.zero_mul]
    exact (layers_full hu hv hk U V.complete K).incomplete
      (Layers.ordinary_size hu hv (by omega))
  by_cases h : s = 1
  · subst s
    rw [Nat.mul_one]
    exact layers_single hu hv (one rfl) U V
  exact layers_large hu hv (by omega) hk U V K

end QuantumLatin
