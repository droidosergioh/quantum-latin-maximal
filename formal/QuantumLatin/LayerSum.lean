module

public import QuantumLatin.LayerBlock

/-!
# Orthogonal blocks for the middle alphabet

The middle symbol selects the block. The two packets use the same
classical squares in the last factor. Their block sizes and their
formulas inside each block may be different.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers.Packet

variable {B E : Type} [Fintype B] [Fintype E] {u k : ℕ} [NeZero k]
  {L : Last k} {S : E → Prop}
  (P : Packet u B L (fun _ => False)) (Q : Packet u E L S)

def padded (i : Fin 2) (Z : B ⊕ E) (Y : ZMod u) (x : Point k)
    (t : (B ⊕ E) × ZMod k) : ℂ :=
  match Z, t.1 with
  | .inl b, .inl a => P.vec i b Y x (a,t.2)
  | .inr e, .inr d => Q.vec i e Y x (d,t.2)
  | _, _ => 0

lemma padded_dot (i : Fin 2) (Z Z' : B ⊕ E) (Y Y' : ZMod u) (x y : Point k) :
    bracket (padded P Q i Z Y x) (padded P Q i Z' Y' y) =
      match Z, Z' with
      | .inl b, .inl a => bracket (P.vec i b Y x) (P.vec i a Y' y)
      | .inr e, .inr d => bracket (Q.vec i e Y x) (Q.vec i d Y' y)
      | _, _ => 0 := by
  cases Z <;> cases Z' <;>
    simp [bracket, Fintype.sum_prod_type, Fintype.sum_sum_type, padded]

lemma padded_unit (i : Fin 2) (Z : B ⊕ E) (Y : ZMod u) (x : Point k) :
    bracket (padded P Q i Z Y x) (padded P Q i Z Y x) = 1 := by
  rw [padded_dot]
  cases Z
  · exact P.unit _ _ _ _
  · exact Q.unit _ _ _ _

lemma padded_ray (i : Fin 2) {Z Z' : B ⊕ E} {Y Y' : ZMod u} {x y : Point k} (c : ℂ)
    (h : ∀ t, padded P Q i Z Y x t = c * padded P Q i Z' Y' y t) :
    Z = Z' ∧ Y = Y' ∧ x = y := by
  have hn : bracket (padded P Q i Z Y x) (padded P Q i Z' Y' y) ≠ 0 := by
    intro he
    have H := bracket_smul_right (padded P Q i Z Y x) (padded P Q i Z' Y' y) c
    rw [← show padded P Q i Z Y x = c • padded P Q i Z' Y' y from funext h,
      padded_unit, he, mul_zero] at H
    exact one_ne_zero H
  rw [padded_dot] at hn
  cases Z <;> cases Z'
  · obtain ⟨hb,r⟩ := P.ray i c
      (fun t => h (.inl t.1,t.2))
    exact ⟨congrArg Sum.inl hb,r⟩
  · exact (hn rfl).elim
  · exact (hn rfl).elim
  · obtain ⟨he,r⟩ := Q.ray i c
      (fun t => h (.inr t.1,t.2))
    exact ⟨congrArg Sum.inr he,r⟩

/-- An orthogonal sum with a regular ordinary block. -/
def join : Packet u (B ⊕ E) L (Sum.elim (fun _ => False) S) where
  vec := padded P Q
  unit := padded_unit P Q
  ray _ _ _ _ _ _ _ := padded_ray P Q _
  middle i Z Z' _ _ _ _ h e := by
    rw [padded_dot] at h
    cases Z <;> cases Z'
    · exact congrArg Sum.inl (P.middle i h e)
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact congrArg Sum.inr (Q.middle i h e)
  switch i Z Z' _ _ _ _ h hm he := by
    rw [padded_dot] at h
    cases Z <;> cases Z'
    · exact P.switch i h hm he
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact Q.switch i h hm he

end QuantumLatin.Layers.Packet
