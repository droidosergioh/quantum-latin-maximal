module

public import QuantumLatin.LayerBlock

/-!
# Orthogonality on the three-factor grid

The middle squares need the Latin and pair tests only at filled cells.
An exceptional symbol can occur in at most one output of a filled cell.
The full case uses all cells and has no exceptional symbols.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Layers

section Tensor

variable {A B : Type} [Fintype A] [Fintype B]

def tensor (f : A → ℂ) (g : B → ℂ) (t : A × B) : ℂ := f t.1 * g t.2

lemma tensor_dot (f f' : A → ℂ) (g g' : B → ℂ) :
    bracket (tensor f g) (tensor f' g') = bracket f f' * bracket g g' := by
  rw [bracket, bracket, bracket, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [tensor, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- Slicing a nonzero proportional tensor at nonzero coordinates
recovers a proportionality for each factor. -/
lemma tensor_ray {f f' : A → ℂ} {g g' : B → ℂ}
    (hf : bracket f f = 1) (hg : bracket g g = 1) (c : ℂ)
    (h : ∀ t, tensor f g t = c * tensor f' g' t) :
    (∃ d : ℂ, ∀ a, f a = d * f' a) ∧ (∃ e : ℂ, ∀ b, g b = e * g' b) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp
    (show f ≠ 0 from fun e => zero_ne_one ((bracket_self.mpr e).symm.trans hf))
  obtain ⟨b,hb⟩ := Function.ne_iff.mp
    (show g ≠ 0 from fun e => zero_ne_one ((bracket_self.mpr e).symm.trans hg))
  change f a ≠ 0 at ha
  change g b ≠ 0 at hb
  refine ⟨⟨c * g' b / g b, fun x => ?_⟩, ⟨c * f' a / f a, fun y => ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hb]
    exact (h (x,b)).trans (by dsimp [tensor]; ring)
  · rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, mul_assoc]
    exact h (a,y)

end Tensor

/-- The properties of the middle classical symbols used on the grid. -/
structure Middle (B : Type) (present : B × B → Prop) (single : B → Prop) where
  sym : Fin 2 → B × B → B
  row : ∀ i x y, present x → present y → x.1 = y.1 → sym i x = sym i y → x = y
  col : ∀ i x y, present x → present y → x.2 = y.2 → sym i x = sym i y → x = y
  pair : ∀ i x y, present x → present y →
    sym i x = sym i y → sym i.rev x = sym i.rev y → x = y
  unique : ∀ i x, present x → single (sym i x) → ¬single (sym i.rev x)

abbrev Grid (u : ℕ) (B : Type) (k : ℕ) := ZMod u × B × ZMod k
abbrev Site (u : ℕ) (B : Type) (k : ℕ) := Grid u B k × Grid u B k

variable {u k : ℕ} {B : Type}

def first (x : Site u B k) : Point u := (x.1.1,x.2.1)
def mid (x : Site u B k) : B × B := (x.1.2.1,x.2.2.1)
def last (x : Site u B k) : Point k := (x.1.2.2,x.2.2.2)

lemma site_ext {x y : Site u B k} (a : first x = first y)
    (b : mid x = mid y) (c : last x = last y) : x = y :=
  Prod.ext (Prod.ext (Prod.mk.inj a).1 (Prod.ext (Prod.mk.inj b).1 (Prod.mk.inj c).1))
    (Prod.ext (Prod.mk.inj a).2 (Prod.ext (Prod.mk.inj b).2 (Prod.mk.inj c).2))

variable [NeZero u] [NeZero k] [Fintype B] [Nonempty B]
  {present : B × B → Prop} {single : B → Prop} {L : Last k}
  (U : Latin (Fin 2) (ZMod u)) (V : Middle B present single) (P : Packet u B L single)

/-- In each output, the first Fourier vector stores the opposite
middle symbol. The remaining coordinates store the opposite first symbol. -/
def entry (i : Fin 2) (x : Site u B k) : Grid u B k → ℂ :=
  tensor (carrier (U.sym i (first x)) (V.sym i.rev (mid x)))
    (P.vec i (V.sym i (mid x)) (U.sym i.rev (first x)) (last x))

lemma entry_unit (i : Fin 2) (x : Site u B k) :
    bracket (entry U V P i x) (entry U V P i x) = 1 := by
  rw [entry, tensor_dot, carrier_unit, P.unit, mul_one]

lemma entry_ray (hu : 3 ≤ u) (i : Fin 2) (x y : Site u B k) (c : ℂ)
    (hx : present (mid x)) (hy : present (mid y))
    (h : ∀ t, entry U V P i x t = c * entry U V P i y t) : x = y := by
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := tensor_ray (carrier_unit _ _) (P.unit _ _ _ _) c h
  obtain ⟨hX,hW⟩ := carrier_ray hu d hd
  obtain ⟨hZ,hY,hl⟩ := P.ray i e he
  exact site_ext (U.pair i i.rev _ _ (rev_ne i) hX hY) (V.pair i _ _ hx hy hZ hW) hl

variable {U V P} {i : Fin 2} {x y : Site u B k}

lemma active (h : bracket (entry U V P i x) (entry U V P i y) ≠ 0) :
    (V.sym i.rev (mid x) = V.sym i.rev (mid y) → U.sym i (first x) = U.sym i (first y)) ∧
    bracket (P.vec i (V.sym i (mid x)) (U.sym i.rev (first x)) (last x))
      (P.vec i (V.sym i (mid y)) (U.sym i.rev (first y)) (last y)) ≠ 0 := by
  rw [entry, entry, tensor_dot] at h
  exact ⟨carrier_forces (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

private lemma on_line (h : bracket (entry U V P i x) (entry U V P i y) ≠ 0)
    (a : U.sym i (first x) = U.sym i (first y) → first x = first y)
    (b : V.sym i (mid x) = V.sym i (mid y) → mid x = mid y)
    (c : (last x).1 = (last y).1 ∨ (last x).2 = (last y).2) : x = y := by
  obtain ⟨ha,hp⟩ := active h
  have ht : last x = last y ∨ Miss L i (last x) (last y) := by
    by_cases he : last x = last y
    · exact Or.inl he
    right
    intro d hd
    exact he (c.elim (fun hr => L.row (i,d) _ _ hr hd) (fun hc => L.col (i,d) _ _ hc hd))
  have hm := b (P.middle i hp ht)
  have hf := a (ha (congrArg (V.sym i.rev) hm))
  apply site_ext hf hm
  rcases ht with e|miss
  · exact e
  obtain ⟨_,_,hr,hc⟩ := P.switch i hp miss (congrArg (U.sym i.rev) hf)
  exact (c.elim hr hc).elim

lemma entry_row (hx : present (mid x)) (hy : present (mid y)) (e : x.1 = y.1)
    (h : bracket (entry U V P i x) (entry U V P i y) ≠ 0) : x = y :=
  on_line h (U.row i _ _ (congrArg (fun a : Grid u B k => a.1) e))
    (V.row i _ _ hx hy (congrArg (fun a : Grid u B k => a.2.1) e))
    (Or.inl (congrArg (fun a : Grid u B k => a.2.2) e))

lemma entry_col (hx : present (mid x)) (hy : present (mid y)) (e : x.2 = y.2)
    (h : bracket (entry U V P i x) (entry U V P i y) ≠ 0) : x = y :=
  on_line h (U.col i _ _ (congrArg (fun a : Grid u B k => a.1) e))
    (V.col i _ _ hx hy (congrArg (fun a : Grid u B k => a.2.1) e))
    (Or.inr (congrArg (fun a : Grid u B k => a.2.2) e))

/-- If both last symbols change in one output then nonzero overlaps
would force exceptional symbols in both middle squares. -/
private lemma impossible_miss (hx : present (mid x))
    (hi : bracket (entry U V P i x) (entry U V P i y) ≠ 0)
    (hj : bracket (entry U V P i.rev x) (entry U V P i.rev y) ≠ 0)
    (hm : Miss L i (last x) (last y)) : False := by
  obtain ⟨ha,hp⟩ := active hi
  obtain ⟨hb,hq⟩ := active hj
  rw [Fin.rev_rev] at hb hq
  have hZ := P.middle i hp (Or.inr hm)
  obtain ⟨hs,hm',_⟩ := P.switch i hp hm (hb hZ)
  have hW := P.middle i.rev hq (Or.inr hm')
  exact V.unique i _ hx hs (P.switch i.rev hq hm' (ha hW)).1

lemma entry_pair {j : Fin 2} (hx : present (mid x)) (hy : present (mid y)) (hij : i ≠ j)
    (hi : bracket (entry U V P i x) (entry U V P i y) ≠ 0)
    (hj : bracket (entry U V P j x) (entry U V P j y) ≠ 0) : x = y := by
  obtain rfl := other hij
  have hl : last x = last y := by
    by_contra hn
    rcases miss_pair L i hn with h | h
    · exact impossible_miss hx hi hj h
    exact impossible_miss hx hj (by rwa [Fin.rev_rev]) h
  obtain ⟨ha,hp⟩ := active hi
  obtain ⟨hb,hq⟩ := active hj
  rw [Fin.rev_rev] at hb
  have hZ := P.middle i hp (Or.inl hl)
  have hW := P.middle i.rev hq (Or.inl hl)
  exact site_ext (U.pair _ _ _ _ (rev_ne i) (ha hW) (hb hZ))
    (V.pair i _ _ hx hy hZ hW) hl

end QuantumLatin.Layers
