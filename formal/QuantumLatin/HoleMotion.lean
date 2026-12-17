module

public import QuantumLatin.HoleTransport
public import QuantumLatin.Separate

/-!
# Moving both projections and embedding a local vector

An entry can have zero ordinary projection. In that case the extra
projection is nonzero and the extra space has dimension at least two.
This allows us to use the release's finite ray avoidance lemma on the
two summands independently.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole

variable {A B G : Type}

/-- Zero extension into an arbitrary coordinate group. -/
def pad (e : A ↪ G) (v : A → ℂ) : G → ℂ := Function.extend e v 0

@[simp] theorem pad_apply (e : A ↪ G) (v : A → ℂ) (a : A) : pad e v (e a) = v a :=
  e.injective.extend_apply v 0 a

theorem pad_zero (e : A ↪ G) (v : A → ℂ) {g : G} (h : g ∉ Set.range e) :
    pad e v g = 0 := Function.extend_apply' v (0 : G → ℂ) g h

theorem pad_support {e : A ↪ G} {v : A → ℂ} {g : G} (h : pad e v g ≠ 0) :
    ∃ a : A, e a = g ∧ v a ≠ 0 := by
  obtain ⟨a, rfl⟩ : g ∈ Set.range e := by
    by_contra hn
    exact h (pad_zero e v hn)
  exact ⟨a, rfl, by simpa only [pad_apply] using h⟩

theorem pad_cancel {e : A ↪ G} {v w : A → ℂ} {z : ℂ}
    (h : pad e v = z • pad e w) : ∀ a, v a = z * w a := by
  intro a
  simpa only [Pi.smul_apply, smul_eq_mul, pad_apply] using congrFun h (e a)

@[simp] theorem pad_dot [Fintype A] [Fintype G] (e : A ↪ G) (v w : A → ℂ) :
    bracket (pad e v) (pad e w) = bracket v w := by
  unfold bracket
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro g hg
    rw [pad_zero e w hg, mul_zero]
  · intro a
    rw [pad_apply, pad_apply]

theorem overlap [Fintype G] {e : A ↪ G} {f : B ↪ G} {v : A → ℂ} {w : B → ℂ}
    (h : bracket (pad e v) (pad f w) ≠ 0) :
    ∃ a b, e a = f b ∧ v a ≠ 0 ∧ w b ≠ 0 := by
  obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hv, hw⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨a, ha, h₁⟩ := pad_support (star_ne_zero.mp hv)
  obtain ⟨b, hb, h₂⟩ := pad_support hw
  exact ⟨a, b, ha.trans hb.symm, h₁, h₂⟩

variable {E : Type} [Fintype A] [Fintype E]

theorem bracket_sum (v w : A ⊕ E → ℂ) :
    bracket v w = bracket (ordinary v) (ordinary w) + bracket (extra v) (extra w) :=
  Fintype.sum_sum_type _

/-- Independent rotations preserve the two distinguished subspaces. -/
def rotate (U : Motion A) (V : Motion E) : Motion (A ⊕ E) where
  act v := Sum.elim (U.act (ordinary v)) (V.act (extra v))
  isom v w := by
    rw [bracket_sum, bracket_sum v w, ← U.isom (ordinary v) (ordinary w),
      ← V.isom (extra v) (extra w)]
    rfl
  homogeneous z v := by
    funext a
    cases a with
    | inl a => exact congrFun (U.homogeneous z (ordinary v)) a
    | inr e => exact congrFun (V.homogeneous z (extra v)) e

theorem nz_before {U : Motion E} {v : E → ℂ} {e : E} (h : U.act v e ≠ 0) :
    ∃ a, v a ≠ 0 := by
  apply Function.ne_iff.mp
  intro hv
  change v = 0 at hv
  exact h (by rw [hv, U.zero]; rfl)

end Hole

namespace Incomplete

variable {R A E J G : Type} [Fintype A] [Fintype E]

theorem ne_zero (Q : Incomplete R A E) (i : R) {x : Hole.Cell A E}
    (hx : Hole.Present x) : Q.vec i x ≠ 0 :=
  fun h => one_ne_zero ((Q.unit i x hx).symm.trans (bracket_self.mpr h))

/-- If the ordinary part vanishes, the extra part can be moved projectively. -/
theorem projection (Q : Incomplete R A E) (i : R) {x : Hole.Cell A E}
    (hx : Hole.Present x) :
    Hole.ordinary (Q.vec i x) ≠ 0 ∨ (Nontrivial E ∧ Hole.extra (Q.vec i x) ≠ 0) := by
  by_cases ho : Hole.ordinary (Q.vec i x) = 0
  · have he : Hole.extra (Q.vec i x) ≠ 0 := by
      intro h
      apply Q.ne_zero i hx
      funext a
      cases a with
      | inl a => exact congrFun ho a
      | inr e => exact congrFun h e
    obtain ⟨e, _⟩ := Function.ne_iff.mp he
    have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    have hne : Fintype.card E ≠ 1 := fun h => Q.nz i x hx h ho
    exact .inr ⟨Fintype.one_lt_card_iff_nontrivial.mp (by omega), he⟩
  · exact .inl ho

def move (Q : Incomplete R A E) (U : R → Motion A) (V : R → Motion E) :
    Incomplete R A E where
  vec i x := (Hole.rotate (U i) (V i)).act (Q.vec i x)
  unit i x hx := ((Hole.rotate (U i) (V i)).isom _ _).trans (Q.unit i x hx)
  ray i x y z hx hy h :=
    Q.ray i x y z hx hy ((Hole.rotate (U i) (V i)).cancel _ _ z h)
  row i x y hx hy e h := Q.row i x y hx hy e (by rwa [Motion.isom] at h)
  col i x y hx hy e h := Q.col i x y hx hy e (by rwa [Motion.isom] at h)
  pair i j x y hx hy e h k := by
    rw [Motion.isom] at h k
    exact Q.pair i j x y hx hy e h k
  nz i x hx h := by
    change (U i).act _ ≠ 0
    rw [← (U i).zero]
    exact (U i).injective.ne (Q.nz i x hx h)
  hit i x hx e h := by
    obtain ⟨a, ha⟩ := Hole.nz_before (U := V i) (v := Hole.extra (Q.vec i x)) (e := e) h
    exact Q.hit i x hx a ha
  unique i j x hx e f h k := by
    obtain ⟨a, ha⟩ := Hole.nz_before (U := V i) (v := Hole.extra (Q.vec i x)) (e := e) h
    obtain ⟨b, hb⟩ := Hole.nz_before (U := V j) (v := Hole.extra (Q.vec j x)) (e := f) k
    exact Q.unique i j x hx a b ha hb

private theorem optional_avoid {X : Type} [Finite X] [Finite J] (v : X → E → ℂ)
    (w : J → E → ℂ) :
    ∃ V : Motion E, ∀ x j (z : ℂ), Nontrivial E → v x ≠ 0 → V.act (v x) ≠ z • w j := by
  by_cases h : Nontrivial E
  · obtain ⟨V, hV⟩ := Motion.avoid v w
    exact ⟨V, fun x j z _ => hV x j z⟩
  · exact ⟨Motion.identity, fun _ _ _ he => (h he).elim⟩

/-- Avoid any finite list of ambient rays in each output. The embedding
and the forbidden list may depend on the output. -/
theorem avoid [Nontrivial A] [Finite J] (Q : Incomplete R A E)
    (e : R → (A ⊕ E ↪ G)) (w : R → J → G → ℂ) :
    ∃ T : Incomplete R A E, ∀ i x, Hole.Present x → ∀ j (z : ℂ),
      Hole.pad (e i) (T.vec i x) ≠ z • w i j := by
  choose U hU using fun i => Motion.avoid (fun x => Hole.ordinary (Q.vec i x))
    (fun j a => w i j (e i (.inl a)))
  choose V hV using fun i => optional_avoid (fun x => Hole.extra (Q.vec i x))
    (fun j a => w i j (e i (.inr a)))
  refine ⟨Q.move U V, ?_⟩
  intro i x hx j z h
  have hh (a) : (Q.move U V).vec i x a = z * w i j (e i a) := by
    simpa only [Hole.pad_apply, Pi.smul_apply, smul_eq_mul] using congrFun h (e i a)
  rcases Q.projection i hx with ho | ⟨ht, he⟩
  · exact hU i x j z ho (funext fun a => hh (.inl a))
  · exact hV i x j z ht he (funext fun a => hh (.inr a))

end Incomplete
end QuantumLatin
