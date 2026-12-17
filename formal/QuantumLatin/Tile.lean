module

public import QuantumLatin.Separate

/-!
# Arrays with a hole of size zero or one

Local indices of the form `some a` belong to the ordinary alphabet. The
index `none` is the potential extra position. It is active precisely in the
tiles for which the proposition `d` holds. Its corner is always omitted.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
variable {R A B : Type} [Fintype A]

def Maximal.move (Q : Maximal R A) (U : R → Motion A) : Maximal R A where
  vec i x := (U i).act (Q.vec i x)
  unit i x := ((U i).isom _ _).trans (Q.unit i x)
  ray i x y z h := Q.ray i x y z ((U i).cancel _ _ z h)
  row i x y h e := Q.row i x y h (by rwa [Motion.isom] at e)
  col i x y h e := Q.col i x y h (by rwa [Motion.isom] at e)
  pair i j x y h e f := by
    rw [Motion.isom] at e f
    exact Q.pair i j x y h e f

abbrev Cell (A : Type) := Option A × Option A

structure Present (d : Prop) (x : Cell A) : Prop where
  row : x.1 = none → d
  col : x.2 = none → d
  outside : x ≠ (none, none)

def ordinary (v : Option A → ℂ) : A → ℂ := fun a => v (some a)

theorem bracket_option (v w : Option A → ℂ) :
    bracket v w = star (v none) * w none + bracket (ordinary v) (ordinary w) :=
  Fintype.sum_option _

/-- The extra coordinate can touch at most one of the row, column and
output positions in a present cell. -/
structure Tile (R A : Type) [Fintype A] (d : Prop) where
  vec : R → Cell A → Option A → ℂ
  unit : ∀ i x, Present d x → bracket (vec i x) (vec i x) = 1
  ray : ∀ i x y (z : ℂ), Present d x → Present d y → (∀ a, vec i x a = z * vec i y a) → x = y
  row : ∀ i x y, Present d x → Present d y → x.1 = y.1 →
    bracket (vec i x) (vec i y) ≠ 0 → x = y
  col : ∀ i x y, Present d x → Present d y → x.2 = y.2 →
    bracket (vec i x) (vec i y) ≠ 0 → x = y
  pair : ∀ i j x y, Present d x → Present d y → i ≠ j →
    bracket (vec i x) (vec i y) ≠ 0 → bracket (vec j x) (vec j y) ≠ 0 → x = y
  nz : ∀ i x, Present d x → ordinary (vec i x) ≠ 0
  hit : ∀ i x, Present d x → vec i x none ≠ 0 → d ∧ x.1 ≠ none ∧ x.2 ≠ none
  unique : ∀ i j x, Present d x → vec i x none ≠ 0 → vec j x none ≠ 0 → i = j

namespace Tile

variable {d : Prop}

def pad (v : A → ℂ) : Option A → ℂ
  | none => 0
  | some a => v a

theorem pad_dot (v w : A → ℂ) : bracket (pad v) (pad w) = bracket v w := by
  rw [bracket_option]
  simp [pad]
  rfl

def readCell [Nonempty A] (x : Cell A) : A × A :=
  (x.1.getD (Classical.arbitrary A), x.2.getD (Classical.arbitrary A))

omit [Fintype A] in
theorem read_inj [Nonempty A] (h : ¬d) {x y : Cell A} (hx : Present d x)
    (hy : Present d y) (e : readCell x = readCell y) : x = y := by
  rcases x with ⟨_|a,_|b⟩ <;> rcases y with ⟨_|c,_|d'⟩
  all_goals first
    | exact (h (hx.row rfl)).elim
    | exact (h (hx.col rfl)).elim
    | exact (h (hy.row rfl)).elim
    | exact (h (hy.col rfl)).elim
    | simpa [readCell] using e

/-- Embed a full array in the ordinary positions. -/
def full [Nonempty A] (Q : Maximal R A) (h : ¬d) : Tile R A d where
  vec i x := pad (Q.vec i (readCell x))
  unit i x _ := (pad_dot _ _).trans (Q.unit i (readCell x))
  ray i _ _ z hx hy e := read_inj h hx hy (Q.ray i _ _ z (fun a => e (some a)))
  row i _ _ hx hy e f := by
    rw [pad_dot] at f
    exact read_inj h hx hy (Q.row i _ _ (congrArg (fun x => Option.getD x _) e) f)
  col i _ _ hx hy e f := by
    rw [pad_dot] at f
    exact read_inj h hx hy (Q.col i _ _ (congrArg (fun x => Option.getD x _) e) f)
  pair i j _ _ hx hy e f g := by
    rw [pad_dot] at f g
    exact read_inj h hx hy (Q.pair i j _ _ e f g)
  nz i x _ := by
    intro e
    change Q.vec i (readCell x) = 0 at e
    have := Q.unit i (readCell x)
    simp [e] at this
  hit _ _ _ e := (e rfl).elim
  unique _ _ _ _ e _ := (e rfl).elim

def axis (A : Type) : Option A → ℂ
  | none => 1
  | some _ => 0

theorem axis_dot (v : Option A → ℂ) : bracket (axis A) v = v none := by
  rw [bracket_option]
  have h : ordinary (axis A) = 0 := rfl
  rw [h, bracket_zero, add_zero]
  simp [axis]

/-- Remove the corner after rotating it to the extra axis. -/
def delete (Q : Maximal R (Option A)) (h : d) : Tile R A d := by
  let c : Cell A := (none, none)
  choose U hU using fun i => Motion.align (Q.vec i c) (axis A) (Q.unit i c) (axis_dot _)
  let T := Q.move U
  have corner (i : R) : T.vec i c = axis A := hU i
  have dot (i : R) (x : Cell A) :
      bracket (T.vec i c) (T.vec i x) = T.vec i x none := by rw [corner, axis_dot]
  refine {
    vec := T.vec
    unit := fun i x _ => T.unit i x
    ray := fun i x y z _ _ => T.ray i x y z
    row := fun i x y _ _ => T.row i x y
    col := fun i x y _ _ => T.col i x y
    pair := fun i j x y _ _ => T.pair i j x y
    nz := ?_, hit := ?_, unique := ?_ }
  · intro i x hx e
    apply hx.outside
    apply T.ray i x c (T.vec i x none)
    rw [corner]
    rintro (_|a)
    · simp [axis]
    · simpa [ordinary, axis] using congrFun e a
  · intro i x hx hn
    rw [← dot] at hn
    exact ⟨h, fun hr => hx.outside (T.row i c x hr.symm hn).symm,
      fun hc => hx.outside (T.col i c x hc.symm hn).symm⟩
  · intro i j x hx hi hj
    rw [← dot] at hi hj
    by_contra e
    exact hx.outside (T.pair i j c x e hi hj).symm

/-- Extend a unitary on the ordinary part by the identity on the extra axis. -/
def extend (U : Motion A) (v : Option A → ℂ) : Option A → ℂ
  | none => v none
  | some a => U.act (ordinary v) a

theorem extend_dot (U : Motion A) (v w : Option A → ℂ) :
    bracket (extend U v) (extend U w) = bracket v w := by
  rw [bracket_option, bracket_option v w, ← U.isom (ordinary v) (ordinary w)]
  rfl

def move (T : Tile R A d) (U : R → Motion A) : Tile R A d where
  vec i x := extend (U i) (T.vec i x)
  unit i x hx := (extend_dot _ _ _).trans (T.unit i x hx)
  ray i x y z hx hy e := by
    apply T.ray i x y z hx hy
    rintro (_|a)
    · exact e none
    · exact (U i).cancel (ordinary (T.vec i x)) (ordinary (T.vec i y)) z
        (fun a => e (some a)) a
  row i x y hx hy e f := T.row i x y hx hy e (by rwa [extend_dot] at f)
  col i x y hx hy e f := T.col i x y hx hy e (by rwa [extend_dot] at f)
  pair i j x y hx hy e f g := by
    rw [extend_dot] at f g
    exact T.pair i j x y hx hy e f g
  nz i x hx := by
    change (U i).act _ ≠ 0
    rw [← (U i).zero]
    exact (U i).injective.ne (T.nz i x hx)
  hit i x hx e := T.hit i x hx e
  unique i j x hx e f := T.unique i j x hx e f

/-- Distinguish the ordinary projections from different tiles, simultaneously
for all outputs. -/
theorem distinguish [Nontrivial A] [Finite B] {D : B → Prop} (T : ∀ b, Tile R A (D b)) :
    ∃ S : ∀ b, Tile R A (D b), ∀ b c i x y (z : ℂ), Present (D b) x →
      ordinary ((S b).vec i x) = z • ordinary ((S c).vec i y) → b = c := by
  choose U hU using fun i => Motion.separate (fun b x => ordinary ((T b).vec i x))
  exact ⟨fun b => (T b).move (fun i => U i b),
    fun b c i x y z hx e => hU i b c x y z ((T b).nz i x hx) e⟩

end Tile
end QuantumLatin
