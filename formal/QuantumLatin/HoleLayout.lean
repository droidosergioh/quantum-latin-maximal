module

public import QuantumLatin.HoleSeparation
public import QuantumLatin.HoleCoordinates

/-!
# Coordinate groups for arbitrary local holes

A layout embeds the alphabet of a local array separately for each row,
column and output coordinate. In any two different coordinates the
allowed local pairs of symbols lie in disjoint sets for different blocks.
We only need to assume coverage for row-column addresses.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin.Hole

variable {B R X Y : Type} {A E : B → Type}

/-- Images of two-coordinate projections control orthogonality. -/
structure Layout (R : Type) {B : Type} (A E : B → Type) (X Y : Type) where
  place : ∀ b, Coord R → (A b ⊕ E b ↪ X ⊕ Y)
  valid : ∀ b i j, i ≠ j → ∀ u v, Present (u,v) →
    Present (place b i u, place b j v)
  disjoint : ∀ b c i j, i ≠ j → ∀ u v u' v', Present (u,v) → Present (u',v') →
    place b i u = place c i u' → place b j v = place c j v' → b = c
  cover : ∀ g : Cell X Y, Present g → ∃ b, ∃ x : Cell (A b) (E b), Present x ∧
    (place b .row x.1, place b .col x.2) = g

namespace Layout

variable [∀ b, Fintype (A b)] [∀ b, Fintype (E b)]
variable (D : Layout R A E X Y) (Q : ∀ b, Incomplete R (A b) (E b))

def write (b : B) (x : Cell (A b) (E b)) : Cell X Y :=
  (D.place b .row x.1, D.place b .col x.2)

def put (i : R) (b : B) (x : Cell (A b) (E b)) : X ⊕ Y → ℂ :=
  pad (D.place b (.out i)) ((Q b).vec i x)

variable {b c : B} {x : Cell (A b) (E b)} {y : Cell (A c) (E c)} {i j : R}

/-- The two support restrictions on a cell, expressed in terms of
allowed pairs of symbols rather than individual summands. -/
theorem line_valid (hx : Present x) {u : A b ⊕ E b} (hu : (Q b).vec i x u ≠ 0) :
    Present (x.1,u) ∧ Present (x.2,u) := by
  cases u with
  | inl a => exact ⟨present_right _ a, present_right _ a⟩
  | inr e =>
    obtain ⟨hr, hc⟩ := (Q b).hit i x hx e hu
    exact ⟨fun h => hr h.1, fun h => hc h.1⟩

theorem pair_valid (hx : Present x) (hij : i ≠ j) {u v : A b ⊕ E b}
    (hu : (Q b).vec i x u ≠ 0) (hv : (Q b).vec j x v ≠ 0) : Present (u,v) := by
  rcases u with a | e
  · exact present_left _ _
  rcases v with a | f
  · exact present_right _ _
  exact (hij ((Q b).unique i j x hx e f hu hv)).elim

theorem hit (hx : Present x) {e : Y} (h : D.put Q i b x (.inr e) ≠ 0) :
    ¬ Extra (D.write b x).1 ∧ ¬ Extra (D.write b x).2 := by
  obtain ⟨u, hu, hne⟩ := pad_support h
  obtain ⟨hr, hc⟩ := line_valid Q hx hne
  have he : Extra (D.place b (.out i) u) := hu.symm ▸ extra_inr e
  exact ⟨fun hp => D.valid b .row (.out i) (by simp) _ _ hr ⟨hp, he⟩,
    fun hp => D.valid b .col (.out i) (by simp) _ _ hc ⟨hp, he⟩⟩

theorem unique (hx : Present x) {e f : Y}
    (h : D.put Q i b x (.inr e) ≠ 0) (k : D.put Q j b x (.inr f) ≠ 0) : i = j := by
  by_contra hij
  obtain ⟨u, hu, hn⟩ := pad_support h
  obtain ⟨v, hv, hk⟩ := pad_support k
  apply D.valid b (.out i) (.out j) (by simpa) _ _ (pair_valid Q hx hij hn hk)
  exact ⟨hu.symm ▸ extra_inr e, hv.symm ▸ extra_inr f⟩

variable [Fintype X] [Fintype Y]

theorem unit (hx : Present x) (i : R) : bracket (D.put Q i b x) (D.put Q i b x) = 1 :=
  (pad_dot _ _ _).trans ((Q b).unit i x hx)

theorem same_row (hx : Present x) (hy : Present y) (hr : (D.write b x).1 = (D.write c y).1)
    (h : bracket (D.put Q i b x) (D.put Q i c y) ≠ 0) : D.write b x = D.write c y := by
  obtain ⟨u, v, huv, hu, hv⟩ := overlap h
  have hbc := D.disjoint b c .row (.out i) (by simp) x.1 u y.1 v
    (line_valid Q hx hu).1 (line_valid Q hy hv).1 hr huv
  subst c
  rw [put, put, pad_dot] at h
  exact congrArg (D.write b) ((Q b).row i x y hx hy ((D.place b .row).injective hr) h)

theorem same_col (hx : Present x) (hy : Present y) (hc : (D.write b x).2 = (D.write c y).2)
    (h : bracket (D.put Q i b x) (D.put Q i c y) ≠ 0) : D.write b x = D.write c y := by
  obtain ⟨u, v, huv, hu, hv⟩ := overlap h
  have hbc := D.disjoint b c .col (.out i) (by simp) x.2 u y.2 v
    (line_valid Q hx hu).2 (line_valid Q hy hv).2 hc huv
  subst c
  rw [put, put, pad_dot] at h
  exact congrArg (D.write b) ((Q b).col i x y hx hy ((D.place b .col).injective hc) h)

theorem same_pair (hx : Present x) (hy : Present y) (hij : i ≠ j)
    (h : bracket (D.put Q i b x) (D.put Q i c y) ≠ 0)
    (k : bracket (D.put Q j b x) (D.put Q j c y) ≠ 0) : D.write b x = D.write c y := by
  obtain ⟨u, u', hu, hu₁, hu₂⟩ := overlap h
  obtain ⟨v, v', hv, hv₁, hv₂⟩ := overlap k
  have hbc := D.disjoint b c (.out i) (.out j) (by simpa) u v u' v'
    (pair_valid Q hx hij hu₁ hv₁) (pair_valid Q hy hij hu₂ hv₂) hu hv
  subst c
  rw [put, put, pad_dot] at h k
  exact congrArg (D.write b) ((Q b).pair i j x y hx hy hij h k)

/-- Choose any local representative of each filled address. The
disjointness conditions have already been checked for all representatives. -/
def build (sep : Separated (fun b i => D.place b (.out i)) Q (fun _ => True))
    (movable : Fintype.card Y = 1 → ∀ b, Nontrivial (A b)) : Incomplete R X Y := by
  classical
  choose b x present addr using D.cover
  have hw (g : Cell X Y) (hg : Present g) : D.write (b g hg) (x g hg) = g := addr g hg
  let v (i : R) (g : Cell X Y) : X ⊕ Y → ℂ :=
    if hg : Present g then D.put Q i (b g hg) (x g hg) else 0
  have read (i : R) (g : Cell X Y) (hg : Present g) :
      v i g = D.put Q i (b g hg) (x g hg) := dite_eq_left hg
  refine {
    vec := v, unit := ?_, ray := ?_, row := ?_, col := ?_, pair := ?_,
    nz := ?_, hit := ?_, unique := ?_ }
  · intro i g hg
    rw [read i g hg]
    exact D.unit Q (present g hg) i
  · intro i g g' z hg hg' he
    rw [read i g hg, read i g' hg'] at he
    have H (b c : B) (x : Cell (A b) (E b)) (y : Cell (A c) (E c))
        (hx : Present x) (hy : Present y) (h : D.put Q i b x = z • D.put Q i c y) :
        D.write b x = D.write c y := by
      have hbc := sep.ray b c trivial trivial i x y z hx hy h
      subst c
      exact congrArg (D.write b) ((Q b).ray i x y z hx hy (pad_cancel h))
    exact (hw g hg).symm.trans ((H _ _ _ _ (present g hg) (present g' hg')
      (funext he)).trans (hw g' hg'))
  · intro i g g' hg hg' hr h
    rw [read i g hg, read i g' hg'] at h
    have r := (congrArg Prod.fst (hw g hg)).trans (hr.trans (congrArg Prod.fst (hw g' hg')).symm)
    exact (hw g hg).symm.trans ((D.same_row Q (present g hg) (present g' hg') r h).trans (hw g' hg'))
  · intro i g g' hg hg' hc h
    rw [read i g hg, read i g' hg'] at h
    have c := (congrArg Prod.snd (hw g hg)).trans (hc.trans (congrArg Prod.snd (hw g' hg')).symm)
    exact (hw g hg).symm.trans ((D.same_col Q (present g hg) (present g' hg') c h).trans (hw g' hg'))
  · intro i j g g' hg hg' hij h k
    rw [read i g hg, read i g' hg'] at h
    rw [read j g hg, read j g' hg'] at k
    exact (hw g hg).symm.trans
      ((D.same_pair Q (present g hg) (present g' hg') hij h k).trans (hw g' hg'))
  · intro i g hg hy
    rw [read i g hg]
    exact ordinary_of_avoids hy
      (sep.avoids _ trivial (movable hy _) i _ (present g hg))
  · intro i g hg e h
    rw [read i g hg] at h
    rw [← hw g hg]
    exact D.hit Q (present g hg) h
  · intro i j g hg e f h k
    rw [read i g hg] at h
    rw [read j g hg] at k
    exact D.unique Q (present g hg) h k

include D Q

/-- General assembly with at most one fixed small block, used for filling. -/
theorem assemble_with_fixed [Finite B]
    (small : ∀ b c, ¬ Nontrivial (A b) → ¬ Nontrivial (A c) → b = c)
    (movable : Fintype.card Y = 1 → ∀ b, Nontrivial (A b)) :
    Nonempty (Incomplete R X Y) := by
  obtain ⟨S, hS⟩ := distinguish (fun b i => D.place b (.out i)) Q small
  exact ⟨D.build S hS movable⟩

/-- Assemble blocks of arbitrary (and possibly varying) local sizes. -/
theorem assemble [Finite B] (large : ∀ b, Nontrivial (A b)) :
    Nonempty (Incomplete R X Y) :=
  D.assemble_with_fixed Q (fun b _ h _ => (h (large b)).elim) (fun _ => large)

end Layout
end QuantumLatin.Hole
