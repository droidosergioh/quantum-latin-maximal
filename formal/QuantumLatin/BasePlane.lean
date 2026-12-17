module

public import QuantumLatin.BaseDirections

/-! # The plane attached to a system of difference permutations -/

@[expose] public section

namespace QuantumLatin.ClassicalBase.Plane

variable {G : Type} [AddCommGroup G] {f : G → G → G}

abbrev Line (G : Type) := Option G × G

/-- The extra direction is vertical. The others have intercept y - c*x. -/
def height (f : G → G → G) : Option G → G × G → G
  | none, p => p.1
  | some c, p => p.2 - f c p.1

def incidence (f : G → G → G) (l : Line G) (p : G × G) : Prop :=
  height f l.1 p = l.2

theorem direction [Fintype G] (D : Directions f) (p q : G × G) (ne : p ≠ q) :
    ∃! c, height f c p = height f c q := by
  by_cases eq : p.1 = q.1
  · refine ⟨none,eq,?_⟩
    rintro (_|c) e
    · rfl
    change p.2 - f c p.1 = q.2 - f c q.1 at e
    rw [eq] at e
    exact False.elim (ne (Prod.ext eq (sub_left_inj.mp e)))
  obtain ⟨c,h⟩ := Finite.surjective_of_injective (D.dual eq) (p.2 - q.2)
  refine ⟨some c,sub_eq_sub_iff_sub_eq_sub.mpr h.symm,?_⟩
  rintro (_|d) e
  · exact False.elim (eq e)
  exact congrArg some (D.dual eq ((sub_eq_sub_iff_sub_eq_sub.mp e).symm.trans h.symm))

theorem through [Fintype G] (D : Directions f) (p q : G × G) (ne : p ≠ q) :
    ∃! l, incidence f l p ∧ incidence f l q := by
  obtain ⟨c,e,uniq⟩ := direction D p q ne
  refine ⟨(c,height f c p),⟨rfl,e.symm⟩,?_⟩
  rintro ⟨d,t⟩ ⟨a,b⟩
  change height f d p = t at a
  change height f d q = t at b
  obtain rfl : d = c := uniq d (a.trans b.symm)
  exact Prod.ext rfl a.symm

/-- A line has one free parameter, including in the vertical case. -/
def lineEquiv (f : G → G → G) (l : Line G) : {p // incidence f l p} ≃ G := by
  rcases l with ⟨_|c,t⟩
  · refine ⟨fun p => p.val.2,fun y => ⟨(t,y),rfl⟩,?_,fun _ => rfl⟩
    intro p
    exact Subtype.ext (Prod.ext p.property.symm rfl)
  · refine ⟨fun p => p.val.1,fun x => ⟨(x,t+f c x),add_sub_cancel_right _ _⟩,?_,fun _ => rfl⟩
    intro p
    exact Subtype.ext (Prod.ext rfl (sub_eq_iff_eq_add.mp p.property).symm)

def points [Fintype G] [DecidableEq G] (f : G → G → G) (l : Line G) :
    Finset (G × G) := Finset.univ.filter fun p => height f l.1 p = l.2

theorem mem_points [Fintype G] [DecidableEq G] {l : Line G} {p : G × G} :
    p ∈ points f l ↔ incidence f l p := by simp [points,incidence]

theorem card [Fintype G] [DecidableEq G] (f : G → G → G) (l : Line G) :
    (points f l).card = Fintype.card G := by
  let : DecidablePred (incidence f l) := fun _ => inferInstanceAs (Decidable (_ = _))
  have h := Fintype.card_congr (lineEquiv f l)
  rw [Fintype.card_subtype] at h
  exact h

def par (f : G → G → G) (x : G) : G × G := (x,f x x)

theorem chord (D : Directions f) (secant : ∀ x y, f x x - f y y = f (x+y) x - f (x+y) y)
    {l : Line G} {x y : G} (ne : x ≠ y)
    (hx : incidence f l (par f x)) (hy : incidence f l (par f y)) :
    l.1 = some (x+y) := by
  rcases l with ⟨_|c,t⟩
  · exact False.elim (ne (Eq.trans hx (Eq.symm hy)))
  change f x x - f c x = t at hx
  change f y y - f c y = t at hy
  exact congrArg some (D.dual ne ((sub_eq_sub_iff_sub_eq_sub.mp
    (hx.trans hy.symm)).symm.trans (secant x y)))

/-- No line loses three points, even if the whole parabola is removed. -/
theorem loss [Fintype G] [DecidableEq G] (D : Directions f)
    (secant : ∀ x y, f x x - f y y = f (x+y) x - f (x+y) y)
    (S : Finset G) (l : Line G) :
    (points f l ∩ S.image (par f)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨ha,hx⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb,hy⟩ := Finset.mem_inter.mp hb
  obtain ⟨hc,hz⟩ := Finset.mem_inter.mp hc
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hz
  have xy := chord D secant (fun e => ab (congrArg (par f) e))
    (mem_points.mp ha) (mem_points.mp hb)
  have xz := chord D secant (fun e => ac (congrArg (par f) e))
    (mem_points.mp ha) (mem_points.mp hc)
  exact bc (congrArg (par f) (add_left_cancel (Option.some.inj (xy.symm.trans xz))))

end QuantumLatin.ClassicalBase.Plane
