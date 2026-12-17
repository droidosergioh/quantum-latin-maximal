module

public import QuantumLatin.Address

/-!
# Orthogonality under assembly

A nonzero inner product between two inserted vectors requires either a
common ordinary label, or a common last label and a nonzero extra component.
At one address, at most one position can use the second possibility.
The other two labels therefore recover the master word.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin.Assembly
variable {K A E R : Type} [Fintype K] [Fintype A] [Fintype E]
variable {L : Latin (Option R) K} {e : E ↪ K}

structure Plan (L : Latin (Option R) K) (e : E ↪ K) (A : Type) [Fintype A] where
  tile : ∀ b, Tile R A (active L e b)
  separate : ∀ b c i x y (z : ℂ), Present (active L e b) x →
    ordinary ((tile b).vec i x) = z • ordinary ((tile c).vec i y) → b = c
  filler : Maximal R E

namespace Plan

variable (P : Plan L e A)
variable {g g' : Address K A E} {b c : K × K} {x y : Cell A} {i j : R}

def put (i : R) (b : K × K) (x : Cell A) : Place K A E → ℂ :=
  paste e (L.sym (some i) b) (L.sym none b) ((P.tile b).vec i x)

def out (i : R) : Block K A E → Place K A E → ℂ
  | .inl (b,x) => P.put i b x
  | .inr u => fill K A (P.filler.vec i u)

theorem local_dot (p : Present (active L e b) x) :
    bracket (P.put i b x) (P.put i b y) =
      bracket ((P.tile b).vec i x) ((P.tile b).vec i y) :=
  paste_dot fun h => ((P.tile b).hit i x p h).1

omit [Fintype K] in
theorem same_ray (p : Fits L e g b x) (q : Fits L e g' c y) (z : ℂ)
    (H : ∀ a, P.put i b x a = z * P.put i c y a) : g = g' := by
  have E := (paste_left ((P.tile b).nz i x p.valid) z H).2
  have bc := P.separate b c i x y z p.valid E
  subst c
  have xy := (P.tile b).ray i x y z p.valid q.valid (paste_cancel
    (fun h => ((P.tile b).hit i x p.valid h).1)
    (fun h => ((P.tile b).hit i y q.valid h).1) z H)
  subst y
  exact p.write q

theorem same_row (p : Fits L e g b x) (q : Fits L e g' c y) (hr : g.1 = g'.1)
    (H : bracket (P.put i b x) (P.put i c y) ≠ 0) : g = g' := by
  have r := p.row
  rw [hr] at r
  obtain ⟨eq, casesR⟩ := slot_read r q.row
  have bc : b = c := by
    rcases casesR with h | ⟨h, hx⟩ <;> rcases paste_overlap H with l | ⟨l, hv⟩
    · exact L.row (some i) b c h l
    · exact L.row none b c h l
    · exact L.pair none (some i) b c (by simp) h l
    · exact (((P.tile b).hit i x p.valid hv).2.1 hx).elim
  subst c
  rw [P.local_dot p.valid] at H
  have xy := (P.tile b).row i x y p.valid q.valid eq H
  subst y
  exact p.write q

theorem same_col (p : Fits L e g b x) (q : Fits L e g' c y) (hc : g.2 = g'.2)
    (H : bracket (P.put i b x) (P.put i c y) ≠ 0) : g = g' := by
  have r := p.col
  rw [hc] at r
  obtain ⟨eq, casesC⟩ := slot_read r q.col
  have bc : b = c := by
    rcases casesC with h | ⟨h, hx⟩ <;> rcases paste_overlap H with l | ⟨l, hv⟩
    · exact L.col (some i) b c h l
    · exact L.col none b c h l
    · exact L.pair none (some i) b c (by simp) h l
    · exact (((P.tile b).hit i x p.valid hv).2.2 hx).elim
  subst c
  rw [P.local_dot p.valid] at H
  have xy := (P.tile b).col i x y p.valid q.valid eq H
  subst y
  exact p.write q

theorem same_pair (p : Fits L e g b x) (q : Fits L e g' c y) (hij : i ≠ j)
    (Hi : bracket (P.put i b x) (P.put i c y) ≠ 0)
    (Hj : bracket (P.put j b x) (P.put j c y) ≠ 0) : g = g' := by
  have bc : b = c := by
    rcases paste_overlap Hi with h | ⟨h, hx⟩ <;> rcases paste_overlap Hj with l | ⟨l, hv⟩
    · exact L.pair (some i) (some j) b c (by simpa) h l
    · exact L.pair (some i) none b c (by simp) h l
    · exact L.pair none (some j) b c (by simp) h l
    · exact (hij ((P.tile b).unique i j x p.valid hx hv)).elim
  subst c
  rw [P.local_dot p.valid] at Hi Hj
  have xy := (P.tile b).pair i j x y p.valid q.valid hij Hi Hj
  subst y
  exact p.write q

variable {s t : Block K A E}

theorem unit (p : represents L e g s) (i : R) : bracket (P.out i s) (P.out i s) = 1 := by
  rcases s with ⟨b,x⟩ | u
  · have h : Fits L e g b x := p
    exact (P.local_dot h.valid).trans ((P.tile b).unit i x h.valid)
  · exact fill_dot.trans (P.filler.unit i u)

omit [Fintype K] in
theorem ray (p : represents L e g s) (q : represents L e g' t)
    (z : ℂ) (H : ∀ a, P.out i s a = z * P.out i t a) : g = g' := by
  rcases s with ⟨b,x⟩ | u <;> rcases t with ⟨c,y⟩ | v
  · exact P.same_ray (i := i) (b := b) (x := x) (c := c) (y := y) p q z H
  · have hx : Fits L e g b x := p
    exact (paste_ne_fill ((P.tile b).nz i x hx.valid) z H).elim
  · have hy : Fits L e g' c y := q
    have hu : P.filler.vec i u ≠ 0 := by
      intro he
      have := P.filler.unit i u
      simp [he] at this
    exact (fill_ne_paste hu ((P.tile c).nz i y hy.valid) z H).elim
  · have uv := P.filler.ray i u v z (fun a => H (.inr a))
    subst v
    exact (show g = (.inr u.1, .inr u.2) from p).trans
      (show g' = (.inr u.1, .inr u.2) from q).symm

theorem row (p : represents L e g s) (q : represents L e g' t) (h : g.1 = g'.1)
    (H : bracket (P.out i s) (P.out i t) ≠ 0) : g = g' := by
  rcases s with ⟨b,x⟩ | u <;> rcases t with ⟨c,y⟩ | v
  · exact P.same_row (i := i) (b := b) (x := x) (c := c) (y := y) p q h H
  · have hx : Fits L e g b x := p
    have hr := hx.row
    rw [h, show g' = (.inr v.1, .inr v.2) from q] at hr
    exact (((P.tile b).hit i x hx.valid (fill_overlap H)).2.1 hr.2).elim
  · have hy : Fits L e g' c y := q
    have hr := hy.row
    rw [← h, show g = (.inr u.1, .inr u.2) from p] at hr
    exact (((P.tile c).hit i y hy.valid (overlap_fill H)).2.1 hr.2).elim
  · change g = (.inr u.1, .inr u.2) at p
    change g' = (.inr v.1, .inr v.2) at q
    rw [p, q] at h ⊢
    rw [out, out, fill_dot] at H
    rw [P.filler.row i u v (Sum.inr.inj h) H]

theorem col (p : represents L e g s) (q : represents L e g' t) (h : g.2 = g'.2)
    (H : bracket (P.out i s) (P.out i t) ≠ 0) : g = g' := by
  rcases s with ⟨b,x⟩ | u <;> rcases t with ⟨c,y⟩ | v
  · exact P.same_col (i := i) (b := b) (x := x) (c := c) (y := y) p q h H
  · have hx : Fits L e g b x := p
    have hc := hx.col
    rw [h, show g' = (.inr v.1, .inr v.2) from q] at hc
    exact (((P.tile b).hit i x hx.valid (fill_overlap H)).2.2 hc.2).elim
  · have hy : Fits L e g' c y := q
    have hc := hy.col
    rw [← h, show g = (.inr u.1, .inr u.2) from p] at hc
    exact (((P.tile c).hit i y hy.valid (overlap_fill H)).2.2 hc.2).elim
  · change g = (.inr u.1, .inr u.2) at p
    change g' = (.inr v.1, .inr v.2) at q
    rw [p, q] at h ⊢
    rw [out, out, fill_dot] at H
    rw [P.filler.col i u v (Sum.inr.inj h) H]

theorem pair (p : represents L e g s) (q : represents L e g' t) (h : i ≠ j)
    (Hi : bracket (P.out i s) (P.out i t) ≠ 0)
    (Hj : bracket (P.out j s) (P.out j t) ≠ 0) : g = g' := by
  rcases s with ⟨b,x⟩ | u <;> rcases t with ⟨c,y⟩ | v
  · exact P.same_pair (b := b) (x := x) (c := c) (y := y) p q h Hi Hj
  · have hx : Fits L e g b x := p
    exact (h ((P.tile b).unique i j x hx.valid (fill_overlap Hi) (fill_overlap Hj))).elim
  · have hy : Fits L e g' c y := q
    exact (h ((P.tile c).unique i j y hy.valid (overlap_fill Hi) (overlap_fill Hj))).elim
  · change g = (.inr u.1, .inr u.2) at p
    change g' = (.inr v.1, .inr v.2) at q
    rw [out, out, fill_dot] at Hi Hj
    rw [p, q, P.filler.pair i j u v h Hi Hj]

/-- Every address has a local representative. The preceding lemmas hold
for all representatives, so any section gives the desired global arrays. -/
def build (D : Plan L e A) : Maximal R (Place K A E) := by
  choose B hB using fun g : Address K A E => covered L e g
  exact {
    vec := fun i g => D.out i (B g)
    unit := fun i x => D.unit (hB x) i
    ray := fun i x y => D.ray (i := i) (hB x) (hB y)
    row := fun i x y => D.row (i := i) (hB x) (hB y)
    col := fun i x y => D.col (i := i) (hB x) (hB y)
    pair := fun i j x y => D.pair (i := i) (j := j) (hB x) (hB y) }

end Plan
end QuantumLatin.Assembly
