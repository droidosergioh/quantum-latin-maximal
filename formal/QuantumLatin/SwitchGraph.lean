module

public import QuantumLatin.SwitchCompanion
public import QuantumLatin.LayerFourier

/-!
# Character graphs with classical companions

For a graph (t,f(t)), use the characters with frequencies given by the
row and column. The permutation tests give bases on lines and symbol
classes. A separate character test gives distinct rays.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Switch

/-- Linear companion symbols have the form r + d(i)c. The first two
conditions make the slopes nonzero and distinct over a field. -/
structure Graph (m : ℕ) (F : Type) [CommRing F] where
  f : F → F
  d : Fin m → F
  regular : ∀ i a, d i * a = 0 → a = 0
  distinct : ∀ i j a, i ≠ j → d i * a = d j * a → a = 0
  origin : f 0 = 0
  perm : ∀ x y, f x = f y → x = y
  shifted : ∀ i x y, f x - d i * x = f y - d i * y → x = y

namespace Graph
open ThreeFactors

variable {m : ℕ} {F : Type} [CommRing F] (G : Graph m F)

def latin : Latin (Fin m) F where
  sym i x := x.1 + G.d i * x.2
  row i x y h e := by
    rw [h] at e
    refine Prod.ext h (sub_eq_zero.mp (G.regular i _ ?_))
    rw [mul_sub, add_left_cancel e, sub_self]
  col i x y h e := by
    rw [h] at e
    exact Prod.ext (add_right_cancel e) h
  pair i j x y h e f := by
    have hc : x.2 = y.2 := by
      apply sub_eq_zero.mp
      apply G.distinct i j _ h
      rw [mul_sub, mul_sub]
      linear_combination e - f
    rw [hc] at e
    exact Prod.ext (add_right_cancel e) hc

def exponent (x : F × F) (t : F) : F := t * x.1 + G.f t * x.2

lemma exponent_sub (x y : F × F) (t : F) :
    G.exponent (x - y) t = G.exponent x t - G.exponent y t := by
  simp only [exponent, Prod.fst_sub, Prod.snd_sub, mul_sub]
  ring

variable (χ : AddChar F ℂ)

/-- Only the trivial frequency gives the constant character on the graph. -/
def Spans : Prop := ∀ r c, (∀ t, χ (t*r + G.f t*c) = 1) → r = 0 ∧ c = 0

variable [Fintype F]

def entry (x : F × F) : F → ℂ :=
  scale (Fintype.card F) • fun t => χ (G.exponent x t)

variable (hs : ∀ x, star (χ x) = χ (-x)) (hp : χ.IsPrimitive)

include hs in
lemma dot (x y : F × F) :
    bracket (G.entry χ x) (G.entry χ y) =
      star (scale (Fintype.card F)) * (scale (Fintype.card F) * ∑ t, χ (G.exponent (y-x) t)) := by
  rw [entry, entry, bracket_smul_left, bracket_smul_right]
  congr 2
  apply Finset.sum_congr rfl
  intro t _
  rw [hs, ← AddChar.map_add_eq_mul, exponent_sub, sub_eq_neg_add]

include hs in
lemma unit (x : F × F) : bracket (G.entry χ x) (G.entry χ x) = 1 := by
  rw [dot G χ hs, sub_self]
  simpa [exponent] using scale_unit (Fintype.card F)

lemma ray (span : G.Spans χ) (x y : F × F) (z : ℂ)
    (h : ∀ a, G.entry χ x a = z * G.entry χ y a) : x = y := by
  have H (t : F) : χ (G.exponent x t) = z * χ (G.exponent y t) := by
    apply mul_left_cancel₀ (Layers.scale_ne (Fintype.card F))
    rw [mul_left_comm _ z]
    exact h t
  have hz : z = 1 := by simpa [exponent, G.origin] using (H 0).symm
  subst z
  have hxy (t : F) : χ (G.exponent (x-y) t) = 1 := by
    rw [exponent_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, H, one_mul,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  obtain ⟨hr,hc⟩ := span (x-y).1 (x-y).2 hxy
  exact sub_eq_zero.mp (Prod.ext hr hc)

include hp in
private lemma fourier_permutation (f : F → F) (hf : Function.Injective f)
    (a : F) (h : ∑ t, χ (f t * a) ≠ 0) : a = 0 := by
  classical
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,rfl⟩)
  by_contra hn
  apply h
  refine (e.sum_comp (fun t => χ (t * a))).trans ?_
  rw [AddChar.sum_mulShift _ hp, ite_eq_right hn, Nat.cast_zero]

include hp in
lemma collapse (p : F × F) (h : ∑ t, χ (G.exponent p t) ≠ 0)
    (e : p.1 = 0 ∨ p.2 = 0 ∨ ∃ i, p.1 + G.d i * p.2 = 0) : p = 0 := by
  rcases e with hr|hc|⟨i,hd⟩
  · have hc : p.2 = 0 := fourier_permutation χ hp G.f (fun _ _ => G.perm _ _) p.2
      (by simpa [exponent, hr] using h)
    exact Prod.ext hr hc
  · have hr : p.1 = 0 := fourier_permutation χ hp id Function.injective_id p.1
      (by simpa [exponent, hc] using h)
    exact Prod.ext hr hc
  · have he (t : F) : G.exponent p t = (G.f t - G.d i * t) * p.2 := by
      rw [exponent, eq_neg_of_add_eq_zero_left hd]
      ring
    simp_rw [he] at h
    have hc := fourier_permutation χ hp (fun t => G.f t - G.d i * t)
      (fun _ _ => G.shifted i _ _) p.2 h
    exact Prod.ext (by simpa [hc] using hd) hc

include hs hp in
lemma detect (x y : F × F) (h : bracket (G.entry χ x) (G.entry χ y) ≠ 0)
    (e : x.1 = y.1 ∨ x.2 = y.2 ∨ ∃ i, G.latin.sym i x = G.latin.sym i y) : x = y := by
  rw [G.dot χ hs] at h
  apply Eq.symm
  apply sub_eq_zero.mp
  apply G.collapse χ hp _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  rcases e with hr|hc|⟨i,hd⟩
  · exact Or.inl (sub_eq_zero.mpr hr.symm)
  · exact Or.inr (Or.inl (sub_eq_zero.mpr hc.symm))
  refine Or.inr (Or.inr ⟨i,?_⟩)
  change x.1 + G.d i * x.2 = y.1 + G.d i * y.2 at hd
  rw [Prod.fst_sub, Prod.snd_sub, mul_sub]
  linear_combination -hd

/-- Construct the maximal square with all the specified companions. -/
def construct (hs : ∀ x, star (χ x) = χ (-x)) (hp : χ.IsPrimitive) (span : G.Spans χ) :
    CompanionSquare (Fin m) F where
  quantum := {
    vec := fun _ => G.entry χ
    unit := fun _ => G.unit χ hs
    ray := fun _ => G.ray χ span
    row := fun _ x y e h => G.detect χ hs hp x y h (Or.inl e)
    col := fun _ x y e h => G.detect χ hs hp x y h (Or.inr (Or.inl e))
    pair := fun _ _ _ _ e => (e (Subsingleton.elim _ _)).elim }
  mates := G.latin
  orth i x y e h := G.detect χ hs hp x y h (Or.inr (Or.inr ⟨i,e⟩))

/-- Over ZMod a pair of frequencies is sufficient for the graph test.
The bound on the order will be checked separately when using the switch. -/
theorem zmod {n : ℕ} [NeZero n] (D : Graph m (ZMod n)) (t : ZMod n)
    (test : ∀ r c : ZMod n, r + D.f 1 * c = 0 → t * r + D.f t * c = 0 → r = 0 ∧ c = 0) :
    HasCompanions m n := by
  apply CompanionSquare.certify _ (ZMod.card n)
  apply D.construct ZMod.stdAddChar star_char (ZMod.isPrimitive_stdAddChar n)
  intro r c h
  have H (x : ZMod n) := (ZMod.isPrimitive_stdAddChar n).zmod_char_eq_one_iff n (x * r + D.f x * c)
  exact test r c (by simpa only [one_mul] using (H 1).mp (h 1)) ((H t).mp (h t))

end Graph
end QuantumLatin.Switch
