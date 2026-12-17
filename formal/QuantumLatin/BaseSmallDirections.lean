module

public import QuantumLatin.BaseDirections

/-! # Concrete affine ingredients of sizes seven, eight and nine

The most significant polynomial coefficient comes first. The radix
labels are the usual integers obtained from the coefficients, with
the constant term least significant.
-/

@[expose] public section

namespace QuantumLatin.ClassicalBase

abbrev K8 := Fin 2 × Fin 2 × Fin 2
abbrev K9 := Fin 3 × Fin 3

def r7 := Radix.cyclic 7
def r8 := Radix.cons 2 (Radix.cons 2 (Radix.cyclic 2))
def r9 := Radix.cons 3 (Radix.cyclic 3)

/-- Product reduced using Z³ = Z + 1 in characteristic two. -/
def mul8 (x y : K8) : K8 :=
  let (a,b,c) := x
  let (d,e,f) := y
  (a*d+a*f+b*e+c*d, a*d+a*e+b*d+b*f+c*e, a*e+b*d+c*f)

/-- Product reduced using Z² = Z + 1 in characteristic three. -/
def mul9 (x y : K9) : K9 :=
  let (a,b) := x
  let (c,d) := y
  (a*c+a*d+b*c, a*c+b*d)

theorem dir7 : Directions (fun x y : Fin 7 => x*y) :=
  direction_sound (r := r7) (by decide +kernel)

theorem dir8 : Directions mul8 :=
  direction_sound (r := r8) (by decide +kernel)

theorem dir9 : Directions mul9 :=
  direction_sound (r := r9) (by decide +kernel)

/-- Every chord of the parabola with distinct abscissae x,y has slope x+y. -/
theorem secant9 (x y : K9) :
    mul9 x x - mul9 y y = mul9 (x+y) x - mul9 (x+y) y := by
  have pass : (r9.elements.all fun a => r9.elements.all fun b =>
      decide (mul9 a a - mul9 b b = mul9 (a+b) a - mul9 (a+b) b)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pass x
    (r9.mem_elements x)) y (r9.mem_elements y))

/-- The order on a block can be chosen independently of all other blocks. -/
noncomputable def smallArray {X : Type} (p : X → Prop) [Fintype {x // p x}]
    (lo : 7 ≤ Fintype.card {x // p x}) (hi : Fintype.card {x // p x} ≤ 9) :
    BlockArray p 6 := by
  by_cases a : Fintype.card {x // p x} = 7
  · exact dir7.array (r7.slopes (by decide)) (Fintype.equivOfCardEq (r7.card.trans a.symm))
  by_cases b : Fintype.card {x // p x} = 8
  · exact dir8.array (r8.slopes (by decide)) (Fintype.equivOfCardEq (r8.card.trans b.symm))
  have c : Fintype.card {x // p x} = 9 := by omega
  exact dir9.array (r9.slopes (by decide)) (Fintype.equivOfCardEq (r9.card.trans c.symm))

end QuantumLatin.ClassicalBase
