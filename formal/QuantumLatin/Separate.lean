module

public import QuantumLatin.Motion

/-!
# Avoiding finitely many rays

A single line is chosen neither orthogonal nor parallel to any of a given
finite list of nonzero vectors. Rotation on this line then has injective
projective orbits at every vector on the list. This alternative to Fourier
mixing suffices for the one-cell holes used in the eventual theorem.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
namespace Motion
variable {A I J B : Type}

private theorem choose_line [Finite I]
    (f : I → (A → ℂ) → ℂ)
    (lin : ∀ i x y (z : ℂ), f i (x + z • y) = f i x + z * f i y)
    (nz : ∀ i, ∃ y, f i y ≠ 0) : ∃ w, ∀ i, f i w ≠ 0 := by
  classical
  let := Fintype.ofFinite I
  suffices h : ∀ s : Finset I, ∃ w, ∀ i ∈ s, f i w ≠ 0 by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := nz i
    let bad (j : I) := {z : ℂ | f j x + z * f j y = 0}
    have hf : (⋃ j ∈ (insert i s : Finset I), bad j).Finite := by
      apply (Finset.finite_toSet _).biUnion
      intro j hj
      apply Set.Subsingleton.finite
      intro z hz t ht
      change f j x + z * f j y = 0 at hz
      change f j x + t * f j y = 0 at ht
      have h : f j y ≠ 0 := by
        intro e
        rw [e, mul_zero, add_zero] at hz
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hy e
        · exact hx _ hj hz
      exact mul_right_cancel₀ h (add_left_cancel (hz.trans ht.symm))
    obtain ⟨z, hz⟩ := hf.exists_notMem
    refine ⟨x + z • y, fun j hj e => hz ?_⟩
    rw [lin] at e
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, e⟩⟩

private theorem circle_infinite : Infinite Circle := by
  constructor
  intro h
  let := Fintype.ofFinite Circle
  let n := Fintype.card Circle
  have H := Fintype.card_le_of_injective (ZMod.toCircle (N := n+1)) ZMod.injective_toCircle
  rw [ZMod.card] at H
  exact Nat.not_succ_le_self n H

variable [Fintype A]

private theorem direction [Nontrivial A] [Finite I] (v : I → A → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ w : A → ℂ, w ≠ 0 ∧ ∀ i, bracket w (v i) ≠ 0 ∧
      ∃ a b, v i a * w b ≠ v i b * w a := by
  classical
  obtain ⟨c⟩ : Nonempty A := inferInstance
  choose a ha using fun i => Function.ne_iff.mp (hv i)
  choose b hb using fun i => exists_ne (a i)
  let f : Option (I × Bool) → (A → ℂ) → ℂ
    | none => fun w => w c
    | some (i, false) => fun w => bracket (v i) w
    | some (i, true) => fun w => v i (a i) * w (b i) - v i (b i) * w (a i)
  have lin : ∀ i x y (z : ℂ), f i (x + z • y) = f i x + z * f i y := by
    rintro (_|⟨i, _|_⟩) x y z
    · rfl
    · exact (bracket_add_right _ _ _).trans (congrArg _ (bracket_smul_right _ _ _))
    · simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have nz : ∀ i, ∃ y, f i y ≠ 0 := by
    rintro (_|⟨i, _|_⟩)
    · exact ⟨fun _ => 1, one_ne_zero⟩
    · exact ⟨v i, mt bracket_self.mp (hv i)⟩
    · refine ⟨fun x => if x = b i then 1 else 0, ?_⟩
      simpa [f, (hb i).symm] using ha i
  obtain ⟨w, hw⟩ := choose_line f lin nz
  refine ⟨w, fun e => hw none (congrFun e c), fun i => ⟨?_, a i, b i, ?_⟩⟩
  · rw [← bracket_star, star_ne_zero]
    exact hw (some (i, false))
  · exact sub_ne_zero.mp (hw (some (i, true)))

/-- On each prescribed vector the phase parameter is recoverable from the ray. -/
private theorem recover {w v u : A → ℂ} {hw : w ≠ 0}
    (hv : v ≠ 0) (hn : bracket w v ≠ 0)
    (hd : ∃ a b, v a * w b ≠ v b * w a)
    {z t : Circle} {r s : ℂ} (hz : (phase w hw z).act v = r • u)
    (ht : (phase w hw t).act v = s • u) : z = t := by
  obtain ⟨a, b, hab⟩ := hd
  let d := bracket w w
  let f (z : Circle) := (((z : ℂ) - 1) / d) * bracket w v
  have hs : s ≠ 0 := by
    intro e
    apply hv
    apply (phase w hw t).injective
    rw [ht, e, zero_smul, zero]
  have coord (i : A) : s * (v i + f z * w i) = r * (v i + f t * w i) := by
    change s * (phase w hw z).act v i = r * (phase w hw t).act v i
    rw [hz, ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have he : (s-r) * (v a * w b - v b * w a) = 0 := by
    linear_combination w b * coord a - w a * coord b
  have sr := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hab))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have h := coord i
  rw [← sr] at h
  have e := mul_right_cancel₀ hi (add_left_cancel (mul_left_cancel₀ hs h))
  have hd' : d ≠ 0 := mt bracket_self.mp hw
  have eq := mul_right_cancel₀ hn e
  rw [div_eq_mul_inv, div_eq_mul_inv] at eq
  exact Circle.coe_injective (sub_left_inj.mp (mul_right_cancel₀ (inv_ne_zero hd') eq))

/-- Rotate a finite list, ignoring zero projections. -/
theorem avoid [Nontrivial A] [Finite I] [Finite J] (v : I → A → ℂ) (u : J → A → ℂ) :
    ∃ U : Motion A, ∀ i j (z : ℂ), v i ≠ 0 → U.act (v i) ≠ z • u j := by
  classical
  let S := {i : I // v i ≠ 0}
  let := circle_infinite
  obtain ⟨w, hw, h⟩ := direction (fun i : S => v i.val) (fun i => i.property)
  let bad (i : S) (j : J) := {t : Circle | ∃ z : ℂ, (phase w hw t).act (v i.val) = z • u j}
  have hf : (⋃ i, ⋃ j, bad i j).Finite := by
    refine Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => ?_))
    apply Set.Subsingleton.finite
    rintro z ⟨r, hr⟩ t ⟨s, hs⟩
    exact recover i.property (h i).1 (h i).2 hr hs
  obtain ⟨t, ht⟩ := hf.exists_notMem
  refine ⟨phase w hw t, fun i j z hi e => ht ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, Set.mem_iUnion.mpr ⟨j, z, e⟩⟩

/-- Each block gets its own unitary, common to all entries of the block. -/
theorem separate [Nontrivial A] [Finite I] [Finite B] (v : B → I → A → ℂ) :
    ∃ U : B → Motion A, ∀ b c i j (z : ℂ), v b i ≠ 0 →
      (U b).act (v b i) = z • (U c).act (v c j) → b = c := by
  classical
  let := Fintype.ofFinite B
  suffices h : ∀ s : Finset B, ∃ U : B → Motion A, ∀ b ∈ s, ∀ c ∈ s, ∀ i j (z : ℂ),
      v b i ≠ 0 → (U b).act (v b i) = z • (U c).act (v c j) → b = c by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => identity, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨U, hU⟩ := ih
    obtain ⟨V, hV⟩ := avoid (v b) (fun x : B × I => (U x.1).act (v x.1 x.2))
    refine ⟨Function.update U b V, ?_⟩
    intro c hc d hd i j z h e
    rcases Finset.mem_insert.mp hc with rfl | hc <;> rcases Finset.mem_insert.mp hd with hd | hd
    · exact hd.symm
    · have hdc : d ≠ c := fun hdc => hb (hdc ▸ hd)
      rw [Function.update_self, Function.update_of_ne hdc] at e
      exact False.elim (hV i (d,j) z h e)
    · subst d
      have hcb : c ≠ b := fun hcb => hb (hcb ▸ hc)
      rw [Function.update_self, Function.update_of_ne hcb] at e
      have hh : (U c).act (v c i) ≠ 0 := by
        rw [← (U c).zero]
        exact (U c).injective.ne h
      have hz : z ≠ 0 := fun h0 => hh (by rw [e, h0, zero_smul])
      have hn : v b j ≠ 0 := fun h0 => hh (by rw [e, h0, zero, smul_zero])
      exact False.elim (hV j (c,i) z⁻¹ hn (by
        change V.act (v b j) = z⁻¹ • (U c).act (v c i)
        rw [e, inv_smul_smul₀ hz]))
    · have hcb : c ≠ b := fun hcb => hb (hcb ▸ hc)
      have hdb : d ≠ b := fun hdb => hb (hdb ▸ hd)
      rw [Function.update_of_ne hcb, Function.update_of_ne hdb] at e
      exact hU c hc d hd i j z h e

end Motion
end QuantumLatin
