import QuantumLatin

/-!
Independent checks on the meanings of the release statements.
Only the project library and its imports are needed. This separate
check introduces no assumption about the construction.
-/

open QuantumLatin
open scoped TensorProduct

namespace FormalAudit

variable {R A : Type} [Fintype A]

/-- An orthonormal list whose complex linear span is the entire space. -/
def Full {I V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f : I → V) : Prop :=
  Orthonormal ℂ f ∧ Submodule.span ℂ (Set.range f) = ⊤

/-- Count a vector by its complex span, so phases do not change the answer. -/
def line (u : EuclideanSpace ℂ A) : Submodule ℂ (EuclideanSpace ℂ A) :=
  Submodule.span ℂ {u}

/-- Restatement using only mathlib predicates, explicit tensor type and subspaces. -/
def PaperFamily (v : R → A × A → EuclideanSpace ℂ A) : Prop :=
  (∀ i r, Full (fun c => v i (r,c))) ∧
  (∀ i c, Full (fun r => v i (r,c))) ∧
  (∀ i j, i ≠ j → Full (fun x =>
    (TensorProduct.tmul ℂ (v i x) (v j x) :
      EuclideanSpace ℂ A ⊗[ℂ] EuclideanSpace ℂ A))) ∧
  (∀ i, Function.Injective (fun x => line (v i x)))

theorem basis_iff {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : I → V) : IsBasis f ↔ Full f := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨B.orthonormal, ?_⟩
    simpa only [OrthonormalBasis.coe_toBasis] using B.toBasis.span_eq
  · rintro ⟨hon, hspan⟩
    exact ⟨OrthonormalBasis.mk hon hspan.ge, OrthonormalBasis.coe_mk hon hspan.ge⟩

omit [Fintype A] in
private theorem multiple {u v : EuclideanSpace ℂ A} (h : line u = line v) :
    ∃ z : ℂ, z • v = u := by
  apply Submodule.mem_span_singleton.mp
  change u ∈ line v
  rw [← h]
  exact Submodule.mem_span_singleton_self u

variable {v : R → A × A → EuclideanSpace ℂ A}

theorem agrees (v : R → A × A → EuclideanSpace ℂ A) :
    IsFamily v ↔ PaperFamily v := by
  unfold IsFamily PaperFamily
  simp only [basis_iff]
  constructor
  · rintro ⟨rows, cols, pairs, rays⟩
    refine ⟨rows, cols, pairs, ?_⟩
    intro i x y h
    obtain ⟨z, hz⟩ := multiple h
    exact rays i x y z hz.symm
  · rintro ⟨rows, cols, pairs, rays⟩
    refine ⟨rows, cols, pairs, ?_⟩
    intro i x y z h
    have hz : z ≠ 0 := by
      intro he
      rw [he, zero_smul] at h
      exact (rows i x.1).1.ne_zero x.2 h
    apply rays i
    change line (v i x) = line (v i y)
    rw [h]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hz) _

/-- On unit entries, an equality by an arbitrary scalar recovers a unit phase. -/
theorem phase (h : PaperFamily v) (i : R) (x y : A × A) (z : ℂ)
    (e : v i x = z • v i y) : ‖z‖ = 1 := by
  have hx : ‖v i x‖ = 1 := (h.1 i x.1).1.norm_eq_one x.2
  have hy : ‖v i y‖ = 1 := (h.1 i y.1).1.norm_eq_one y.2
  rwa [e, norm_smul, hy, mul_one] at hx

theorem dimension_one (h : PaperFamily v) (i : R) (x : A × A) :
    Module.finrank ℂ (line (v i x)) = 1 :=
  finrank_span_singleton ((h.1 i x.1).1.ne_zero x.2)

theorem ray_count (h : PaperFamily v) (i : R) :
    (Set.range fun x => line (v i x)).ncard = (Fintype.card A)^2 := by
  rw [Set.ncard_range_of_injective (h.2.2.2 i), Nat.card_eq_fintype_card,
    Fintype.card_prod, pow_two]

/-- Even complete cellwise rephasing cannot duplicate an output at order ≥ 2. -/
theorem distinct_outputs [Nontrivial A] (h : PaperFamily v) :
    Function.Injective (fun i x => line (v i x)) := by
  intro i j hij
  by_contra ne
  have hon : Orthonormal ℂ (v i) := by
    refine ⟨fun x => (h.1 i x.1).1.norm_eq_one x.2, ?_⟩
    intro x y xy
    have H := (h.2.2.1 i j ne).1.inner_eq_zero xy
    change inner ℂ (v i x ⊗ₜ[ℂ] v j x) (v i y ⊗ₜ[ℂ] v j y) = 0 at H
    obtain ⟨a, ha⟩ := multiple (congrFun hij x)
    obtain ⟨b, hb⟩ := multiple (congrFun hij y)
    rw [TensorProduct.inner_tmul] at H
    rcases mul_eq_zero.mp H with H | H
    · exact H
    · rw [← ha, ← hb, inner_smul_left, inner_smul_right, H, mul_zero, mul_zero]
  have hcard := hon.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_prod, finrank_euclideanSpace] at hcard
  have hlt : 1 < Fintype.card A := Fintype.one_lt_card
  have contra := Nat.mul_lt_mul_of_pos_left hlt (Nat.zero_lt_of_lt hlt)
  rw [Nat.mul_one] at contra
  exact Nat.not_lt_of_ge hcard contra

/-- The actual tensor normed space is complete and has the expected dimension. -/
theorem tensor_size (A : Type) [Fintype A] :
    CompleteSpace (EuclideanSpace ℂ A ⊗[ℂ] EuclideanSpace ℂ A) ∧
    Module.finrank ℂ (EuclideanSpace ℂ A ⊗[ℂ] EuclideanSpace ℂ A) = (Fintype.card A)^2 := by
  refine ⟨FiniteDimensional.completeSpace ℂ _, ?_⟩
  rw [Module.finrank_tensorProduct, finrank_euclideanSpace, pow_two]

/-- Express tensors in the products of the ordinary coordinate vectors. -/
noncomputable def tensorCoordinates (A : Type) [Fintype A] :
    (EuclideanSpace ℂ A ⊗[ℂ] EuclideanSpace ℂ A) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (A × A) :=
  ((EuclideanSpace.basisFun A ℂ).tensorProduct (EuclideanSpace.basisFun A ℂ)).repr

theorem kronecker (u w : EuclideanSpace ℂ A) (a b : A) :
    tensorCoordinates A (u ⊗ₜ[ℂ] w) (a,b) = u a * w b := by
  classical
  unfold tensorCoordinates
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.tensorProduct_apply,
    TensorProduct.inner_tmul]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem coordinate_inner (u w : EuclideanSpace ℂ A) :
    bracket u.ofLp w.ofLp = inner ℂ u w := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-- The coordinate predicate also follows from the basis and ray requirements.
The recovered family agrees pointwise, with no relabeling or phase choices. -/
theorem coordinates (v : R → A × A → EuclideanSpace ℂ A) :
    (∃ Q : Maximal R A, Q.state = v) ↔ PaperFamily v := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact (agrees _).mp Q.as_family
  · intro h
    refine ⟨{ vec := fun i x => (v i x).ofLp
              unit := ?_
              ray := ?_
              row := ?_
              col := ?_
              pair := ?_ }, rfl⟩
    · intro i x
      have hx : ‖v i x‖ = 1 := (h.1 i x.1).1.norm_eq_one x.2
      rw [coordinate_inner, inner_self_eq_norm_sq_to_K, hx]
      simp
    · intro i x y z hz
      exact ((agrees v).mpr h).2.2.2 i x y z (PiLp.ext hz)
    · rintro i ⟨r,c⟩ ⟨s,d⟩ hrs hn
      change r = s at hrs
      subst s
      rw [coordinate_inner] at hn
      by_cases hcd : c = d
      · exact Prod.ext rfl hcd
      · exact (hn ((h.1 i r).1.inner_eq_zero hcd)).elim
    · rintro i ⟨r,c⟩ ⟨s,d⟩ hcd hn
      change c = d at hcd
      subst d
      rw [coordinate_inner] at hn
      by_cases hrs : r = s
      · exact Prod.ext hrs rfl
      · exact (hn ((h.2.1 i c).1.inner_eq_zero hrs)).elim
    · intro i j x y hij hi hj
      rw [coordinate_inner] at hi hj
      by_contra hxy
      have H := (h.2.2.1 i j hij).1.inner_eq_zero hxy
      rw [TensorProduct.inner_tmul] at H
      exact mul_ne_zero hi hj H

/-- A direct consequence in the independent formulation with a nondegenerate
threshold, the number of rays made explicit and no repeated array of rays. -/
theorem eventual_exact (r : ℕ) (hr : 2 ≤ r) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n),
        PaperFamily v ∧
        (∀ i x, Module.finrank ℂ (line (v i x)) = 1) ∧
        (∀ i, (Set.range fun x => line (v i x)).ncard = n^2) ∧
        Function.Injective (fun i x => line (v i x)) := by
  obtain ⟨N, hN⟩ := QuantumLatin.eventual_hilbert r hr
  refine ⟨max 2 N, Nat.le_max_left _ _, ?_⟩
  intro n hn
  obtain ⟨v, h⟩ := hN n ((Nat.le_max_right _ _).trans hn)
  have hg : PaperFamily v := (agrees v).mp h
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact (Nat.le_max_left 2 N).trans hn)
  refine ⟨v, hg, dimension_one hg, ?_, distinct_outputs hg⟩
  intro i
  simpa only [Fintype.card_fin] using ray_count hg i

theorem upper_exact [Fintype R] [Nontrivial A] (h : PaperFamily v) :
    2 * Fintype.card R ≤ Fintype.card A - 1 :=
  QuantumLatin.upper ((agrees v).mpr h)

theorem upper_strict_exact [Fintype R] [Nontrivial A] (h : PaperFamily v) :
    5 * Fintype.card R < 2 * (Fintype.card A - 1) :=
  QuantumLatin.upper_strict ((agrees v).mpr h)

theorem upper_rank_exact [Fintype R] [Nontrivial A] (h : PaperFamily v) :
    3 * Fintype.card R ≤ Fintype.card A :=
  QuantumLatin.upper_rank ((agrees v).mpr h)

theorem upper_finite_exact [Fintype R] [Nonempty R] [Nontrivial A] (h : PaperFamily v)
    (k : ℕ) (hk : 2 ≤ k)
    (small : ((Fintype.card A : ℝ) - 1) / Fintype.card R < k + 1) :
    let n := (Fintype.card A : ℝ)
    let r := (Fintype.card R : ℝ)
    let p := (n - 1) / r
    let q := n / (r + 1)
    let C := (k : ℝ) * (p - 1) * (k - 1) / (k + 1 - p)
    n ≤ C / (k - 1 : ℝ) * ((⌈C⌉₊ - 2).choose (k - 2) : ℝ) * (q ^ (k - 1) - 1) := by
  intro n r p q C
  have H := QuantumLatin.upper_finite ((agrees v).mpr h) k hk small
  simpa only [C, n, r, p, q, div_div_eq_mul_div] using H

open scoped Classical
open QuantumLatin.Rank

theorem exact_mass [Fintype R] (h : PaperFamily v) (i : R)
    {d : ℕ} (hd : 1 ≤ d) (W : Submodule ℂ (EuclideanSpace ℂ A))
    (hw : Module.finrank ℂ W = d) (a : EuclideanSpace ℂ A) (ha : a ∈ W) :
    (∑ s with v i s ∈ W, ‖inner ℂ a (v i s)‖ ^ 2) ≤
      ((Fintype.card A : ℝ) / (Fintype.card R + 1)) ^ (d - 1) * ‖a‖ ^ 2 :=
  upper_mass ((agrees v).mpr h) i hd W hw a ha _ (fun _ hs => (Finset.mem_filter.mp hs).2)

theorem exact_plogp [Fintype R] [Nonempty R] [Nontrivial A] (h : PaperFamily v)
    (hl : 1000000 ≤ Real.log (((Fintype.card A : ℝ) - 1) / Fintype.card R)) :
    let p := ((Fintype.card A : ℝ) - 1) / Fintype.card R
    Real.log (Fintype.card A) ≤ p * Real.log p + 300000 * p :=
  upper_plogp ((agrees v).mpr h) hl

def attainable (n : ℕ) : Set ℕ :=
  {r | ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), PaperFamily v}

theorem exact_sizes (n : ℕ) : attainable n = {r : ℕ | M (Fin r) n} := by
  ext r
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨Q,_⟩ := (coordinates v).mpr hv
    exact ⟨Q⟩
  · rintro ⟨Q⟩
    exact ⟨Q.state,(agrees _).mp Q.as_family⟩

theorem exact_greatest {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest (attainable n) (sSup (attainable n)) := by
  rw [exact_sizes]
  exact qmax_greatest hn

theorem exact_max_rank {n : ℕ} (hn : 2 ≤ n) : 3 * sSup (attainable n) ≤ n := by
  rw [exact_sizes]
  exact qmax_rank hn

theorem exact_asymptotic :
    ∀ᶠ n : ℕ in Filter.atTop, ((sSup (attainable n) : ℕ) : ℝ) ≤
      (n : ℝ) / Real.log n *
        (Real.log (Real.log n) - Real.log (Real.log (Real.log n)) + 300001) := by
  simp_rw [exact_sizes]
  exact qmax_asymptotic


theorem effective_exact {r n : ℕ} (hr : 2 ≤ r)
    (hn : 2^20 * (2*r)^100 ≤ n) :
    ∃ v : Fin r → Fin n × Fin n → EuclideanSpace ℂ (Fin n), PaperFamily v := by
  obtain ⟨v,hv⟩ := QuantumLatin.effective_hilbert hr hn
  exact ⟨v, (agrees v).mp hv⟩

theorem lower_exact {n : ℕ} (hn : 2^220 ≤ n) :
    ((n : ℝ) / 2^20) ^ ((100:ℝ)⁻¹) / 4 ≤ ((sSup (attainable n) : ℕ) : ℝ) := by
  rw [exact_sizes]
  exact QuantumLatin.effective_lower hn

theorem pairs_exact {n : ℕ} (hn : 1239 ≤ n) :
    ∃ v : Fin 2 → Fin n × Fin n → EuclideanSpace ℂ (Fin n), PaperFamily v := by
  obtain ⟨v,hv⟩ := QuantumLatin.pairs_hilbert hn
  exact ⟨v, (agrees v).mp hv⟩

theorem short_exact {n : ℕ} (hn : 5639 ≤ n) :
    ∃ v : Fin 2 → Fin n × Fin n → EuclideanSpace ℂ (Fin n), PaperFamily v := by
  obtain ⟨Q⟩ := QuantumLatin.pairs_short n hn
  exact ⟨Q.state, (agrees _).mp Q.as_family⟩

theorem pair_member {n : ℕ} (hn : 1239 ≤ n) : 2 ∈ attainable n :=
  pairs_exact hn

end FormalAudit
-- Inspect the types and axioms of the statements and their prerequisites.
set_option pp.funBinderTypes true in
#print QuantumLatin.IsBasis
#print QuantumLatin.IsFamily
set_option pp.funBinderTypes true in
set_option pp.piBinderTypes true in
#check QuantumLatin.eventual_hilbert
#check QuantumLatin.upper
#print FormalAudit.PaperFamily
set_option pp.funBinderTypes true in
set_option pp.piBinderTypes true in
#check FormalAudit.eventual_exact
#check FormalAudit.coordinates
#check FormalAudit.kronecker
#check FormalAudit.upper_exact
#print axioms QuantumLatin.eventual_hilbert
#print axioms QuantumLatin.upper
#print axioms QuantumLatin.eventual
#print axioms QuantumLatin.Maximal.as_family
#print axioms QuantumLatin.classical_of_factors
#print axioms QuantumLatin.classical_prime
#print axioms QuantumLatin.cycle_three
#print axioms QuantumLatin.cycle
#print axioms QuantumLatin.scale
#print axioms QuantumLatin.adjacent
#print axioms QuantumLatin.arithmetic
#print axioms FormalAudit.agrees
#print axioms FormalAudit.coordinates
#print axioms FormalAudit.phase
#print axioms FormalAudit.tensor_size
#print axioms FormalAudit.kronecker
#print axioms FormalAudit.eventual_exact
#print axioms FormalAudit.upper_exact
#print axioms FormalAudit.upper_strict_exact
#check FormalAudit.upper_rank_exact
#check FormalAudit.upper_finite_exact
#print axioms FormalAudit.upper_rank_exact
#print axioms FormalAudit.upper_finite_exact
#check FormalAudit.exact_mass
#check FormalAudit.exact_plogp
#check FormalAudit.exact_sizes
#check FormalAudit.exact_greatest
#check FormalAudit.exact_max_rank
#check FormalAudit.exact_asymptotic
#check FormalAudit.effective_exact
#check FormalAudit.lower_exact
#print axioms FormalAudit.exact_mass
#print axioms FormalAudit.exact_plogp
#print axioms FormalAudit.exact_sizes
#print axioms FormalAudit.exact_greatest
#print axioms FormalAudit.exact_max_rank
#print axioms FormalAudit.exact_asymptotic
#print axioms FormalAudit.effective_exact
#print axioms FormalAudit.lower_exact
#check FormalAudit.short_exact
#check FormalAudit.pairs_exact
#check FormalAudit.pair_member
#print axioms FormalAudit.short_exact
#print axioms FormalAudit.pairs_exact
#print axioms FormalAudit.pair_member
