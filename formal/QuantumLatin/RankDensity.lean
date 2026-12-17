module

public import QuantumLatin.RankLocal

/-!
# A simultaneous dimension bound for all subsets of cells

We work modulo a subspace `V` without choosing quotient coordinates.
The projected dimension is `dim (V + W) - dim V`. The analogous
increment for matrices uses the space of matrices with image in `V`.
-/

@[expose] public section
noncomputable section

namespace QuantumLatin.Rank
open Finset Submodule Module

variable {A R : Type} [Fintype A] {v : R → A × A → Space A}

def cellSpan (x : A × A → Space A) (U : Finset (A × A)) : Submodule ℂ (Space A) :=
  span ℂ (x '' (U : Set (A × A)))

omit [Fintype A] in
lemma cell_mem {x : A × A → Space A} {U : Finset (A × A)} {s : A × A} (hs : s ∈ U) :
    x s ∈ cellSpan x U :=
  subset_span (Set.mem_image_of_mem x (show s ∈ (U : Set (A × A)) from hs))

omit [Fintype A] in
lemma cellSpan_mono {x : A × A → Space A} {U T : Finset (A × A)} (h : U ⊆ T) :
    cellSpan x U ≤ cellSpan x T :=
  span_mono (Set.image_mono (show (U : Set (A × A)) ⊆ T from h))

lemma cellSpan_dim_le {x : A × A → Space A} {U : Finset (A × A)}
    {W : Submodule ℂ (Space A)} (h : ∀ s ∈ U, x s ∈ W) :
    finrank ℂ (cellSpan x U) ≤ finrank ℂ W := by
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  exact h _ hs

/-- Dimension of the cell span after projection along `V`. -/
def projectedDim (x : A × A → Space A) (V : Submodule ℂ (Space A)) (U : Finset (A × A)) :=
  finrank ℂ (V ⊔ cellSpan x U : Submodule ℂ (Space A)) - finrank ℂ V

lemma projectedDim_add (x : A × A → Space A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) :
    projectedDim x V U + finrank ℂ (V ⊓ cellSpan x U : Submodule ℂ (Space A)) =
      finrank ℂ (cellSpan x U) := by
  have H := finrank_sup_add_finrank_inf_eq V (cellSpan x U)
  have hl := finrank_mono (show V ≤ V ⊔ cellSpan x U from le_sup_left)
  unfold projectedDim
  omega

lemma projectedDim_le (x : A × A → Space A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) : projectedDim x V U ≤ finrank ℂ (cellSpan x U) :=
  (Nat.le_add_right _ _).trans (projectedDim_add x V U).le

lemma projectedDim_mono {x : A × A → Space A} {V : Submodule ℂ (Space A)}
    {U T : Finset (A × A)} (h : U ⊆ T) :
    projectedDim x V U ≤ projectedDim x V T :=
  Nat.sub_le_sub_right (finrank_mono (sup_le_sup_left (cellSpan_mono h) V)) _

lemma projectedDim_pos {x : A × A → Space A} {V : Submodule ℂ (Space A)}
    {U : Finset (A × A)} (hu : U.Nonempty) (hx : ∀ s ∈ U, x s ∉ V) :
    0 < projectedDim x V U := by
  obtain ⟨s,hs⟩ := hu
  apply Nat.sub_pos_of_lt
  apply finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge le_sup_left fun ht => hx s hs (ht (mem_sup_right (cell_mem hs)))

/-- Apply a flattened matrix to one of the vectors of the row basis. -/
def columnAction (x : A × A → Space A) (e a : A) : (A × A → ℂ) →ₗ[ℂ] Space A where
  toFun F := ∑ b, F (b,a) • x (e,b)
  map_add' F G := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' z F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

lemma columnAction_proj (h : IsFamily v) (i : R) (e a : A) (s : A × A) :
    columnAction (v i) e a ((projectors (v i) e).col s) =
      inner ℂ (v i s) (v i (e,a)) • v i s := by
  obtain ⟨B,hB⟩ := h.1 i e
  have H := B.sum_repr' (v i s)
  rw [hB] at H
  refine Eq.trans ?_ (congrArg (fun z => inner ℂ (v i s) (v i (e,a)) • z) H)
  dsimp only
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro b _
  rw [proj_col, mul_comm, mul_smul]

def supported (x : A × A → Space A) (e : A) (V : Submodule ℂ (Space A)) :
    Submodule ℂ (A × A → ℂ) :=
  span ℂ (Set.range (projectors x e).col) ⊓ ⨅ a, V.comap (columnAction x e a)

private lemma supported_mono {x : A × A → Space A} {e : A} {V W : Submodule ℂ (Space A)}
    (h : V ≤ W) : supported x e V ≤ supported x e W :=
  inf_le_inf le_rfl (iInf_mono fun _ => comap_mono h)

def enlarged (x : A × A → Space A) (e : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) :=
  supported x e V ⊔ span ℂ ((projectors x e).col '' (U : Set (A × A)))

/-- Dimension added by the projectors after allowing all matrices in
their full span whose images are contained in `V`. -/
def matrixIncrement (x : A × A → Space A) (e : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) :=
  finrank ℂ (enlarged x e V U) - finrank ℂ (supported x e V)

private lemma enlarged_le (h : IsFamily v) (i : R) (e : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) :
    enlarged (v i) e V U ≤ supported (v i) e (V ⊔ cellSpan (v i) U) := by
  apply sup_le (supported_mono le_sup_left)
  apply span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨subset_span (Set.mem_range_self _), (mem_iInf _).mpr (fun a => ?_)⟩
  rw [mem_comap, columnAction_proj h]
  exact mem_sup_right ((cellSpan _ _).smul_mem _ (cell_mem hs))

/-- The simultaneous bound (hered). It suffices to maximize over spans
of subsets of cells, since adjoining any cell span preserves that class. -/
theorem hereditary (h : IsFamily v) (i : R) (e : A) (H : ℝ) :
    ∃ V : Submodule ℂ (Space A),
      H * finrank ℂ V ≤ ((projectors (v i) e).rank : ℝ) ∧
      ∀ U, (matrixIncrement (v i) e V U : ℝ) ≤ H * projectedDim (v i) V U := by
  classical
  let L := supported (v i) e
  let f (S : Finset (A × A)) :=
    (finrank ℂ (L (cellSpan (v i) S)) : ℝ) - H * finrank ℂ (cellSpan (v i) S)
  obtain ⟨S,_,hS⟩ := exists_max_image univ f univ_nonempty
  let V := cellSpan (v i) S
  refine ⟨V, ?_, ?_⟩
  · have h0 : 0 ≤ f ∅ := by
      unfold f cellSpan
      rw [Finset.coe_empty, Set.image_empty, span_empty, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
      exact Nat.cast_nonneg _
    have hb : finrank ℂ (L V) ≤ (projectors (v i) e).rank := by
      rw [← Matrix.finrank_span_range_col]
      exact finrank_mono inf_le_left
    have H0 : 0 ≤ (finrank ℂ (L V) : ℝ) - H * finrank ℂ V :=
      h0.trans (hS _ (mem_univ _))
    exact (sub_nonneg.mp H0).trans (Nat.cast_le.mpr hb)
  intro U
  have HM := hS (S ∪ U) (mem_univ _)
  have he : cellSpan (v i) (S ∪ U) = V ⊔ cellSpan (v i) U := by
    simp only [V, cellSpan, coe_union, Set.image_union, span_union]
  unfold f at HM
  rw [he] at HM
  have hM : (finrank ℂ (L (V ⊔ cellSpan (v i) U)) : ℝ) -
      H * finrank ℂ (V ⊔ cellSpan (v i) U : Submodule ℂ (Space A)) ≤
      finrank ℂ (L V) - H * finrank ℂ V := HM
  have hL : (finrank ℂ (enlarged (v i) e V U) : ℝ) ≤ finrank ℂ (L (V ⊔ cellSpan (v i) U)) :=
    Nat.cast_le.mpr (finrank_mono (enlarged_le h i e V U))
  unfold matrixIncrement projectedDim
  rw [Nat.cast_sub (finrank_mono (show L V ≤ enlarged (v i) e V U from le_sup_left)),
    Nat.cast_sub (finrank_mono (show V ≤ V ⊔ cellSpan (v i) U from le_sup_left))]
  linarith

/-- A linear map can add at most as many output dimensions modulo `V` as
the number of new input dimensions. -/
private lemma image_increase {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (f : E →ₗ[ℂ] F) {X Y : Submodule ℂ E} {V W : Submodule ℂ F}
    (hy : Y ≤ X) (hV : Y.map f ≤ V) (hW : W ≤ X.map f) :
    finrank ℂ (V ⊔ W : Submodule ℂ F) + finrank ℂ Y ≤ finrank ℂ V + finrank ℂ X := by
  obtain ⟨Z,hz⟩ := Y.exists_isCompl
  let B := Z ⊓ X
  have he : Y ⊔ B = X := by
    rw [show B = Z ⊓ X from rfl, ← sup_inf_assoc_of_le Z hy, hz.sup_eq_top, top_inf_eq]
  have hdis : Disjoint Y B := hz.disjoint.mono_right inf_le_left
  have hb := finrank_sup_add_finrank_inf_eq Y B
  rw [he, hdis.eq_bot, finrank_bot] at hb
  have hsub : V ⊔ W ≤ V ⊔ B.map f := by
    refine sup_le le_sup_left (hW.trans ?_)
    rw [← he, Submodule.map_sup]
    exact sup_le_sup_right hV _
  have hm := finrank_mono hsub
  have H := finrank_sup_add_finrank_inf_eq V (B.map f)
  have := finrank_map_le f B
  omega

variable [DecidableEq A]

lemma hit_span_le_map (h : IsFamily v) (i : R) (e a : A) (U : Finset (A × A))
    {X : Submodule ℂ (A × A → ℂ)} (hx : ∀ s ∈ U, (projectors (v i) e).col s ∈ X) :
    cellSpan (v i) (hits (v i) e a U) ≤ X.map (columnAction (v i) e a) := by
  apply span_le.mpr
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨hm,ha⟩ := mem_filter.mp hs
  have hn : inner ℂ (v i s) (v i (e,a)) ≠ 0 := mt inner_eq_zero_symm.mp (mem_supp.mp ha)
  apply ((X.map (columnAction (v i) e a)).smul_mem_iff hn).mp
  exact ⟨_, hx s hm, columnAction_proj h i e a s⟩

/-- One step of (triangular). Iterating this inequality telescopes for
an arbitrary sequence of groups. -/
theorem triangular (h : IsFamily v) (i : R) (e a : A) (V : Submodule ℂ (Space A))
    (U : Finset (A × A)) :
    projectedDim (v i) V (hits (v i) e a U) +
      matrixIncrement (v i) e V (U \ hits (v i) e a U) ≤ matrixIncrement (v i) e V U := by
  let P := (projectors (v i) e).col
  let f := columnAction (v i) e a
  let T := hits (v i) e a U
  let L := supported (v i) e V
  let X := enlarged (v i) e V U
  let Y := enlarged (v i) e V (U \ T)
  have hy : Y ≤ X := sup_le_sup_left
    (span_mono (Set.image_mono (show (↑(U \ T) : Set (A × A)) ⊆ U from sdiff_subset))) L
  have hV : Y.map f ≤ V := by
    apply map_le_iff_le_comap.mpr
    apply sup_le
    · exact fun _ ht => (mem_iInf _).mp ht.2 a
    apply span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hs
    have hz : inner ℂ (v i s) (v i (e,a)) = 0 := by
      apply inner_eq_zero_symm.mp
      exact not_ne_iff.mp fun he => hn (mem_filter.mpr ⟨hm,mem_supp.mpr he⟩)
    change columnAction (v i) e a (P s) ∈ V
    rw [columnAction_proj h, hz, zero_smul]
    exact V.zero_mem
  have hx (s) (hs : s ∈ U) : P s ∈ X :=
    mem_sup_right (subset_span (Set.mem_image_of_mem P (show s ∈ (U : Set (A × A)) from hs)))
  have H := image_increase f hy hV (hit_span_le_map h i e a U hx)
  change finrank ℂ (V ⊔ cellSpan (v i) T : Submodule ℂ (Space A)) + finrank ℂ Y ≤
    finrank ℂ V + finrank ℂ X at H
  have hm := finrank_mono (show L ≤ Y from le_sup_left)
  have hn := finrank_mono (show V ≤ V ⊔ cellSpan (v i) T from le_sup_left)
  change finrank ℂ (V ⊔ cellSpan (v i) T : Submodule ℂ (Space A)) - finrank ℂ V +
    (finrank ℂ Y - finrank ℂ L) ≤ finrank ℂ X - finrank ℂ L
  omega

end QuantumLatin.Rank
