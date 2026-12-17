module

public import QuantumLatin.Tile

/-!
# Orthogonal coordinate groups

The global alphabet consists of ordinary groups indexed by `K`, together
with one extra coordinate for each selected symbol of the last classical
square. The embedding `e` records this selection.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin
namespace Assembly

abbrev Place (K A E : Type) := (K × A) ⊕ E

variable {K A E : Type}
open scoped Classical

def paste (e : E ↪ K) (l h : K) (v : Option A → ℂ) : Place K A E → ℂ
  | .inl (k,a) => if k = l then v (some a) else 0
  | .inr u => if e u = h then v none else 0

def fill (K A : Type) (v : E → ℂ) : Place K A E → ℂ
  | .inl _ => 0
  | .inr u => v u

variable {e : E ↪ K} {l l' h h' : K} {v w : Option A → ℂ} {f g : E → ℂ}

theorem paste_left (hn : ordinary v ≠ 0) (z : ℂ)
    (H : ∀ a, paste e l h v a = z * paste e l' h' w a) :
    l = l' ∧ ordinary v = z • ordinary w := by
  by_cases eq : l = l'
  · subst l'
    refine ⟨rfl, funext fun a => ?_⟩
    simpa [paste, ordinary] using H (.inl (l,a))
  · apply False.elim
    apply hn
    funext a
    simpa [paste, ordinary, eq] using H (.inl (l,a))

theorem paste_cancel (hv : v none ≠ 0 → h ∈ Set.range e)
    (hw : w none ≠ 0 → h ∈ Set.range e) (z : ℂ)
    (H : ∀ a, paste e l h v a = z * paste e l h w a) :
    ∀ a, v a = z * w a := by
  rintro (_|a)
  · by_cases hh : h ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hh
      simpa [paste] using H (.inr u)
    · rw [not_ne_iff.mp (mt hv hh), not_ne_iff.mp (mt hw hh), mul_zero]
  · simpa [paste] using H (.inl (l,a))

theorem paste_ne_fill (hn : ordinary v ≠ 0) (z : ℂ)
    (H : ∀ a, paste e l h v a = z * fill K A f a) : False := by
  apply hn
  funext a
  simpa [paste, fill, ordinary] using H (.inl (l,a))

theorem fill_ne_paste (hn : f ≠ 0) (hv : ordinary v ≠ 0) (z : ℂ)
    (H : ∀ a, fill K A f a = z * paste e l h v a) : False := by
  by_cases hz : z = 0
  · apply hn
    funext u
    simpa [fill, hz] using H (.inr u)
  · apply hv
    funext a
    simpa [fill, paste, ordinary, hz] using (H (.inl (l,a))).symm

variable [Fintype K] [Fintype A] [Fintype E]

theorem paste_dot (hv : v none ≠ 0 → h ∈ Set.range e) :
    bracket (paste e l h v) (paste e l h w) = bracket v w := by
  rw [bracket_option v w, add_comm, bracket, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · simp [paste, ordinary, bracket]
    · intro k _ hkl
      simp [paste, hkl]
  · by_cases hh : h ∈ Set.range e
    · obtain ⟨u, rfl⟩ := hh
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · simp [paste]
      · intro t _ htu
        simp [paste, e.injective.ne htu]
    · have h0 := not_ne_iff.mp (mt hv hh)
      simp [paste, h0]

theorem fill_dot : bracket (fill K A f) (fill K A g) = bracket f g := by
  simp [bracket, Fintype.sum_sum_type, fill]

theorem paste_overlap (H : bracket (paste e l h v) (paste e l' h' w) ≠ 0) :
    l = l' ∨ (h = h' ∧ v none ≠ 0) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero H
  obtain ⟨hv, hw⟩ := mul_ne_zero_iff.mp ha
  rw [star_ne_zero] at hv
  rcases a with ⟨k,a⟩ | u
  · left
    by_cases hk : k = l
    · subst k
      by_contra hl
      simp [paste, hl] at hw
    · simp [paste, hk] at hv
  · right
    by_cases he : e u = h
    · subst h
      by_cases he' : e u = h'
      · exact ⟨he', by simpa [paste] using hv⟩
      · simp [paste, he'] at hw
    · simp [paste, he] at hv

theorem fill_overlap (H : bracket (paste e l h v) (fill K A f) ≠ 0) : v none ≠ 0 := by
  intro hn
  apply H
  simp [bracket, Fintype.sum_sum_type, paste, fill, hn]

theorem overlap_fill (H : bracket (fill K A f) (paste e l h v) ≠ 0) : v none ≠ 0 := by
  apply fill_overlap (e := e) (l := l) (h := h) (f := f)
  rw [← bracket_star, star_ne_zero]
  exact H

end Assembly
end QuantumLatin
