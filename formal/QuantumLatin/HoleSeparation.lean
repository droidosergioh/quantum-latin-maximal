module

public import QuantumLatin.HoleMotion

/-!
# Separating several arrays with different local dimensions

A finite family may have arbitrary local alphabets. At most one array
may have fewer than two ordinary positions. That array is placed first,
which permits even a one-dimensional filler. Every other array avoids the
previous rays and all coordinate axes in the ambient space.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin.Hole

open scoped Classical

variable {G X Y : Type}

def axis (g : G) : G → ℂ := fun a => if a = g then 1 else 0

/-- An embedded vector avoiding the coordinate axes cannot lie in a
one-dimensional extra subspace. -/
theorem ordinary_of_avoids [Fintype Y] (hy : Fintype.card Y = 1) {v : X ⊕ Y → ℂ}
    (h : ∀ (a : X ⊕ Y) (z : ℂ), v ≠ z • axis a) : ordinary v ≠ 0 := by
  obtain ⟨e, he⟩ := Fintype.card_eq_one_iff.mp hy
  intro hv
  apply h (.inr e) (v (.inr e))
  funext a
  cases a with
  | inl a => simpa [axis, ordinary] using congrFun hv a
  | inr b => rw [he b]; simp [axis]

private theorem reverse_ray {A : Type} {e : A ↪ G} {v : A → ℂ} {w : G → ℂ}
    {z : ℂ} (hv : v ≠ 0) (h : pad e v = z • w) : w = z⁻¹ • pad e v := by
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at h
    apply hv
    funext a
    simpa only [pad_apply, Pi.zero_apply] using congrFun h (e a)
  rw [h, inv_smul_smul₀ hz]

variable {B R : Type} {A E : B → Type}
  [∀ b, Fintype (A b)] [∀ b, Fintype (E b)]

/-- Ray conditions on the family of blocks already inserted. -/
structure Separated (e : ∀ b, R → (A b ⊕ E b ↪ G))
    (T : ∀ b, Incomplete R (A b) (E b)) (done : B → Prop) : Prop where
  ray : ∀ b c, done b → done c → ∀ i x y (z : ℂ), Present x → Present y →
    pad (e b i) ((T b).vec i x) = z • pad (e c i) ((T c).vec i y) → b = c
  avoids : ∀ b, done b → Nontrivial (A b) → ∀ i x, Present x → ∀ (a : G) (z : ℂ),
    pad (e b i) ((T b).vec i x) ≠ z • axis a

namespace Separated

variable {e : ∀ b, R → (A b ⊕ E b ↪ G)} {T : ∀ b, Incomplete R (A b) (E b)}
  {done next : B → Prop}

theorem restrict (H : Separated e T done) (h : ∀ b, next b → done b) : Separated e T next :=
  ⟨fun b c hb hc => H.ray b c (h b hb) (h c hc), fun b hb => H.avoids b (h b hb)⟩

/-- All current entries can be listed, including unused blank entries,
since `Incomplete.avoid` puts constraints only on the new filled cells. -/
private def forbidden (e : ∀ b, R → (A b ⊕ E b ↪ G))
    (T : ∀ b, Incomplete R (A b) (E b)) (i : R) :
    (Σ b, Cell (A b) (E b)) ⊕ G → G → ℂ
  | .inl ⟨b, x⟩ => pad (e b i) ((T b).vec i x)
  | .inr a => axis a

theorem insert [Finite B] [Finite G] (H : Separated e T done) (b : B)
    [Nontrivial (A b)] :
    ∃ S : ∀ c, Incomplete R (A c) (E c), Separated e S (fun c => c = b ∨ done c) := by
  obtain ⟨U, hU⟩ := (T b).avoid (e b) (forbidden e T)
  refine ⟨Function.update T b U, ?_, ?_⟩
  · intro c d hc hd i x y z hx hy he
    by_cases hcb : c = b
    · subst c
      by_cases hdb : d = b
      · exact hdb.symm
      · rw [Function.update_self, Function.update_of_ne hdb] at he
        exact (hU i x hx (.inl ⟨d, y⟩) z he).elim
    · by_cases hdb : d = b
      · subst d
        rw [Function.update_self, Function.update_of_ne hcb] at he
        exact (hU i y hy (.inl ⟨c, x⟩) z⁻¹ (reverse_ray ((T c).ne_zero i hx) he)).elim
      · rw [Function.update_of_ne hcb, Function.update_of_ne hdb] at he
        exact H.ray c d (hc.resolve_left hcb) (hd.resolve_left hdb) i x y z hx hy he
  · intro c hc hnt i x hx a z
    by_cases hcb : c = b
    · subst c
      rw [Function.update_self]
      exact hU i x hx (.inr a) z
    · rw [Function.update_of_ne hcb]
      exact H.avoids c (hc.resolve_left hcb) hnt i x hx a z

end Separated

/-- Simultaneous separation, independently for every output index. -/
theorem distinguish [Finite B] [Finite G] (e : ∀ b, R → (A b ⊕ E b ↪ G))
    (T : ∀ b, Incomplete R (A b) (E b))
    (small : ∀ b c, ¬ Nontrivial (A b) → ¬ Nontrivial (A c) → b = c) :
    ∃ S : ∀ b, Incomplete R (A b) (E b), Separated e S (fun _ => True) := by
  let := Fintype.ofFinite B
  suffices h : ∀ s : Finset B, ∃ S : ∀ b, Incomplete R (A b) (E b),
      Separated e S (fun b => b ∈ s ∨ ¬ Nontrivial (A b)) by
    obtain ⟨S, hS⟩ := h Finset.univ
    exact ⟨S, hS.restrict (fun b _ => Or.inl (Finset.mem_univ b))⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨T, ?_, ?_⟩
    · intro b c hb hc
      exact fun _ _ _ _ _ _ _ => small b c (hb.resolve_left (Finset.notMem_empty _))
        (hc.resolve_left (Finset.notMem_empty _))
    · intro b hb hnt
      exact ((hb.resolve_left (Finset.notMem_empty _)) hnt).elim
  | @insert b s _ ih =>
    obtain ⟨S, hS⟩ := ih
    by_cases hb : Nontrivial (A b)
    · obtain ⟨U, hU⟩ := hS.insert b
      refine ⟨U, hU.restrict ?_⟩
      intro c hc
      simpa only [Finset.mem_insert, or_assoc] using hc
    · refine ⟨S, hS.restrict ?_⟩
      intro c hc
      rcases hc with h | h
      · rcases Finset.mem_insert.mp h with rfl | hs
        · exact .inr hb
        · exact .inl hs
      · exact .inr h

end QuantumLatin.Hole
