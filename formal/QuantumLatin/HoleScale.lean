module

public import QuantumLatin.HoleWeighted

/-! # Scaling an incomplete array without an additional master square -/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole.Scale

variable {R K : Type} (A E : Type)

def place (k : K) : A ⊕ E ↪ (K × A) ⊕ (K × E) :=
  (group A k).sumMap (group E k)

theorem shared {k l : K} {u v : A ⊕ E} (h : place A E k u = place A E l v) : k = l := by
  cases u <;> cases v
  · exact congrArg Prod.fst (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Prod.fst (Sum.inr.inj h)

/-- Each symbol has both its ordinary and its extra group. -/
def layout (L : Latin R K) :
    Layout R (fun _ : K × K => A) (fun _ => E) (K × A) (K × E) where
  place b i := place A E (Coord.label L b i)
  valid b i j _ u v h := by cases u <;> cases v <;> exact h
  disjoint _ _ _ _ hij _ _ _ _ _ _ h k := Coord.determine L hij (shared A E h) (shared A E k)
  cover := by
    rintro ⟨⟨k,a⟩ | ⟨k,e⟩, ⟨l,c⟩ | ⟨l,f⟩⟩ hg
    · exact ⟨(k,l), (.inl a, .inl c), present_left _ _, rfl⟩
    · exact ⟨(k,l), (.inl a, .inr f), present_left _ _, rfl⟩
    · exact ⟨(k,l), (.inr e, .inl c), present_right _ _, rfl⟩
    · exact (hg ⟨trivial, trivial⟩).elim

end Hole.Scale

variable {R : Type} {m d k : ℕ}

/-- The scaling rule of the manuscript needs just `C R k`, including for
positive holes. -/
theorem I.scale (Q : I R m d) (hk : 0 < k) (L : C R k) : I R (k * m) (k * d) := by
  have large : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; exact Q.1)
  obtain ⟨T⟩ := (Hole.Scale.layout (Fin m) (Fin d) L.some).assemble
    (fun _ => Q.2.some) (fun _ => large)
  exact T.certify (Q.1.trans (Nat.le_mul_of_pos_left _ hk))
    (by simp [Fintype.card_prod]) (by simp [Fintype.card_prod])

theorem M.scale_classical (Q : M R m) (hm : 2 ≤ m) (hk : 0 < k) (L : C R k) :
    M R (k * m) := by
  have T := (Q.incomplete hm).scale hk L
  rw [Nat.mul_zero] at T
  exact T.complete

end QuantumLatin
