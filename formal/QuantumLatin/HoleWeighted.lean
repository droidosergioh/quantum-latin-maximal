module

public import QuantumLatin.HoleLayout
public import Mathlib.Data.Fintype.Sigma

/-!
# The general weighted construction

For each value of the spare master coordinate there is a separate
extra alphabet of arbitrary finite size. This includes empty alphabets.
No complete family at the ordinary size is used unless a weight is zero.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin

namespace Hole

variable {R K A : Type}

namespace Coord

/-- The extra symbol `none` in the output index labels the spare coordinate. -/
def keep : Coord R → Coord (Option R)
  | .row => .row
  | .col => .col
  | .out i => .out (some i)

theorem keep_injective : Function.Injective (keep (R := R)) := by
  intro i j
  cases i <;> cases j <;> simp [keep]

theorem keep_ne (i : Coord R) : keep i ≠ .out none := by cases i <;> simp [keep]

/-- At an extra position use the spare coordinate instead of the original one. -/
def read {E : Type} (i : Coord R) : A ⊕ E → Coord (Option R)
  | .inl _ => keep i
  | .inr _ => .out none

theorem read_ne {E : Type} {i j : Coord R} (h : i ≠ j) {u v : A ⊕ E}
    (p : Present (u,v)) : read i u ≠ read j v := by
  cases u <;> cases v
  · exact keep_injective.ne h
  · exact keep_ne i
  · exact (keep_ne j).symm
  · exact (p ⟨trivial, trivial⟩).elim

end Coord

def group (A : Type) (k : K) : A ↪ K × A :=
  ⟨fun a => (k,a), fun _ _ h => congrArg Prod.snd h⟩

def fiber (E : K → Type) (k : K) : E k ↪ Σ k, E k :=
  ⟨Sigma.mk k, fun _ _ h => by cases h; rfl⟩

namespace Weight

variable (L : Latin (Option R) K) (A : Type) (E : K → Type)

def place (b : K × K) (i : Coord R) :
    A ⊕ E (L.sym none b) ↪ (K × A) ⊕ (Σ k, E k) :=
  (group A (Coord.label L b i.keep)).sumMap (fiber E (L.sym none b))

theorem shared {b c : K × K} {i : Coord R} {u : A ⊕ E (L.sym none b)}
    {v : A ⊕ E (L.sym none c)} (h : place L A E b i u = place L A E c i v) :
    Coord.label L b (i.read u) = Coord.label L c (i.read u) := by
  cases u <;> cases v
  · exact congrArg Prod.fst (Sum.inl.inj h)
  · cases h
  · cases h
  · exact congrArg Sigma.fst (Sum.inr.inj h)

/-- The extra coordinates are a dependent sum over the master symbols. -/
def layout [Finite K] :
    Layout R (fun _ : K × K => A) (fun b => E (L.sym none b)) (K × A) (Σ k, E k) where
  place := place L A E
  valid b i j _ u v h := by cases u <;> cases v <;> exact h
  disjoint b c i j hij u v u' v' h _ hu hv :=
    Coord.determine L (Coord.read_ne hij h) (shared L A E hu) (shared L A E hv)
  cover := by
    rintro ⟨⟨k,a⟩ | ⟨s,e⟩, ⟨l,a'⟩ | ⟨t,f⟩⟩ hg
    · exact ⟨(k,l), (.inl a, .inl a'), present_left _ _, rfl⟩
    · have inj : Function.Injective (fun l => L.sym none (k,l)) :=
        fun x y h => congrArg Prod.snd (L.row none (k,x) (k,y) rfl h)
      obtain ⟨l, rfl⟩ := Finite.surjective_of_injective inj t
      exact ⟨(k,l), (.inl a, .inr f), present_left _ _, rfl⟩
    · have inj : Function.Injective (fun k => L.sym none (k,l)) :=
        fun x y h => congrArg Prod.fst (L.col none (x,l) (y,l) rfl h)
      obtain ⟨k, rfl⟩ := Finite.surjective_of_injective inj s
      exact ⟨(k,l), (.inr e, .inl a'), present_right _ _, rfl⟩
    · exact (hg ⟨trivial, trivial⟩).elim

include L

/-- Alphabet form of the weighted construction. -/
theorem assemble [Fintype K] [Fintype A] [Nontrivial A] [∀ k, Fintype (E k)]
    (Q : ∀ k, Incomplete R A (E k)) : Nonempty (Incomplete R (K × A) (Σ k, E k)) :=
  (layout L A E).assemble (fun b => Q (L.sym none b)) (fun _ => inferInstance)

end Weight
end Hole

variable {R K : Type} {m k : ℕ}

/-- The weighted rule for any finite nonempty master alphabet. -/
theorem I.weighted_on [Fintype K] [Nonempty K] (master : Latin (Option R) K)
    (d : K → ℕ) (input : ∀ a, I R m (d a)) :
    I R (m * Fintype.card K) (∑ a, d a) := by
  have hm := (input (Classical.arbitrary K)).1
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; exact hm)
  obtain ⟨Q⟩ := Hole.Weight.assemble master (Fin m) (fun a => Fin (d a))
    (fun a => (input a).2.some)
  exact Q.certify (hm.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos))
    (by simp [Fintype.card_prod, Nat.mul_comm]) (by simp [Fintype.card_sigma])

/-- Theorem t:weight. There is one input per weight, with no additional
zero-weight hypothesis. All the weights may be positive. -/
theorem I.weighted (hk : 0 < k) (master : C (Option R) k)
    (d : Fin k → ℕ) (input : ∀ a, I R m (d a)) :
    I R (m * k) (∑ a, d a) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [Fintype.card_fin] using I.weighted_on master.some d input

end QuantumLatin
