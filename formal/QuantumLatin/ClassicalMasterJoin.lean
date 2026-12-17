module

public import QuantumLatin.ClassicalMasterCore

/-!
# Assembly over a classical master

Retain the master square coordinates and use the two input coordinates
as selectors. At a given master word the local alphabet consists of A and
at most one extra symbol of each kind. The extra constant words are
omitted. A separate filler supplies the pairs internal to each kind.
-/

@[expose] public section

noncomputable section
namespace QuantumLatin.ClassicalMaster

variable {I A K S T : Type}

/-- Ordinary positions and the two disjoint extra alphabets. -/
abbrev Place (A K S T : Type) := (A × K) ⊕ (S ⊕ T)

/-- Only the extra symbols selected by the two master inputs are available. -/
abbrev Extra (f : S ↪ K) (g : T ↪ K) (u : K × K) :=
  {s : S // f s = u.1} ⊕ {t : T // g t = u.2}

abbrev Cell (A : Type) (f : S ↪ K) (g : T ↪ K) (u : K × K) :=
  (A ⊕ Extra f g u) × (A ⊕ Extra f g u)

variable (L : Latin I K) (f : S ↪ K) (g : T ↪ K)

/-- The master coordinate whose value is specified by a global symbol. -/
def key (i : I) : Place A K S T → Coord I
  | .inl _ => some (some i)
  | .inr (.inl _) => none
  | .inr (.inr _) => some none

def value : Place A K S T → K
  | .inl a => a.2
  | .inr (.inl s) => f s
  | .inr (.inr t) => g t

def put (u : K × K) (i : I) : A ⊕ Extra f g u → Place A K S T
  | .inl a => .inl (a, L.sym i u)
  | .inr (.inl s) => .inr (.inl s.val)
  | .inr (.inr t) => .inr (.inr t.val)

theorem put_injective (u : K × K) (i : I) :
    Function.Injective (put (A := A) L f g u i) := by
  rintro (a | (s | t)) (b | (s' | t')) h <;> simp [put] at h
  · exact congrArg Sum.inl h
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)

theorem recover (u : K × K) (i : I) (a : A ⊕ Extra f g u) :
    (table L).read (key i (put L f g u i a)) u = value f g (put L f g u i a) := by
  rcases a with a | (s | t)
  · rfl
  · exact s.property.symm
  · exact t.property.symm

theorem put_exists (u : K × K) (i : I) (a : Place A K S T)
    (h : (table L).read (key i a) u = value f g a) :
    ∃ z, put L f g u i z = a := by
  rcases a with ⟨a,k⟩ | (s | t)
  · exact ⟨.inl a, congrArg Sum.inl (Prod.ext rfl h)⟩
  · exact ⟨.inr (.inl ⟨s,h.symm⟩), rfl⟩
  · exact ⟨.inr (.inr ⟨t,h.symm⟩), rfl⟩

/-- At distinct output coordinates, equal keys within a block require
two copies of the very same extra symbol. -/
theorem same_key {u : K × K} {i j : I} (hij : i ≠ j) (a b : A ⊕ Extra f g u)
    (h : key i (put L f g u i a) = key j (put L f g u j b)) :
    ∃ e, a = .inr e ∧ b = .inr e := by
  rcases a with a | (s | t) <;> rcases b with b | (s' | t') <;> simp [put, key, hij] at h
  · have eq : s' = s := Subtype.ext (f.injective (s'.property.trans s.property.symm))
    exact ⟨.inl s, rfl, congrArg (Sum.inr ∘ Sum.inl) eq⟩
  · have eq : t' = t := Subtype.ext (g.injective (t'.property.trans t.property.symm))
    exact ⟨.inr t, rfl, congrArg (Sum.inr ∘ Sum.inr) eq⟩

variable (N : ∀ u, Normal I A (Extra f g u))

def placed (u : K × K) (x : Cell A f g u) (i : I) : Place A K S T :=
  put L f g u i ((N u).read i x)

def retained (u : K × K) (x : Cell A f g u) : Prop :=
  ¬ ∃ e : Extra f g u, ∀ i, (N u).read i x = .inr e

theorem keys_ne {u : K × K} {x : Cell A f g u} (live : retained f g N u x)
    {i j : I} (hij : i ≠ j) :
    key i (placed L f g N u x i) ≠ key j (placed L f g N u x j) := by
  intro h
  obtain ⟨e, hi, hj⟩ := same_key L f g hij ((N u).read i x) ((N u).read j x) h
  obtain ⟨y, hy⟩ := (N u).diagonal e
  have eq := (N u).det i j x y hij (hi.trans (hy i).symm) (hj.trans (hy j).symm)
  exact live ⟨e, eq.symm ▸ hy⟩

theorem placed_cover [Finite K] [Finite A] [Finite S] [Finite T]
    {i j : I} (hij : i ≠ j) (a b : Place A K S T) (hk : key i a ≠ key j b) :
    ∃ u x, retained f g N u x ∧ placed L f g N u x i = a ∧ placed L f g N u x j = b := by
  obtain ⟨u, hi, hj⟩ := (table L).cover hk (value f g a) (value f g b)
  obtain ⟨c, rfl⟩ := put_exists L f g u i a hi
  obtain ⟨d, rfl⟩ := put_exists L f g u j b hj
  obtain ⟨x, cx, dx⟩ := (N u).toTable.cover hij c d
  refine ⟨u, x, ?_, congrArg (put L f g u i) cx, congrArg (put L f g u j) dx⟩
  rintro ⟨e, he⟩
  apply hk
  rw [← cx, ← dx, he i, he j]
  cases e <;> rfl

theorem placed_unique {u v : K × K} {x : Cell A f g u} {y : Cell A f g v}
    (live : retained f g N u x) {i j : I} (hij : i ≠ j)
    (hi : placed L f g N u x i = placed L f g N v y i)
    (hj : placed L f g N u x j = placed L f g N v y j) :
    placed L f g N u x = placed L f g N v y := by
  have read_eq (k : I) (e : placed L f g N u x k = placed L f g N v y k) :
      (table L).read (key k (placed L f g N u x k)) u =
        (table L).read (key k (placed L f g N u x k)) v := by
    calc
      _ = value f g (placed L f g N u x k) := recover L f g u k _
      _ = _ := by rw [e]; exact (recover L f g v k _).symm
  have eq := (table L).det _ _ u v (keys_ne L f g N live hij) (read_eq i hi) (read_eq j hj)
  subst v
  have ex := (N u).det i j x y hij (put_injective L f g u i hi) (put_injective L f g u j hj)
  exact congrArg (placed L f g N u) ex

variable (F : Table I S) (G : Table I T)

/-- Only internal pairs of the same extra kind use a filler. -/
inductive Word : (I → Place A K S T) → Prop
  | block (u : K × K) (x : Cell A f g u) (live : retained f g N u x) :
    Word (placed L f g N u x)
  | left (x : S × S) : Word (fun i => .inr (.inl (F.read i x)))
  | right (x : T × T) : Word (fun i => .inr (.inr (G.read i x)))

theorem word_cover [Finite K] [Finite A] [Finite S] [Finite T]
    {i j : I} (hij : i ≠ j) (a b : Place A K S T) :
    ∃ w, Word L f g N F G w ∧ w i = a ∧ w j = b := by
  by_cases hk : key i a = key j b
  · rcases a with a | (s | t) <;> rcases b with b | (s' | t') <;> simp [key, hij] at hk
    · obtain ⟨x, e, d⟩ := F.cover hij s s'
      exact ⟨_, .left x, congrArg (Sum.inr ∘ Sum.inl) e, congrArg (Sum.inr ∘ Sum.inl) d⟩
    · obtain ⟨x, e, d⟩ := G.cover hij t t'
      exact ⟨_, .right x, congrArg (Sum.inr ∘ Sum.inr) e, congrArg (Sum.inr ∘ Sum.inr) d⟩
  · obtain ⟨u, x, live, e, d⟩ := placed_cover L f g N hij a b hk
    exact ⟨_, .block u x live, e, d⟩

theorem word_unique (w w' : I → Place A K S T) (h : Word L f g N F G w)
    (h' : Word L f g N F G w') (i j : I) (hij : i ≠ j) (a : w i = w' i) (b : w j = w' j) :
    w = w' := by
  have tags : key i (w i) = key j (w j) ↔ key i (w' i) = key j (w' j) := by rw [a,b]
  cases h with
  | block u x hx =>
    cases h' with
    | block v y _ => exact placed_unique L f g N hx hij a b
    | left _ => exact (keys_ne L f g N hx hij (tags.mpr rfl)).elim
    | right _ => exact (keys_ne L f g N hx hij (tags.mpr rfl)).elim
  | left x =>
    cases h' with
    | block v y hy => exact (keys_ne L f g N hy hij (tags.mp rfl)).elim
    | left y =>
      have e := F.det i j x y hij (Sum.inl.inj (Sum.inr.inj a)) (Sum.inl.inj (Sum.inr.inj b))
      rw [e]
    | right _ => cases a
  | right x =>
    cases h' with
    | block v y hy => exact (keys_ne L f g N hy hij (tags.mp rfl)).elim
    | left _ => cases a
    | right y =>
      have e := G.det i j x y hij (Sum.inr.inj (Sum.inr.inj a)) (Sum.inr.inj (Sum.inr.inj b))
      rw [e]

/-- Assemble the ordinary blocks and both fillers. No nonemptiness or
minimum-size condition is needed at this level. -/
theorem join {R : Type} [Finite K] [Finite A] [Finite S] [Finite T]
    (D : Latin (Coord R) K) (s : S ↪ K) (t : T ↪ K)
    (tiles : ∀ u, Nonempty (Normal (Coord R) A (Extra s t u)))
    (fs : Latin R S) (ft : Latin R T) :
    Nonempty (Latin R (Place A K S T)) := by
  let P := fun u => (tiles u).some
  apply of_words (Word D s t P (table fs) (table ft))
  · exact fun x =>
      word_cover D s t P (table fs) (table ft) (i := none) (j := some none) (by simp) x.1 x.2
  · exact word_unique D s t P (table fs) (table ft)

end QuantumLatin.ClassicalMaster
