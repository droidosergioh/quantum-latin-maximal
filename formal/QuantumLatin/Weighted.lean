module

public import QuantumLatin.Glue
public import QuantumLatin.Transport

/-!
# Consecutive orders and scaling

Only weights zero and one are needed here. Scaling is the empty-hole
case. It is convenient to use a spare classical square even in that case.
-/

@[expose] public section

namespace QuantumLatin
open Assembly

variable {R : Type} {m k h : ℕ}

private theorem empty_array : M R 0 := by
  refine ⟨{
    vec := fun _ x => Fin.elim0 x.1
    unit := fun _ x => Fin.elim0 x.1
    ray := fun _ x => Fin.elim0 x.1
    row := fun _ x => Fin.elim0 x.1
    col := fun _ x => Fin.elim0 x.1
    pair := fun _ _ x => Fin.elim0 x.1 }⟩

private theorem weighted (hm : 2 ≤ m) (Q : M R m) (Q' : h ≠ 0 → M R (m+1))
    (master : C (Option R) k) (hk : h ≤ k) (F : M R h) : M R (m*k+h) := by
  classical
  have nm : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let L : Latin (Option R) (Fin k) := master.some
  let e : Fin h ↪ Fin k := Fin.castLEEmb hk
  have local_tiles : ∀ b, Nonempty (Tile R (Fin m) (active L e b)) := by
    intro b
    by_cases d : active L e b
    · have hpos : h ≠ 0 := by
        obtain ⟨u,_⟩ := d
        exact Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)
      let T : Maximal R (Option (Fin m)) := (Q' hpos).on (by simp)
      exact ⟨Tile.delete T d⟩
    · exact ⟨Tile.full Q.some d⟩
  obtain ⟨S,hS⟩ := Tile.distinguish (D := active L e) (fun b => (local_tiles b).some)
  let P : Plan L e (Fin m) := ⟨S, hS, F.some⟩
  exact P.build.certify (by simp [Place, Nat.mul_comm])

theorem scale (hm : 2 ≤ m) (Q : M R m) (master : C (Option R) k) : M R (m*k) := by
  exact weighted hm Q (fun h => (h rfl).elim) master (Nat.zero_le k) empty_array

theorem adjacent (hm : 2 ≤ m) (Q : M R m) (Q' : M R (m+1))
    (master : C (Option R) k) (hk : h ≤ k) (F : h = 0 ∨ M R h) : M R (m*k+h) := by
  apply weighted hm Q (fun _ => Q') master hk
  exact F.elim (fun e => e.symm ▸ empty_array) id

end QuantumLatin
