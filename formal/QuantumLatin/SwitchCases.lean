module

public import QuantumLatin.AsymmetricSwitch
public import QuantumLatin.SwitchPrimes
public import QuantumLatin.SwitchEight

/-!
# All asymmetric switches needed for the cutoff

The bounds and the companion hypotheses are discharged for each order
before applying the switch. No input designs are required here.
-/

public section

namespace QuantumLatin

open Switch

theorem switch_second {b : ℕ} (h : b ∈ [11,13,17,19,23,29,41]) :
    3 ≤ b ∧ HasCompanions 2 b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,Primes.eleven⟩
  · exact ⟨by decide,Primes.thirteen⟩
  · exact ⟨by decide,Primes.seventeen⟩
  · exact ⟨by decide,Primes.nineteen⟩
  · exact ⟨by decide,Primes.twentyThree⟩
  · exact ⟨by decide,Primes.twentyNine⟩
  · exact ⟨by decide,Primes.fortyOne⟩

theorem switch_first {a : ℕ} (h : a ∈ [7,8,11,13,17,19,23,29,41]) :
    2 ≤ a ∧ HasCompanions 1 a := by
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨by decide,Primes.seven⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨by decide,Eight.eight⟩
  obtain ⟨bound,design⟩ := switch_second h
  exact ⟨le_trans (by decide : 2 ≤ 3) bound,design.restrict (by decide)⟩

/-- All 63 ordered choices of factors in the two finite lists. -/
theorem switch_required {a b : ℕ} (ha : a ∈ [7,8,11,13,17,19,23,29,41])
    (hb : b ∈ [11,13,17,19,23,29,41]) : M (Fin 2) (a * b) := by
  obtain ⟨la,A⟩ := switch_first ha
  obtain ⟨lb,B⟩ := switch_second hb
  exact asym_switch la lb A B

end QuantumLatin
