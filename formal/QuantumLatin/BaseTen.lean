module

public import QuantumLatin.BasePairs
public import QuantumLatin.BaseFill

/-! # The complete pair of order ten -/

public section

namespace QuantumLatin

/-- Fill the one missing cell in the cyclic (9,1) certificate. -/
theorem c2_10 : C (Fin 2) 10 :=
  ClassicalBase.fill ic_9_1 (ClassicalBase.c_one _)

end QuantumLatin
