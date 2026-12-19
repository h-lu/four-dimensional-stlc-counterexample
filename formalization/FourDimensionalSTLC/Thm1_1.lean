import FourDimensionalSTLC.Statement
import FourDimensionalSTLC.BaseSTLCProof

namespace FourDimensionalSTLC
noncomputable section

/-- The complete fixed-system formalization of Theorem 1.1. -/
theorem theorem1_1_proved : theorem1_1_statement := by
  refine ⟨base_stlc_proved, ?_⟩
  exact theorem1_1_proved_conjuncts

end
end FourDimensionalSTLC
