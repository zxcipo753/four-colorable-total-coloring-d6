module
public import SpokeTables.Shapes
@[expose] public section
namespace TriangleFreeTotal.LocalModel
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 500
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000

private theorem cell55_0_0 : ∃ ink, Sound (profiles5 0) (profiles5 0) ink := by
  refine ⟨readInk [3, 2, 3, 0, 2, 0, 1, 2, 0, 2, 1, 3, 0, 1, 3, 1, 0, 1, 2, 1, 0, 1, 0, 4, 3],?_⟩
  constructor <;> decide +kernel

theorem certified55Row0 (j : Fin 1) : ∃ ink, Sound (profiles5 0) (profiles5 j) ink := by
  fin_cases j
  · exact cell55_0_0

end TriangleFreeTotal.LocalModel
