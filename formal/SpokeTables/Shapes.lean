module
public import LocalModel
@[expose] public section
namespace TriangleFreeTotal.LocalModel
set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 500
set_option maxHeartbeats 50000000
set_option maxRecDepth 200000

def profiles5 : Fin 1 → Fin 5 → Fin 5 := ![
  ![0, 2, 4, 1, 3]]

end TriangleFreeTotal.LocalModel
