module

public import Slots

@[expose] public section
namespace FourColorableTotal.Density

open PlanarTotal.Closure.PartDensity
variable {W I : Type*} [Fintype W] [DecidableEq I]

/-- A full source direction terminates on one long part and uses the same
reverse terminal on each of its five receiving sites. -/
def Group (owner : W → I) (route : W → Fin 3 → Option W) (i : I) (h : Fin 3) : Prop :=
  ∃ t k, 7≤lengthOf owner t ∧ ∀ v, owner v=i → ∀ w, route v h=some w →
    owner w=t ∧ route w k=some v

end FourColorableTotal.Density
