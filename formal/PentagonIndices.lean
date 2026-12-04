module

public import RimModels

@[expose] public section
namespace TriangleFreeTotal
open PlanarTotal PlanarTotal.Closure MaximalKempe RimRotation RotateBlank GenuineLinks
open OptionDirections SelectionNetwork PortSelection SingleFamily PartDensity SimpleGraph
open scoped Classical

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}
variable (long : ∀ i : Singles F sel, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable {E : Pin V → Pin V → Prop} (P : Ports (rims F long C fr) E)

theorem pairReverse {i j} (p : SamePair F i j) : SamePair F j i := by
  rcases p with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨a.symm,b.symm⟩
  · exact .inr ⟨b.symm,a.symm⟩

theorem pairCarry {i j c} (p : SamePair F i j) (ci : Carries F i c) : Carries F j c := by
  rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases ci with x|x
  · exact .inl (x.trans a)
  · exact .inr (x.trans b)
  · exact .inr (x.trans a)
  · exact .inl (x.trans b)

abbrev pentPos (i : Singles F sel) (five : 2*halfOffset F i+5=5) :=
  (finCongr five.symm).trans (index F long i)

theorem pentNext (i : Singles F sel) (five : 2*halfOffset F i+5=5) (s : Fin 5) :
    pentPos F long i five (s+1)=pentPos F long i five s+1 := by
  change index F long i (Fin.cast five.symm (s+1))=_
  rw [castNext,indexNext]; rfl

end TriangleFreeTotal
