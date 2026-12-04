module

public import ProfileMotion

@[expose] public section
namespace FourColorableTotal.Shared

open TriangleFreeTotal.LocalModel

abbrev Node := Fin 5 ⊕ Fin 5
abbrev Edge := Node ⊕ (Fin 5 ⊕ Fin 5)

def ends (p q : Fin 5 → Fin 5) : Edge → Node × Node
  | .inl (.inl i) => (.inl i,.inl (i+1))
  | .inl (.inr i) => (.inr i,.inr (i+1))
  | .inr (.inl i) => (.inl i,.inr (p i))
  | .inr (.inr i) => (.inl i,.inr (q i))

def arc (p q : Fin 5 → Fin 5) (e : Edge × Bool) : Node × Node :=
  if e.2 then (ends p q e.1).swap else ends p q e.1

def readRow (u v h k : Fin 5 → Fin 4) : Edge → Fin 4 := Sum.elim (Sum.elim u v) (Sum.elim h k)

def Sound (p q : Fin 5 → Fin 5) (ink : Edge → Fin 4) : Prop :=
  (∀ a b : Edge × Bool, arc p q a=arc p q b → a=b) ∧
  ∀ a b : Edge × Bool, (arc p q a).1=(arc p q b).1 → ink a.1=ink b.1 → (arc p q a).2=(arc p q b).2

set_option maxHeartbeats 50000000
set_option maxRecDepth 300000
set_option synthInstance.maxHeartbeats 2000000

/-- Each proper disjoint spoke permutation on a common pentagon has a
complete local four-colouring, with all twenty unoriented edges painted. -/
theorem patterns (o : Fin 5) (rev : Bool)
    (distinct : ∀ i, profiles5 0 i≠motion o rev (profiles5 0 i)) :
    ∃ ink, Sound (profiles5 0) (fun i => motion o rev (profiles5 0 i)) ink := by
  fin_cases o <;> cases rev
  · exact False.elim (distinct 0 (by decide))
  · exact False.elim (distinct 0 (by decide))
  · refine ⟨readRow ![0,1,2,1,3] ![3,1,0,1,2] ![1,2,3,0,2] ![2,3,0,3,0],?_⟩
    unfold Sound; constructor <;> decide +kernel
  · exact False.elim (distinct 4 (by decide))
  · refine ⟨readRow ![0,1,2,3,2] ![2,0,3,2,1] ![3,2,0,1,1] ![1,3,3,0,0],?_⟩
    unfold Sound; constructor <;> decide +kernel
  · exact False.elim (distinct 3 (by decide))
  · refine ⟨readRow ![2,3,2,1,0] ![1,2,3,0,2] ![3,1,1,0,2] ![1,0,0,3,3],?_⟩
    unfold Sound; constructor <;> decide +kernel
  · exact False.elim (distinct 2 (by decide))
  · refine ⟨readRow ![3,1,2,1,0] ![2,1,0,1,3] ![1,2,0,3,2] ![2,0,3,0,3],?_⟩
    unfold Sound; constructor <;> decide +kernel
  · exact False.elim (distinct 1 (by decide))

#print axioms FourColorableTotal.Shared.patterns
end FourColorableTotal.Shared
