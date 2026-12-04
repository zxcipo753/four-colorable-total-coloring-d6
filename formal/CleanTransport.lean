module

public import KempeTransport

@[expose] public section
namespace FourColorableTotal.Switch

open PlanarTotal.MaximalKempe PlanarTotal.TriangleRefill PlanarTotal.RimRotation
open PlanarTotal.RotateBlank PlanarTotal.RankedFrames PlanarTotal.BlankAssignments
open PlanarTotal.TrianglePivot PlanarTotal.KempeTransport
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}

def CleanGap (S : Scheme G) (p h : Fin 6) (u v : V) : Prop :=
  Inactive p h (S.tag v u) ∧ (S.tag u v=p ∨ S.tag u v=h) ∧
    ∃ w, S.colouring.colour u w=some (S.tag v u) ∧
      S.colouring.colour v w≠some p ∧ S.colouring.colour v w≠some h

def Prepared (S : Scheme G) (p h : Fin 6) (u v : V) : Prop :=
  Ready S p h u v ∨ CleanGap S p h u v ∨ CleanGap S p h v u

theorem gapSurvives (S : Scheme G) (p h : Fin 6) (side : V → Prop) (closed : Closed S p h side)
    {u v} (gap : CleanGap S p h u v) :
    let T := transport S p h side closed
    Triangular T.colouring u v (T.tag u v) (T.tag v u) → Triangular S.colouring u v (S.tag u v) (S.tag v u) := by
  classical
  dsimp only
  rw [cutTest]
  split
  · exact id
  · obtain ⟨quiet,active,w,col,offP,offH⟩ := gap
    rw [Equiv.swap_apply_of_ne_of_ne quiet.1 quiet.2,triangleTest S.colouring col]
    rcases active with ep|eh
    · rw [ep,Equiv.swap_apply_left]; exact fun e => False.elim (offH e)
    · rw [eh,Equiv.swap_apply_right]; exact fun e => False.elim (offP e)

theorem preserves [Fintype V] (S : Scheme G) (valid : Valid S) (mc : Maximum S.colouring)
    (p h : Fin 6) (side : V → Prop) (closed : Closed S p h side) {u v}
    (edge : G.Adj u v) (blank : S.colouring.colour u v=none) (prep : Prepared S p h u v) :
    let T := transport S p h side closed
    Triangular T.colouring u v (T.tag u v) (T.tag v u) → Triangular S.colouring u v (S.tag u v) (S.tag v u) := by
  dsimp only
  rcases prep with old|left|right
  · exact preservesPrepared S valid mc p h side closed edge blank old
  · exact gapSurvives S p h side closed left
  · rintro ⟨z,a,b⟩
    obtain ⟨w,vw,uw⟩ := gapSurvives S p h side closed right ⟨z,b,a⟩
    exact ⟨w,uw,vw⟩

/-- All surviving blanks are seen in the original graph, including blanks
at shared sites. Retagging one closed component strictly lowers the full
unoriented triangle count whenever the old nontriangular blanks are ready. -/
theorem strictDescent [Fintype V] (S : Scheme G) (valid : Valid S) (mc : Maximum S.colouring)
    (p h : Fin 6) (ph : p≠h) (side : V → Prop) (closed : Closed S p h side)
    {x y z : V} (edge : G.Adj x y) (blank : S.colouring.colour x y=none)
    (inside : side x) (outside : ¬side y) (oldTag : S.tag x y=p)
    (qP : S.tag y x≠p) (qH : S.tag y x≠h)
    (xz : S.colouring.colour x z=some (S.tag y x)) (yz : S.colouring.colour y z=some p)
    (all : ∀ u v, G.Adj u v → S.colouring.colour u v=none →
      ¬Triangular S.colouring u v (S.tag u v) (S.tag v u) → Prepared S p h u v) :
    let T := transport S p h side closed
    Valid T ∧ triangles T<triangles S := by
  classical
  refine ⟨validTransport S valid p h side closed,dropAtBlank S _ edge blank ⟨z,xz,oldTag.symm ▸ yz⟩
    (sourceVanishes S p h ph side closed inside outside oldTag qP qH xz yz) ?_⟩
  intro u v adj newBlank tri
  have oldBlank : S.colouring.colour u v=none := by simpa only [transport,switch,Option.map_eq_none_iff] using newBlank
  refine ⟨oldBlank,?_⟩
  by_contra notOld
  exact notOld (preserves S valid mc p h side closed adj oldBlank (all u v adj oldBlank notOld) tri)


end FourColorableTotal.Switch
