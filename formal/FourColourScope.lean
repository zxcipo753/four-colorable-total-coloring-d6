module

public import GeneralEight
public import Closure.Audit.TargetScope

@[expose] public section

namespace FourColorableTotal

open PlanarTotal PlanarTotal.Closure PlanarTotal.Closure.Audit SimpleGraph

theorem vertexPaletteIff {V : Type*} (G : SimpleGraph V) : G.Colorable 4 ↔
    ∃ f : V → Fin 4, ∀ x y, G.Adj x y → f x≠f y := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c,fun _ _ e => c.valid e⟩
  · rintro ⟨f,h⟩
    exact ⟨Coloring.mk f (fun {x y} e => h x y e)⟩

/-- Maximum degree and ordinary vertex colourability imply the chromatic
number bound on the total graph of the original finite simple graph. -/
theorem totalEight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : G.maxDegree≤6) (four : G.Colorable 4) : (totalGraph G).chromaticNumber≤8 :=
  (totalChromaticBound G 8).mp (eight G ((maxDegreeIff G 6).mpr degree) four)

theorem chromaticForm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : G.maxDegree≤6) (four : G.chromaticNumber≤4) : (totalGraph G).chromaticNumber≤8 :=
  totalEight G degree (chromaticNumber_le_iff_colorable.mp four)

/-- Quantifier-by-quantifier audit on vertices and unordered graph edges,
including isolated vertices and all vertex-edge incidences. -/
theorem explicitEight {V : Type*} [Finite V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard≤6)
    (four : ∃ f : V → Fin 4, ∀ x y, G.Adj x y → f x≠f y) :
    ∃ (vertex : V → Fin 8) (edge : G.edgeSet → Fin 8),
      (∀ x y, G.Adj x y → vertex x≠vertex y) ∧
      (∀ e f, e≠f → ∀ x, x∈e.val → x∈f.val → edge e≠edge f) ∧
      (∀ x e, x∈e.val → vertex x≠edge e) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨T⟩ := eight G degree ((vertexPaletteIff G).mpr four)
  exact ⟨T.vertex,T.edge,fun _ _ h => T.vertex.valid h,
    fun e f ne x ex fx => T.edge.valid (G.lineGraph_adj_iff_exists.mpr ⟨ne,x,ex,fx⟩),T.incidence⟩

#print axioms FourColorableTotal.vertexPaletteIff
#print axioms FourColorableTotal.totalEight
#print axioms FourColorableTotal.chromaticForm
#print axioms FourColorableTotal.explicitEight
end FourColorableTotal
