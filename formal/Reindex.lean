module
public import ProfileMotion
@[expose] public section
namespace TriangleFreeTotal.LocalModel
open PlanarTotal.MaximalKempe
variable {X K : Type*} {G : SimpleGraph X} (C : Partial G K) {a b : K} {n : Nat} [NeZero n]

theorem neighbourSides {x y : Fin n} : Neighbours x y ↔ y=x+1 ∨ y=x-1 := by
  constructor
  · rintro (e|e)
    · exact .inl e.symm
    · exact .inr (eq_sub_iff_add_eq.mpr e)
  · rintro (e|e)
    · exact .inl e.symm
    · exact .inr (eq_sub_iff_add_eq.mp e)

def reindex (V : Boundary C n a b) (o : Fin n) (bck : Bool) : Boundary C n a b where
  site := (motion o bck).toEmbedding.trans V.site
  edge i := neighbourEdge V.edge (oriented o bck i)
  blank := by
    obtain ⟨j,blank⟩ := V.blank
    let e := motion o bck
    let s := e.symm j
    let t := e.symm (j+1)
    have src : e s=j := e.apply_symm_apply _
    have dst : e t=j+1 := e.apply_symm_apply _
    have near : Neighbours s t := (preserves o bck).mp (by change Neighbours (e s) (e t); rw [src,dst]; exact .inl rfl)
    rcases near with fwd|back
    · refine ⟨s,?_⟩
      change C.colour (V.site (e s)) (V.site (e (s+1)))=none
      rwa [fwd,src,dst]
    · refine ⟨t,?_⟩
      change C.colour (V.site (e t)) (V.site (e (t+1)))=none
      rw [back,dst,src,C.symmetric]; exact blank
  confined i y hit := by
    let e := motion o bck
    obtain edge|edge := V.confined (e i) y hit
    · let j := e.symm (e i+1)
      have ej : e j=e i+1 := e.apply_symm_apply _
      have near : Neighbours i j := (preserves o bck).mp (.inl ej.symm)
      have real : y=V.site (e j) := edge.trans (congrArg V.site ej).symm
      rcases neighbourSides.mp near with hj|hj
      · exact .inl (hj ▸ real)
      · exact .inr (hj ▸ real)
    · let j := e.symm (e i-1)
      have ej : e j=e i-1 := e.apply_symm_apply _
      have near : Neighbours i j := (preserves o bck).mp (.inr (eq_sub_iff_add_eq.mp ej))
      have real : y=V.site (e j) := edge.trans (congrArg V.site ej).symm
      rcases neighbourSides.mp near with hj|hj
      · exact .inl (hj ▸ real)
      · exact .inr (hj ▸ real)

end TriangleFreeTotal.LocalModel
