module
public import Reindex
public import ForkSubstitution
@[expose] public section
namespace TriangleFreeTotal.LocalModel
open PlanarTotal.MaximalKempe
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {n m : Nat} [NeZero n] [NeZero m]

theorem excludeCharts {r t : Nat} (pv : Fin r → Fin 5 → Fin n) (pw : Fin t → Fin 5 → Fin m)
    (cv : Cover r pv) (cw : Cover t pw)
    (table : ∀ i j, ∃ ink, Sound (pv i) (pw j) ink)
    (C : Partial G (Fin 6)) (mc : Maximum C) {a b h k : Fin 6} (ab : a≠b) (hk : h≠k)
    (U : Boundary C 5 a b) (V : Boundary C n a b) (W : Boundary C m a b)
    (vw : DisjointSites V.site W.site) (p : Spokes C U.site V.site h) (q : Spokes C U.site W.site k) : False := by
  obtain ⟨i,o,rev,pp⟩ := cv p.pos ⟨fun _ _ e => p.pos.injective e,p.gap⟩
  obtain ⟨j,l,back,qq⟩ := cw q.pos ⟨fun _ _ e => q.pos.injective e,q.gap⟩
  obtain ⟨ink,ok⟩ := table i j
  let V' := reindex C V o rev
  let W' := reindex C W l back
  apply violatesMaximum C mc ab hk U V' W' (fun s t => p.apart s (motion o rev t))
    (fun s t => q.apart s (motion l back t)) (fun s t => vw (motion o rev s) (motion l back t))
    (pv i) (pw j) _ _ ink ok
  · intro s
    change C.colour (U.site s) (V.site (motion o rev (pv i s)))=some h
    rw [←pp]; exact p.paint s
  · intro s
    change C.colour (U.site s) (W.site (motion l back (pw j s)))=some k
    rw [←qq]; exact q.paint s

end TriangleFreeTotal.LocalModel
