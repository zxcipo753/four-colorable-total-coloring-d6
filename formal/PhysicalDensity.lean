module

public import PentagonSupport
public import PentagonDestination
public import GroupedSlots

@[expose] public section
namespace FourColorableTotal

open TriangleFreeTotal Finset SimpleGraph PlanarTotal PlanarTotal.Closure
open MaximalKempe RimRotation RotateBlank OptionDirections SelectionNetwork PortSelection SingleFamily PartDensity Transversal
open scoped Classical

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}
variable (long : ∀ i : Singles F sel, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable {E : Pin V → Pin V → Prop} (P : Ports (rims F long C fr) E)
variable [Fintype X] [DecidableEq X] [Fintype O]

omit [Fintype X] [DecidableEq X] [Fintype O] in
private theorem routeSupport (wires : SingleWires F long C fr P) (i : Singles F sel)
    (five : 2*halfOffset F i+5=5) (s : Fin 5) (h : Fin 3) (w : Sites F (selected:=sel))
    (hit : P.route (opt F i five s) h=some w) :
    Support.Supports C F sel i.val (pentPos F long i five) (protectedHue F i) (P.label i h).val s := by
  let v := opt F i five s
  by_cases wired : ∃ q, E (tip (P.variableAt (v,h))) q
  · obtain ⟨q,edge⟩ := wired
    obtain ⟨j,t,present,ne,hue,paint⟩ := wires.starts v h q edge
    change GenuineLinks.Carries F j (Residual.protect (P.hue i)) at hue
    rw [wires.hue] at hue
    exact .inr ⟨j,present,ne,hue,t,paint⟩
  · obtain ⟨eq,val⟩ := P.meetOfUnwired v h w hit wired
    have ne := ((P.route_iff v h w).mp hit).1
    refine .inl ⟨w.1.val,w.1.property.1,fun e => ne (Subtype.ext e),?_,index F long w.1 w.2,eq.symm⟩
    change (P.label i h).val=P.hue w.1 at val
    rw [val,wires.hue]; exact carriesProtected F w.1

omit [Fintype X] [DecidableEq X] [Fintype O] in
private theorem sparseRoutes (wires : SingleWires F long C fr P) (sparse : Support.Sparse F long C)
    (i : Singles F sel) (five : 2*halfOffset F i+5=5) :
    ∃ h, ¬Slots.Nearly Sigma.fst P.route i h := by
  classical
  obtain ⟨c,ne,small⟩ := sparse i five
  let colour : {a : Fin 4 // a≠P.hue i} := ⟨c,by rw [wires.hue]; exact ne⟩
  let h := (P.label i).symm colour
  have tag : (P.label i h).val=c := congrArg Subtype.val ((P.label i).apply_symm_apply colour)
  refine ⟨h,?_⟩
  rintro ⟨⟨j,g⟩,atI,others⟩
  change j=i at atI; subst j
  let gap := Fin.cast five g
  have included : (univ.erase gap) ⊆ (univ.filter (Support.Supports C F sel i.val (pentPos F long i five) (protectedHue F i) c)) := by
    intro s mem
    have miss := (mem_erase.mp mem).1
    have diff : opt F i five s≠⟨i,g⟩ := by
      intro eq
      obtain iden := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
      change Fin.cast five.symm s=g at iden
      exact miss (by simp [gap,←iden])
    obtain ⟨w,paint⟩ := others (opt F i five s) rfl diff
    exact mem_filter.mpr ⟨mem_univ _,tag ▸ routeSupport F long C fr P wires i five s h w paint⟩
  have cap := card_le_card included
  simp only [card_erase_of_mem (mem_univ gap),card_univ,Fintype.card_fin] at cap
  omega

/-- Density on every induced union of parts of the actual conflict graph.
The factor two counts each unoriented edge at both ends. -/
theorem physicalDensity (mc : Maximum C) (wires : SingleWires F long C fr P)
    (ex : Exclusions (Sigma.fst : Sites F (selected:=sel) → _) (Doubles F sel))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w) (noFive : G.CliqueFree 5)
    (sparse : Support.Sparse F long C) :
    let J := conflicts F long C fr P ex
    (∀ w, J.degree w≤3) ∧ ∀ S : Finset (Singles F sel),
      let t := partUnion (Sigma.fst : Sites F → _) S
      2*(J.induce (↑t : Set (Sites F))).edgeFinset.card+18*S.card≤6*t.card := by
  classical
  let R := rims F long C fr
  let J := conflicts F long C fr P ex
  let windows := toDoubleWindows F long C mc fr P wires.hue ex actual (by
    intro u h q e
    obtain ⟨j,k,_,ne,shared,col⟩ := wires.starts u h q e
    exact ⟨j,k,ne,shared,col⟩)
  let routes : LocalRoutes J R ex := P.localRoutes windows (fun i five _ h full v who w hit =>
    fullAt F long C fr P mc wires i five h full v who w hit)
  let D : Slots.Data J Sigma.fst := physicalData R routes (fun e => e)
  have sub (w) := (Slots.degreeBound D w).trans (D.localSlots w)
  have dr : D.route=P.route := rfl
  obtain ⟨charges⟩ := Density.collect D (Density.makePacket D (by
    intro i five _
    right; rw [dr]
    exact sparseRoutes F long C fr P wires sparse i ((R.partLength i).symm.trans five)) (by
    intro i five _ a b ne fa fb
    rw [dr] at fa fb ⊢
    exact Pentagons.separation F long C fr P noFive mc wires i ((R.partLength i).symm.trans five) a b ne fa fb))
  exact ⟨sub,Density.degreeBudget J Sigma.fst charges sub⟩

theorem optionsIT (mc : Maximum C) (wires : SingleWires F long C fr P)
    (ex : Exclusions (Sigma.fst : Sites F (selected:=sel) → _) (Doubles F sel))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w) (noFive : G.CliqueFree 5)
    (sparse : Support.Sparse F long C) :
    ∃ f : Singles F sel → Sites F, (∀ i, (f i).1=i) ∧
      ∀ i j, i≠j → ¬(conflicts F long C fr P ex).Adj (f i) (f j) := by
  classical
  obtain ⟨sub,each⟩ := physicalDensity F long C fr P mc wires ex actual noFive sparse
  exact densityTransversal _ Sigma.fst sub each

#print axioms FourColorableTotal.physicalDensity
end FourColorableTotal
