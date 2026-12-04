module
public import PhysicalDensity
public import CriticalGeneral
public import EightTotal
import all Closure.IncidenceTable
import all Closure.CanonicalSelection
import all Closure.AuxiliaryPrograms
@[expose] public section

/- The physical readout and Boolean activation follow Wu and Peng.
Only the independent transversal input is replaced here. -/

namespace PlanarTotal.Closure.SelectionNetwork

open SimpleGraph PlanarTotal.PortSelection OptionDirections

variable {V W I X D T : Type*}


theorem selectGeneralFromIT [Fintype V] [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    (circle : W → I) (site : W → X) (terminal : D → W) (variableAt : D → V)
    (E : Pin V → Pin V → Prop) (excluded : W → W → Prop)
    (witness : ∃ f : I → W, (∀ i, circle (f i)=i) ∧
      ∀ i j, i≠j → ¬(optionGraph circle site terminal variableAt E excluded).Adj (f i) (f j))
    (tag : Pin V → T) (matching : Matching E) (tags : Tags tag E)
    (single : ∀ i {p q}, p.var=variableAt i → E p q → p=tip (variableAt i))
    (directions : ∀ i j, terminal i=terminal j → tag (tip (variableAt i))=tag (tip (variableAt j)) → i=j)
    (live : (I → W) → Pin V → Pin V → Prop)
    (ready : ∀ f : I → W, (∀ i, circle (f i)=i) →
      (∀ i j, i≠j → ¬(optionGraph circle site terminal variableAt E excluded).Adj (f i) (f j)) →
      (∀ {p q}, live f p q → E p q) ∧ (∀ {p q}, live f p q → live f q p) ∧ OneWire (live f)) :
    ∃ (rep : I → W) (value : V → Bool), (∀ i, circle (rep i)=i) ∧
      (∀ i j, i≠j → site (rep i)≠site (rep j) ∧ ¬excluded (rep i) (rep j)) ∧
      (∀ k, (∃ i, rep i=terminal k) → value (variableAt k)=true) ∧
      ∀ p q, live rep p q → ¬(value p.var=p.val ∧ value q.var=q.val) := by
  classical
  obtain ⟨rep,atPart,independent⟩ := witness
  have clear {i j : I} (ij : i≠j) :
      ¬(site (rep i)=site (rep j) ∨ excluded (rep i) (rep j) ∨ Conflict E terminal variableAt (rep i) (rep j)) := by
    intro problem
    apply independent i j ij
    have distinct : circle (rep i)≠circle (rep j) := by simpa only [atPart] using ij
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    exact ⟨fun h => distinct (congrArg circle h),Or.inl ⟨distinct,problem⟩⟩
  obtain ⟨le,symm,one⟩ := ready rep atPart independent
  let selected (w : W) := ∃ i, rep i=w
  have compatible (u v : W) (hu : selected u) (hv : selected v) : ¬Conflict E terminal variableAt u v := by
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    intro conflict
    by_cases same : i=j
    · exact conflict.1 (congrArg rep same)
    · exact clear same (Or.inr (Or.inr conflict))
  obtain ⟨value,on,valid⟩ := solveNetwork matching tags le symm one terminal variableAt single directions selected compatible
  exact ⟨rep,value,atPart,fun _ _ ne => ⟨fun h => clear ne (Or.inl h), fun h => clear ne (Or.inr (Or.inl h))⟩,on,valid⟩


end PlanarTotal.Closure.SelectionNetwork

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe RimRotation RotateBlank GenuineLinks
open OptionDirections SelectionNetwork PortSelection

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1) (C : Partial G (Fin 6))
variable (I : CirclePorts.Incidence V X O)


variable {F long C I}


variable {aux : Pin V → Pin V → Prop} (tab : Table F long C I)
variable (ma : Matching aux) (free : ∀ {p q r}, CirclePorts.Wire I (fun _ => True) p q → ¬aux p r)
variable (away : ∀ d {p q}, p.var=tab.variableAt d → ¬aux p q)
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))


open scoped Classical
include ma free away frames in
set_option maxHeartbeats 1200000 in

theorem Table.activateGeneral [Fintype X] [DecidableEq X] [Fintype O] [Fintype V]
    (mc : Maximum C) (ex : Exclusions (Sigma.fst : Sites F (selected:=selected) → _) (Doubles F selected))
    (actual : ∀ w, ex.atDouble w=doubleAt F long w) (noFive : G.CliqueFree 5)
    (sparse : FourColorableTotal.Support.Sparse F long C)
    (oneAux : OneWire aux)
    (freePos : ∀ {p q r}, CirclePorts.Wire I (fun _ => True) p q → ¬aux p.otherVal r)
    (tag : Pin V → Nat) (tags : Tags tag (combined I aux))
    (readTag : ∀ u h, tag (tip (tab.variableAt (u,h)))=CirclePorts.pairTag (tab.label u.1 h).val (protectedHue F u.1)) :
    ∃ (rep : Singles F selected → Sites F) (value : V → Bool),
      (∀ i, (rep i).1=i ∧ selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val) ∧
      (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j) ∧ ¬∃ d, s(rep i,rep j)∈ex.pairs d) ∧
      (∀ u h, (∃ i, rep i=u) → value (tab.variableAt (u,h))=true) ∧
      ∀ p q, live (F:=F) (long:=long) I aux rep p q → ¬(value p.var=p.val ∧ value q.var=q.val) := by
  let P := tab.ports ma free away frames
  have wires := tab.hasSingleWires ma free away frames mc
  have toStatic {keep : CirclePorts.Entry X O → Prop} {p q} (real : CirclePorts.Wire I keep p q) :
      CirclePorts.Wire I (fun _ => True) p q := by
    obtain ⟨s,t,rs,rt,_,_,rest⟩ := real
    exact ⟨s,t,rs,rt,True.intro,True.intro,rest⟩
  obtain ⟨rep,value,belongs,distinct,on,valid⟩ := selectGeneralFromIT Sigma.fst (physicalSite F long)
    Prod.fst P.variableAt _ (fun u v => ∃ d, s(u,v)∈ex.pairs d)
    (FourColorableTotal.optionsIT F long C frames P mc wires ex actual noFive sparse)
    tag P.matching tags P.single (by
      rintro ⟨u,h⟩ ⟨w,k⟩ same eq
      change u=w at same; subst w
      change tag (tip (tab.variableAt (u,h)))=tag (tip (tab.variableAt (u,k))) at eq
      rw [readTag,readTag] at eq
      exact Prod.ext rfl ((tab.label u.1).injective (Subtype.ext (CirclePorts.tagRules.2 _ _ _ eq))))
    (live (F:=F) (long:=long) I aux) (by
      intro f _ _
      refine ⟨fun {p q} e => e.elim (fun h => Or.inl (toStatic h)) Or.inr,?_,?_⟩
      · intro p q edge
        rcases edge with g|a
        · exact Or.inl ((CirclePorts.genuineMatching I _).sym g)
        · exact Or.inr (ma.sym a)
      · intro p q r e a
        let chosen := selectedAt (F:=F) (long:=long) f
        exact CirclePorts.addFreeWires (A:=CirclePorts.Wire I (CirclePorts.Present I chosen))
          (B:=aux) (CirclePorts.selectedOneWire I chosen) oneAux (fun g => freePos (toStatic g)) e a)
  exact ⟨rep,value,fun i => ⟨belongs i,actualChoice rep (fun i j ne => (distinct i j ne).1) i⟩,
    distinct,fun u h => on (u,h),valid⟩


end PlanarTotal.Closure.SingleFamily

namespace PlanarTotal.Closure.SingleFamily

open SimpleGraph MaximalKempe GenuineLinks RimRotation RotateBlank PortSelection
open OptionDirections SelectionNetwork

variable {X O T : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable (requestTag : T → Nat)

open scoped Classical
set_option maxHeartbeats 1200000 in

theorem selectGeneralActual [Fintype X] [DecidableEq X] [Fintype O] [Fintype T]
    (mc : Maximum C) (noFive : G.CliqueFree 5) (sparse : FourColorableTotal.Support.Sparse F long C)
    (issued : ∀ d : Doubles F selected, Fin 2 → Option (WindowSelection.PairOn F long d))
    (aux : Pin (Variables F (selected:=selected) T) → _ → Prop)
    (matching : Matching aux) (one : OneWire aux)
    (free : ∀ {p q}, aux p q → FreePosition F C p)
    (preserve : ∀ {p q}, aux p q → pinTag F requestTag p=pinTag F requestTag q) :
    ∃ (rep : Singles F selected → Sites F) (value : Variables F (selected:=selected) T → Bool),
      (∀ i, (rep i).1=i ∧ selectedAt (F:=F) (long:=long) rep (physicalSite F long (rep i))=some i.val) ∧
      (∀ i j, i≠j → physicalSite F long (rep i)≠physicalSite F long (rep j)) ∧
      (∀ d k p, issued d k=some p → ¬((∃ i, rep i=p.first) ∧ ∃ j, rep j=p.second)) ∧
      (∀ u h, (∃ i, rep i=u) → value (terminalVar F (u,h))=true) ∧
      ∀ p q, live (F:=F) (long:=long) (incidence F long C frames T) aux rep p q →
        ¬(value p.var=p.val ∧ value q.var=q.val) := by
  let tab := actualTable F long C frames T
  let ex := WindowSelection.exclusions F long issued
  have blank {k} {p q : Pin (Variables F (selected:=selected) T)}
      (eq : p.var=terminalVar F k) : ¬aux p q := by
    intro edge
    have no := free edge
    change FreePosition F C p at no
    unfold FreePosition at no; rw [eq] at no; exact no
  obtain ⟨rep,value,belongs,places,on,valid⟩ := tab.activateGeneral matching
    (fun genuine edge => freeNoWire F long C frames (free edge) genuine)
    (fun _ {_ _} eq => blank eq) frames mc ex (fun _ => rfl) noFive sparse one
    (fun genuine edge => freeNoWire F long C frames ((freeOther F C).mp (free edge)) genuine)
    (pinTag F requestTag) (compatibleTags F long C frames requestTag preserve) (fun _ _ => rfl)
  exact ⟨rep,value,belongs,fun i j ne => (places i j ne).1,
    fun _ _ _ row => WindowSelection.avoidsIssued F long issued rep (fun i => (belongs i).1)
      (fun i j ne => (places i j ne).2) row,on,valid⟩


end PlanarTotal.Closure.SingleFamily

namespace PlanarTotal.Closure.AuxiliaryPrograms
open SimpleGraph MaximalKempe RimRotation RotateBlank PortSelection SingleFamily
open scoped Classical

variable {X O : Type*} (F : Family X (Fin 6) O) {selected : O → Prop}
variable (rule : (k : Channel F (selected:=selected)) → Rule (Position F k))
variable {G : SimpleGraph X} (C : Partial G (Fin 6))
variable (long : ∀ i : Singles F selected, 5≤2*F.half i.val+1)
variable (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable (issued : ∀ d : Doubles F selected, Fin 2 → Option (WindowSelection.PairOn F long d))
theorem selectGeneralPrograms [Fintype X] [DecidableEq X] [Fintype O] (mc : Maximum C)
    (noFive : G.CliqueFree 5) (sparse : FourColorableTotal.Support.Sparse F long C)
    (sites : ∀ k x, Uses (rule k) x → Free F C k x) :
    Nonempty (Solution F rule C long frames issued) := by
  obtain ⟨rep,value,belongs,apart,clear,tips,all⟩ := selectGeneralActual F long C frames (requestTag F rule)
    mc noFive sparse issued (Auxiliary F rule) (matching F rule) (oneWire F rule)
    (freePosition F rule C sites) (preserve F rule)
  exact ⟨⟨rep,value,belongs,apart,clear,tips,fun p q edge => all p q (.inl edge),
    obeys F rule value (fun p q edge => all p q (.inr edge))⟩⟩


end PlanarTotal.Closure.AuxiliaryPrograms

namespace PlanarTotal.CriticalSelection

open PlanarTotal.CriticalFamily PlanarTotal.CriticalPrograms
open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.AuxiliaryPrograms
open scoped Classical

variable {V : Type*}
section Configuration
variable [Fintype V] {G : SimpleGraph V}


theorem selectGeneral (K : Configuration G) (noFive : G.CliqueFree 5)
    (sparse : FourColorableTotal.Support.Sparse K.family (singleLong K) K.scheme.colouring) :
    ∃ (s : Assignment K) (startAt : (d : Doubles K.family (Selected K)) → DoublePlan.Coord K.family d),
      ∀ d, labelOf K.family s.value d (startAt d)≠labelOf K.family s.value d (startAt d+1) ∧
        DoublePlan.Available K.family (singleLong K) d s.rep (startAt d) ∧
        DoublePlan.Available K.family (singleLong K) d s.rep (startAt d+1) := by
  classical
  obtain ⟨s⟩ := selectGeneralPrograms K.family (rules K) K.scheme.colouring (singleLong K) K.frames (slots K)
    K.maximal noFive sparse (fun k => (plan K k.1).free k.2)
  have edge (d : Doubles K.family (Selected K)) := (plan K d).edge s.rep (labelOf K.family s.value d)
    (fun i => (s.belongs i).1) s.separate (s.avoids d) (fun h => s.programmes (d,h))
  choose startAt chosen using edge
  exact ⟨s,startAt,chosen⟩


end Configuration
end PlanarTotal.CriticalSelection

namespace PlanarTotal.EightTotal

open PlanarTotal.Closure PlanarTotal.Closure.SingleFamily PlanarTotal.Closure.AuxiliaryPrograms
open PlanarTotal.CriticalFamily PlanarTotal.CriticalPrograms


theorem excludeGeneral {V : Type*} [Fintype V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard≤6) (noFive : G.CliqueFree 5) : ¬Nonempty (Configuration G) := by
  classical
  rintro ⟨K⟩
  have bound (v : V) : G.degree v≤6 := by simpa using degree v
  have sparse := FourColorableTotal.Support.pentagonSupport K.family K.scheme bound K.maximal K.ranked K.frames K.active K.minimal (singleLong K)
  obtain ⟨s,startAt,chosen⟩ := CriticalSelection.selectGeneral K noFive sparse
  have available (d : Doubles K.family (Selected K)) (n : DoublePlan.Coord K.family d)
      (use : n=startAt d ∨ n=startAt d+1) : DoublePlan.Available K.family (singleLong K) d s.rep n := by
    rcases use with rfl|rfl
    · exact (chosen d).2.1
    · exact (chosen d).2.2
  have apart (d e : Doubles K.family (Selected K)) (ne : d≠e) :=
    K.disjointDoubles d.val d.property.1 e.val e.property.1 (fun eq => ne (Subtype.ext eq))
      d.property.2 e.property.2
  apply K.minimal.1
  exact PhysicalReadout.compatible K.family (singleLong K) (fun _ => types K) s.rep
    (fun i => (s.belongs i).1) (labelOf K.family s.value) startAt (fun d => (chosen d).1)
    (CriticalSelection.one K.family (singleLong K) s.rep s.separate (labelOf K.family s.value)
      startAt available apart)
    (PhysicalPins.independent K bound s startAt chosen)


end PlanarTotal.EightTotal


namespace FourColorableTotal
open PlanarTotal PlanarTotal.Closure

/-- A proper assignment to all vertices and unordered edges. -/
theorem eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (degree : ∀ v, (G.neighborSet v).ncard≤6) (four : G.Colorable 4) :
    Nonempty (TotalColouring G (Fin 8)) := by
  classical
  by_contra bad
  exact EightTotal.excludeGeneral G degree (four.cliqueFree (by decide))
    (Critical.ofNoEight (fun v => by simpa using degree v) four bad)

#print axioms FourColorableTotal.eight
end FourColorableTotal
