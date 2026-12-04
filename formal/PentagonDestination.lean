module

public import PentagonIndices
public import SharedRecolour
public import FiveGroup

@[expose] public section
namespace FourColorableTotal.Pentagons

open TriangleFreeTotal PlanarTotal PlanarTotal.Closure MaximalKempe RimRotation RotateBlank GenuineLinks
open OptionDirections SelectionNetwork PortSelection SingleFamily PartDensity SimpleGraph
open FourColorableTotal.Density
open scoped Classical

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}
variable (long : ∀ i : Singles F sel, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable {E : Pin V → Pin V → Prop} (P : Ports (rims F long C fr) E)
variable [Fintype X] [DecidableEq X] [Fintype O]

omit [Fintype X] [DecidableEq X] [Fintype O] in
private theorem sameProtected {i j : Singles F sel} (pair : SamePair F i.val j.val) :
    protectedHue F i=protectedHue F j := by
  apply Fin.ext
  have a := i.property.2
  have b := j.property.2
  unfold Single at a b
  unfold protectedHue
  split <;> split <;> rcases pair with ⟨x,y⟩|⟨x,y⟩ <;> grind

inductive Choice (i : Singles F sel) (five : 2*halfOffset F i+5=5) (h : Fin 3) : Prop where
  | group (all : Group Sigma.fst P.route i h) : Choice i five h
  | short (t : Singles F sel) (different : i≠t) (pair : SamePair F i.val t.val)
      (size : 2*halfOffset F t+5=5)
      (bundle : Spokes C ((rims F long C fr).pentagon i five) ((rims F long C fr).physical t)
        (Residual.protect (P.label i h).val)) : Choice i five h

theorem classify (noFive : G.CliqueFree 5) (mc : Maximum C) (wires : SingleWires F long C fr P)
    (i : Singles F sel) (five : 2*halfOffset F i+5=5) (h : Fin 3) (full : Full Sigma.fst P.route i h) :
    Choice F long C fr P i five h := by
  classical
  let R := rims F long C fr
  let src := opt F i five
  let f := R.pentagon i five
  choose dest hit using fun s : Fin 5 => full (src s) rfl
  have reduce (v : Sites F (selected:=sel)) (who : v.1=i) : ∃ s, src s=v := by
    obtain ⟨j,k⟩ := v
    change j=i at who
    subst j
    exact ⟨Fin.cast five k,by simp [src,opt]⟩
  have dense : Near F long C fr P i five h := ⟨0,fun s _ => ⟨dest s,hit s⟩⟩
  rcases nearReceiver F long C fr P mc wires i five h dense with ⟨t,neq,all⟩|⟨t,neq,pair,all⟩
  · have atT (s) := (all s (dest s) (hit s)).1
    have eq (s) : f s=R.site (dest s) := (all s (dest s) (hit s)).2
    let z : Fin 5 := 0
    have kind := fullAt F long C fr P mc wires i five h full (src z) rfl (dest z) (hit z)
    have big : 7≤2*halfOffset F (dest z).1+5 := by
      rcases kind with ⟨_,apart,_,_⟩|⟨_,on,off⟩
      · exact False.elim (apart z (dest z).2 (eq z))
      · exact fullContactTargetLength (by omega) ⟨halfOffset F (dest z).1+2,by omega⟩
          f (R.physical (dest z).1) (R.pentEdge _ _) (R.edge _) on off noFive
    rw [atT] at big
    have neqHue : P.hue i≠P.hue t := by
      have different := P.different (src z) (dest z) (show i≠(dest z).1 by rwa [atT]) (eq z)
      rwa [show (src z).1=i from rfl,atT] at different
    let a : {c : Fin 4 // c≠P.hue t} := ⟨P.hue i,neqHue⟩
    let k := (P.label t).symm a
    have tag : (P.label t k).val=P.hue i := congrArg Subtype.val ((P.label t).apply_symm_apply a)
    apply Choice.group
    refine ⟨t,k,(R.partLength t).symm ▸ big,?_⟩
    intro v who w used
    obtain ⟨s,rfl⟩ := reduce v who
    obtain ⟨atT,contact⟩ := all s w used
    refine ⟨atT,(P.route_iff _ _ _).mpr ⟨atT ▸ neq.symm,.inl ⟨contact.symm,?_⟩⟩⟩
    change (P.label w.1 k).val=P.hue i
    rwa [atT]
  · by_cases big : 7≤2*halfOffset F t+5
    · have hues : P.hue i=P.hue t := by rw [wires.hue,wires.hue]; exact sameProtected F pair
      let a : {c : Fin 4 // c≠P.hue t} := ⟨(P.label i h).val,hues ▸ (P.label i h).property⟩
      let k := (P.label t).symm a
      have tag : (P.label t k).val=(P.label i h).val := congrArg Subtype.val ((P.label t).apply_symm_apply a)
      apply Choice.group
      refine ⟨t,k,(R.partLength t).symm ▸ big,?_⟩
      intro v who w used
      obtain ⟨s,rfl⟩ := reduce v who
      obtain ⟨atT,paint⟩ := all s w used
      obtain ⟨l,pos⟩ := w
      change l=t at atT; subst l
      have back : C.colour (physicalSite F long ⟨t,pos⟩) (physicalSite F long (src s))=
          some (Residual.protect (P.label t k).val) := by rw [tag,C.symmetric]; exact paint
      obtain ⟨l,wire⟩ := wires.direct ⟨t,pos⟩ (src s) neq.symm (pairReverse F pair) k back
      exact ⟨rfl,(P.route_iff _ _ _).mpr ⟨neq.symm,.inr ⟨l,.edge wire⟩⟩⟩
    have size : 2*halfOffset F t+5=5 := by omega
    have atT (s) := (all s (dest s) (hit s)).1
    choose pos bound using fun s => R.all t (dest s) (atT s)
    let g := R.physical t
    have paint (s) : C.colour (f s) (g (pos s))=some (Residual.protect (P.label i h).val) := by
      change C.colour (f s) (R.site (R.option t (pos s)))=_
      rw [bound]; exact (all s (dest s) (hit s)).2
    have injective : Function.Injective pos := by
      intro s r eq
      have es := paint s
      have er := paint r
      rw [eq,C.symmetric] at es
      rw [C.symmetric] at er
      exact f.injective (C.proper es er)
    have distinct : i.val≠t.val := fun e => neq (Subtype.ext e)
    have apart (s j) : f s≠g j := by
      intro eq
      exact F.colourDisjoint distinct eq (Or.inl rfl) (pairCarry F pair (Or.inl rfl))
    apply Choice.short t neq pair size
    refine ⟨⟨pos,injective⟩,paint,apart,?_⟩
    intro s aligned
    have srcRim : OnRim (F.site i.val) (f s) (f (s+1)) :=
      ⟨pentPos F long i five s,.inl ⟨rfl,congrArg (F.site i.val) (pentNext F long i five s)⟩⟩
    have dstRim : OnRim (F.site t.val) (g (pos s)) (g (pos (s+1))) := by
      rcases aligned with forward|backward
      · refine ⟨index F long t (pos s),.inl ⟨rfl,?_⟩⟩
        change F.site t.val (index F long t (pos (s+1)))=_
        change pos s+1=pos (s+1) at forward
        rw [←forward,indexNext]
      · refine ⟨index F long t (pos (s+1)),.inr ⟨?_,rfl⟩⟩
        change F.site t.val (index F long t (pos s))=_
        change pos (s+1)+1=pos s at backward
        rw [←backward,indexNext]
    exact noCommonGap F C fr mc i.val t.val distinct pair _ _ _ _ srcRim dstRim _ (paint s) (paint (s+1))



omit [DecidableEq X] [Fintype O] in
private theorem common {n : Nat} [NeZero n] (C : Partial G (Fin 6)) (mc : Maximum C) (size : n=5)
    {a b h k : Fin 6} (ab : a≠b) (hk : h≠k) (U : Boundary C 5 a b) (V : Boundary C n a b)
    (p : Spokes C U.site V.site h) (q : Spokes C U.site V.site k) : False := by
  subst n
  exact Shared.shared C mc ab hk U V p q

omit [DecidableEq X] [Fintype O] in
open TriangleFreeTotal.LocalModel in
theorem splitPentagons {n m : Nat} [NeZero n] [NeZero m] (C : Partial G (Fin 6)) (mc : Maximum C)
    (ns : n=5) (ms : m=5) {a b h k : Fin 6} (ab : a≠b) (hk : h≠k)
    (U : Boundary C 5 a b) (V : Boundary C n a b) (W : Boundary C m a b)
    (apart : DisjointSites V.site W.site) (p : Spokes C U.site V.site h) (q : Spokes C U.site W.site k) : False := by
  subst n; subst m
  apply excludeCharts profiles5 profiles5 coversFive coversFive _ C mc ab hk U V W apart p q
  intro i j
  have only : i=0 := Subsingleton.elim _ _
  subst i
  exact certified55Row0 j

theorem separation (noFive : G.CliqueFree 5) (mc : Maximum C)
    (wires : SingleWires F long C fr P) :
    ∀ i : Singles F sel, 2*halfOffset F i+5=5 → ∀ a b : Fin 3, a≠b →
      Full Sigma.fst P.route i a → Full Sigma.fst P.route i b →
      Group Sigma.fst P.route i a ∨ Group Sigma.fst P.route i b := by
  intro i five a b ne fa fb
  rcases classify F long C fr P noFive mc wires i five a fa with big|⟨j,_,pj,nj,sj⟩
  · exact Or.inl big
  rcases classify F long C fr P noFive mc wires i five b fb with big|⟨k,_,pk,nk,sk⟩
  · exact Or.inr big
  exfalso
  let u := boundaryOf C F (i:=i.val) (j:=i.val) (fr _) (pentPos F long i five) (pentNext F long i five) (.inl ⟨rfl,rfl⟩)
  let v := boundaryOf C F (fr j.val) (index F long j) (indexNext F long j) (pairReverse F pj)
  let w := boundaryOf C F (fr k.val) (index F long k) (indexNext F long k) (pairReverse F pk)
  have diff : Residual.protect (P.label i a).val≠Residual.protect (P.label i b).val := by
    intro e
    exact ne ((P.label i).injective (Subtype.ext (Fin.ext (congrArg (fun x : Fin 6 => x.val) e))))
  by_cases eq : j=k
  · subst k
    exact common C mc nj (F.distinct _) diff u v sj sk
  · have apart : DisjointSites v.site w.site := by
      intro s t same
      exact F.colourDisjoint (fun e => eq (Subtype.ext e)) same
        (pairCarry F pj (Or.inl rfl)) (pairCarry F pk (Or.inl rfl))
    exact splitPentagons C mc nj nk (F.distinct _) diff u v w apart sj sk

#print axioms FourColorableTotal.Pentagons.splitPentagons
#print axioms FourColorableTotal.Pentagons.separation
end FourColorableTotal.Pentagons
