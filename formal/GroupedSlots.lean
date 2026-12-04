module

public import FiveGroup
public import GroupBudget

@[expose] public section
namespace FourColorableTotal.Density

open Finset SimpleGraph TriangleFreeTotal.Slots PlanarTotal.Closure.OptionDirections
open PlanarTotal.Closure.PartDensity
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable {J : SimpleGraph W} [DecidableRel J.Adj] {owner : W → I} (D : Data J owner)

structure Packet (i : I) where
  dir : Fin 3
  receiver : I
  back : Fin 3
  count : (fibre univ (source J owner) i).card=13
  five : (bucket D i dir).card=5
  long : 7≤lengthOf owner receiver
  arrives : ∀ d∈bucket D i dir, owner d.snd=receiver ∧ D.route d.snd back=some d.fst

variable {D}
omit [Fintype I] in
private theorem fixedSource {i j : I} (g : Packet D i) (f : Packet D j)
    (same : f.receiver=g.receiver) (slot : f.back=g.back) (seven : lengthOf owner g.receiver=7) : i=j := by
  classical
  by_contra neq
  let A := bucket D i g.dir
  let B := bucket D j f.dir
  have separate : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro d ha hb
    exact neq (((mem_filter.mp (mem_filter.mp ha).1).2).symm.trans (mem_filter.mp (mem_filter.mp hb).1).2)
  have data (d : J.Dart) (hd : d∈A∪B) : owner d.snd=g.receiver ∧ D.route d.snd g.back=some d.fst := by
    rcases mem_union.mp hd with a|b
    · exact g.arrives d a
    · simpa only [same,slot] using f.arrives d b
  have bound : (A∪B).card≤(fibre univ owner g.receiver).card := by
    apply Finset.card_le_card_of_injOn (fun d : J.Dart => d.snd)
    · intro d hd
      exact mem_filter.mpr ⟨mem_univ _,(data d hd).1⟩
    · intro d hd e he eq
      change d.snd=e.snd at eq
      have painted := (data d hd).2
      rw [eq] at painted
      exact Dart.ext _ _ (Prod.ext (Option.some.inj (painted.symm.trans (data e he).2)) eq)
  rw [Finset.card_union_of_disjoint separate] at bound
  change (bucket D i g.dir).card+(bucket D j f.dir).card≤lengthOf owner g.receiver at bound
  rw [g.five,f.five,seven] at bound
  omega

variable (D)
omit [Fintype I] in
theorem makePacket
    (sparse : ∀ i, lengthOf owner i=5 → D.meetsDouble i=false →
      (fibre univ (source J owner) i).card≤12 ∨ ∃ h, ¬Nearly owner D.route i h)
    (separate : ∀ i, lengthOf owner i=5 → D.meetsDouble i=false → ∀ a b : Fin 3,
      a≠b → Full owner D.route i a → Full owner D.route i b → Group owner D.route i a ∨ Group owner D.route i b)
    (i : I) (five : lengthOf owner i=5) (excess : 12<(fibre univ (source J owner) i).card) :
    Nonempty (Packet D i) := by
  classical
  let A := fibre univ (source J owner) i
  have plain : D.meetsDouble i=false := by
    cases met : D.meetsDouble i with
    | false => rfl
    | true => exact False.elim ((Nat.not_le_of_gt excess) (cheap D five met))
  obtain small|⟨s,miss⟩ := sparse i five plain
  · exact False.elim ((Nat.not_le_of_gt excess) small)
  let n := fun h => (bucket D i h).card
  have sum : (∑ h,n h)=A.card := by
    simpa [n,bucket,A,fibre] using
      (Finset.card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=direction D) (fun _ _ => mem_univ _)).symm
  have low : n s≤3 := by
    by_contra! high
    exact miss (nearOfFour D five plain s high)
  change 12<A.card at excess
  obtain ⟨total,a,b,ab,na,nb⟩ := twoFull n ⟨s,low⟩ (bucketBound D five plain) (by omega)
  have ret (h) (count : n h=5) (group : Group owner D.route i h) : Nonempty (Packet D i) := by
    obtain ⟨t,k,big,back⟩ := group
    refine ⟨⟨h,t,k,sum ▸ total,count,big,?_⟩⟩
    intro d hd
    obtain ⟨atI,route⟩ := bucketData D five plain hd
    exact back d.fst atI d.snd route
  rcases separate i five plain a b ab (fullOfFive D five plain a na.ge) (fullOfFive D five plain b nb.ge) with g|g
  · exact ret a na g
  · exact ret b nb g

omit [Fintype I] in
/-- Five darts with one reverse terminal cannot share that terminal on a
seven-site part with a second five-dart group. -/
theorem collect (assign : ∀ i, lengthOf owner i=5 → 12<(fibre univ (source J owner) i).card →
    Nonempty (Packet D i)) : Nonempty (Charges J owner) := by
  classical
  let A (i : I) := fibre univ (source J owner) i
  let offer (i : I) : Option (Packet D i) :=
    if ok : lengthOf owner i=5 ∧ 12<(A i).card then some (assign i ok.1 ok.2).some else none
  let paid (d : J.Dart) := match offer (source J owner d) with
    | some g => decide (direction D d=g.dir)
    | none => false
  let slot (d : J.Dart) := ((offer (source J owner d)).map Packet.back).getD 0
  have sent (i : I) (g : Packet D i) (yes : offer i=some g) :
      (A i).filter (fun d => paid d=true)=bucket D i g.dir := by
    ext d
    simp only [A,bucket,fibre,mem_filter,mem_univ,true_and]
    by_cases src : source J owner d=i
    · subst i
      simp [paid,yes]
    · simp [src]
  have extract (d : J.Dart) (paidD : paid d=true) :
      ∃ g : Packet D (source J owner d), offer (source J owner d)=some g ∧
        d∈bucket D (source J owner d) g.dir ∧ g.back=slot d := by
    cases yes : offer (source J owner d) with
    | none => simp [paid,yes] at paidD
    | some g =>
      refine ⟨g,rfl,?_,by simp [slot,yes]⟩
      rw [←sent _ g yes]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,paidD⟩
  refine ⟨⟨paid,D.lengths,?_,?_,?_⟩⟩
  · intro d pay
    obtain ⟨g,_,inG,_⟩ := extract d pay
    have dest := (g.arrives d inG).1
    change 7≤lengthOf owner (owner d.snd)
    rw [dest]; exact g.long
  · intro t seven
    let inc := fibre (univ.filter (fun d : J.Dart => paid d=true)) (target J owner) t
    have provenance (d : J.Dart) (hd : d∈inc) :
        ∃ g : Packet D (source J owner d), offer (source J owner d)=some g ∧
          g.receiver=t ∧ g.back=slot d := by
      obtain ⟨keep,atT⟩ := mem_filter.mp hd
      obtain ⟨g,yes,inG,back⟩ := extract d (mem_filter.mp keep).2
      exact ⟨g,yes,(g.arrives d inG).1.symm.trans atT,back⟩
    have bound (k : Fin 3) : (fibre inc slot k).card≤5 := by
      by_cases empty : (fibre inc slot k)=∅
      · simp [empty]
      obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨mem,atK⟩ := mem_filter.mp hd
      obtain ⟨g,yes,dest,back⟩ := provenance d mem
      have sub : fibre inc slot k ⊆ (A (source J owner d)).filter (fun e => paid e=true) := by
        intro e he
        obtain ⟨memE,atK'⟩ := mem_filter.mp he
        obtain ⟨f,_,tar,sl⟩ := provenance e memE
        have who : source J owner e=source J owner d :=
          (fixedSource g f (tar.trans dest.symm) ((sl.trans atK').trans (back.trans atK).symm)
            (dest ▸ seven)).symm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,who⟩,(mem_filter.mp (mem_filter.mp memE).1).2⟩
      have z := card_le_card sub
      rwa [sent _ g yes,g.five] at z
    have count := Finset.sum_le_sum (s:=(univ : Finset (Fin 3))) (fun k _ => bound k)
    have all := Finset.card_eq_sum_card_fiberwise (s:=inc) (t:=univ) (f:=slot) (fun _ _ => mem_univ _)
    change inc.card≤15
    change inc.card=∑ k, (fibre inc slot k).card at all
    simpa only [←all,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using count
  · intro i five
    by_cases big : 12<(A i).card
    · right
      let g := (assign i five big).some
      have yes : offer i=some g := by simp [offer,five,big,g]
      have size := g.five
      have split := Finset.card_filter_add_card_filter_not (s:=A i) (p:=fun d => paid d=true)
      simp only [Bool.not_eq_true,sent i g yes,size] at split
      have total : (A i).card=13 := g.count
      change ((A i).filter _).card≤8 ∧ ((A i).filter _).card≤5
      rw [sent i g yes,size]; omega
    · exact .inl (Nat.le_of_not_gt big)

#print axioms FourColorableTotal.Density.collect
end FourColorableTotal.Density
