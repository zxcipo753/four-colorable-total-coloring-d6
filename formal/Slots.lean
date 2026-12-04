module

public import Closure.OptionDirections

@[expose] public section

namespace TriangleFreeTotal.Slots
open Finset SimpleGraph PlanarTotal.Closure.OptionDirections PlanarTotal.Closure.PartDensity
variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable (J : SimpleGraph W) [DecidableRel J.Adj] (owner : W → I)

structure Data where
  route : W → Fin 3 → Option W
  extra : W → Finset W
  cover : ∀ d : J.Dart, d.snd∈extra d.fst ∨ ∃ h, route d.fst h=some d.snd
  localSlots : ∀ v, (active route v).card+(extra v).card≤3
  lengths : ∀ i, lengthOf owner i=5 ∨ 7≤lengthOf owner i
  meetsDouble : I → Bool
  blocked : ∀ i, lengthOf owner i=5 → meetsDouble i=true →
    ∃ B⊆fibre univ owner i, 3≤B.card ∧ ∀ w∈B, (active route w).card≤1
  twoExtras : ∀ i, lengthOf owner i=5 → meetsDouble i=true →
    ∑ w∈fibre univ owner i, (extra w).card≤2
  noExtras : ∀ i, lengthOf owner i=5 → meetsDouble i=false → ∀ w, owner w=i → extra w=∅

variable {J owner} (P : Data J owner)

noncomputable def direction (d : J.Dart) : Fin 3 := by
  classical exact if yes : ∃ h, P.route d.fst h=some d.snd then yes.choose else 0

omit [Fintype I] [DecidableRel J.Adj] in
private theorem genuine {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (d : J.Dart) (start : owner d.fst=i) : P.route d.fst (direction P d)=some d.snd := by
  classical
  have yes : ∃ h, P.route d.fst h=some d.snd := (P.cover d).resolve_left (by simp [P.noExtras _ five plain _ start])
  simpa [direction,yes] using yes.choose_spec

omit [Fintype I] in
theorem degreeBound (v : W) : J.degree v ≤ (active P.route v).card+(P.extra v).card := by
  classical
  let A := (active P.route v).image (fun h => (P.route v h).getD v)
  have incl : J.neighborFinset v ⊆ A ∪ P.extra v := by
    intro w hw
    let d : J.Dart := ⟨(v,w),(J.mem_neighborFinset _ _).mp hw⟩
    rcases P.cover d with e | ⟨h,hh⟩
    · exact Finset.mem_union_right _ e
    · change P.route v h=some w at hh
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h,by simp [active,hh],by simp [hh]⟩)
  have a : A.card ≤ (active P.route v).card := Finset.card_image_le
  have upper := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  change (J.neighborFinset v).card≤_; omega

omit [Fintype I] in
theorem cheap {i : I} (five : lengthOf owner i=5) (met : P.meetsDouble i=true) :
    (fibre univ (source J owner) i).card ≤ 12 := by
  classical
  let A := fibre univ owner i
  let D := fibre univ (source J owner) i
  obtain ⟨B,inc,three,fixed⟩ := P.blocked i five met
  have loose (w : W) : (active P.route w).card ≤ 3 := by
    simpa [active] using Finset.card_filter_le (univ : Finset (Fin 3)) (fun h => (P.route w h).isSome=true)
  have ins := Finset.sum_le_sum (s:=B) (fun w hw => fixed w hw)
  have outs := Finset.sum_le_sum (s:=A\B) (fun w _ => loose w)
  have split := Finset.sum_sdiff inc (f:=fun w => (active P.route w).card)
  have card := Finset.card_sdiff_add_card_eq_card inc
  have nA : A.card=5 := five
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at ins outs
  change (A\B).card+B.card=A.card at card
  change (∑ w∈A\B, (active P.route w).card)+(∑ w∈B, (active P.route w).card) = ∑ w∈A, (active P.route w).card at split
  have nine : ∑ w∈A, (active P.route w).card ≤ 9 := by omega
  have small := P.twoExtras i five met
  have per := Finset.sum_le_sum (s:=A) (fun w _ => degreeBound P w)
  rw [Finset.sum_add_distrib] at per
  have total : D.card ≤ ∑ w∈A, J.degree w := by
    have eq : D.card = ∑ w∈A, (fibre D (fun d : J.Dart => d.fst) w).card :=
      Finset.card_eq_sum_card_fiberwise (fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩)
    rw [eq]
    apply Finset.sum_le_sum
    intro v _
    rw [←J.dart_fst_fiber_card_eq_degree]
    apply Finset.card_le_card
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩
  change ∑ w∈A, (P.extra w).card≤2 at small
  change D.card≤12; omega

noncomputable def bucket (i : I) (h : Fin 3) := fibre (fibre univ (source J owner) i) (direction P) h

omit [Fintype I] in
theorem bucketData {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    {h : Fin 3} {d : J.Dart} (hd : d∈bucket P i h) :
    owner d.fst=i ∧ P.route d.fst h=some d.snd := by
  obtain ⟨src,eq⟩ := Finset.mem_filter.mp hd
  have who : owner d.fst=i := (Finset.mem_filter.mp src).2
  exact ⟨who,eq ▸ genuine P five plain d who⟩

omit [Fintype I] in
theorem bucketInject {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (h : Fin 3) : Set.InjOn (fun (d : J.Dart) => d.fst) (↑(bucket P i h) : Set _) := by
  intro a ha b hb same
  obtain ⟨_,da⟩ := bucketData P five plain ha
  obtain ⟨_,db⟩ := bucketData P five plain hb
  change a.fst=b.fst at same
  rw [same] at da
  exact SimpleGraph.Dart.ext _ _ (Prod.ext same (Option.some.inj (da.symm.trans db)))

def Nearly (owner : W → I) (route : W → Fin 3 → Option W) (i : I) (h : Fin 3) :=
  ∃ g, owner g=i ∧ ∀ w, owner w=i → w≠g → ∃ z, route w h=some z

omit [Fintype I] in
theorem bucketBound {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (h : Fin 3) : (bucket P i h).card ≤ 5 := by
  have upper : (bucket P i h).card ≤ (fibre univ owner i).card :=
    Finset.card_le_card_of_injOn (fun d : J.Dart => d.fst)
      (fun _ hd => Finset.mem_filter.mpr ⟨mem_univ _,(bucketData P five plain hd).1⟩)
      (bucketInject P five plain h)
  exact upper.trans five.le

omit [Fintype I] in
theorem fullOfFive {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (h : Fin 3) (big : 5≤(bucket P i h).card) : Full owner P.route i h := by
  classical
  intro w who
  by_contra dead
  let A := fibre univ owner i
  have hw : w∈A := Finset.mem_filter.mpr ⟨mem_univ _,who⟩
  have cap : (bucket P i h).card≤(A.erase w).card := by
    apply Finset.card_le_card_of_injOn (fun d : J.Dart => d.fst) _ (bucketInject P five plain h)
    intro d hd
    obtain ⟨atI,edge⟩ := bucketData P five plain hd
    exact Finset.mem_erase.mpr ⟨fun eq => dead ⟨d.snd,eq ▸ edge⟩,Finset.mem_filter.mpr ⟨mem_univ _,atI⟩⟩
  have rem := Finset.card_erase_add_one hw
  change A.card=5 at five
  omega

omit [Fintype I] in
theorem nearOfFour {i : I} (five : lengthOf owner i=5) (plain : P.meetsDouble i=false)
    (h : Fin 3) (big : 4≤(bucket P i h).card) : Nearly owner P.route i h := by
  classical
  let A := fibre univ owner i
  have nA : A.card=5 := five
  have non : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases all : Full owner P.route i h
  · obtain ⟨g,mem⟩ := non
    exact ⟨g,(mem_filter.mp mem).2,fun w who _ => all w who⟩
  unfold Full at all
  push Not at all
  obtain ⟨g,hg,absent⟩ := all
  refine ⟨g,hg,?_⟩
  intro w hw ne
  by_contra dead
  have gm : g∈A := mem_filter.mpr ⟨mem_univ _,hg⟩
  have wm : w∈A.erase g := mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have cap : (bucket P i h).card≤((A.erase g).erase w).card := by
    apply Finset.card_le_card_of_injOn (fun d : J.Dart => d.fst) _ (bucketInject P five plain h)
    intro d hd
    obtain ⟨atI,edge⟩ := bucketData P five plain hd
    exact mem_erase.mpr ⟨fun eq => dead ⟨d.snd,eq ▸ edge⟩,mem_erase.mpr
      ⟨fun eq => absent d.snd (eq ▸ edge),mem_filter.mpr ⟨mem_univ _,atI⟩⟩⟩
  have first := card_erase_add_one gm
  have second := card_erase_add_one wm
  omega

theorem twoFull (n : Fin 3 → Nat) (small : ∃ h, n h≤3) (upper : ∀ h, n h≤5)
    (big : 12<∑ h, n h) : (∑ h,n h)=13 ∧ ∃ a b, a≠b ∧ n a=5 ∧ n b=5 := by
  rw [Fin.sum_univ_three] at big ⊢
  have a := upper 0
  have b := upper 1
  have c := upper 2
  obtain ⟨h,t⟩ := small
  fin_cases h
  · change n 0≤3 at t
    exact ⟨by omega,1,2,by decide,by omega,by omega⟩
  · change n 1≤3 at t
    exact ⟨by omega,0,2,by decide,by omega,by omega⟩
  · change n 2≤3 at t
    exact ⟨by omega,0,1,by decide,by omega,by omega⟩

end TriangleFreeTotal.Slots
