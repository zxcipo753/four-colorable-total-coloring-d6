module

public import NearDirections
public import SingleInsertion

@[expose] public section
namespace FourColorableTotal.Support

open PlanarTotal PlanarTotal.Closure PlanarTotal.Closure.Residual
open MaximalKempe RimRotation RotateBlank GenuineLinks LinkConcentration
open RankedFrames MarkedRotations TriangleInsertion SubfamilyMarks MinimalFamily SingleFamily
open TriangleFreeTotal Finset
open scoped Classical

variable {X O : Type*} {G : SimpleGraph X} (C : Partial G (Fin 6)) (F : Family X (Fin 6) O)
variable (sel : O → Prop) (i : O) (pos : Fin 5 ≃ Fin (2*F.half i+1))

def Touch (h : Hue) (s : Fin 5) : Prop :=
  ∃ j, sel j ∧ i≠j ∧ Carries F j (protect h) ∧ ∃ t, F.site j t=F.site i (pos s)

def Lead (a h : Hue) (s : Fin 5) : Prop :=
  ∃ j, sel j ∧ i≠j ∧ Carries F j (protect a) ∧ ∃ t, C.colour (F.site i (pos s)) (F.site j t)=some (protect h)

def Supports (a h : Hue) (s : Fin 5) : Prop := Touch F sel i pos h s ∨ Lead C F sel i pos a h s

def Hit (P : Choice F) (active : O → Prop) (a h : Hue) (s : Fin 5) : Prop :=
  (∃ j, active j ∧ At P j (F.site i (pos s)) h) ∨ Ban C P active i (pos s) a (protect h)

private theorem fourConnected : ∀ (good kind : Fin 5 → Bool) (gap : Fin 5),
    (∀ s, s≠gap → good s=true) →
    (∀ s, good s=true → good (s+1)=true → kind s=kind (s+1)) →
    ∀ s t, good s=true → good t=true → kind s=kind t := by decide +kernel

theorem allButOne (support : Fin 5 → Prop) (large : 4≤(univ.filter support).card) :
    ∃ g, ∀ s, s≠g → support s := by
  classical
  have split := card_filter_add_card_filter_not (s:=(univ : Finset (Fin 5))) (p:=support)
  simp only [card_univ,Fintype.card_fin] at split
  have atMost : (univ.filter fun s => ¬support s).card≤1 := by omega
  by_cases empty : ∃ g, ¬support g
  · obtain ⟨g,no⟩ := empty
    refine ⟨g,fun s ne => ?_⟩
    by_contra bad
    exact ne ((card_le_one_iff.mp atMost) (mem_filter.mpr ⟨mem_univ _,bad⟩) (mem_filter.mpr ⟨mem_univ _,no⟩))
  · exact ⟨0,fun s _ => not_not.mp (fun n => empty ⟨s,n⟩)⟩

variable [Fintype X] [DecidableEq X] [Fintype O]
theorem oneHit (fr : ∀ j, Frame C (F.site j) (F.first j) (F.second j)) (mc : Maximum C)
    (five : 2*F.half i+1=5) (step : ∀ s, pos (s+1)=pos s+1)
    (P : Choice F) (active : O → Prop) (incl : ∀ j, active j → sel j) (out : ¬active i)
    (a h : Hue) (own : Carries F i (protect a)) (dense : 4≤(univ.filter (Supports C F sel i pos a h)).card) :
    ∀ s t, Hit C F i pos P active a h s → Hit C F i pos P active a h t → s=t := by
  classical
  let T := Touch F sel i pos h
  let L := Lead C F sel i pos a h
  have gap {s t} (u : T s) (v : L t) (close : pos t=pos s-1 ∨ pos t=pos s ∨ pos t=pos s+1) : False := by
    obtain ⟨d,_,_,hd,l,first⟩ := u
    obtain ⟨j,_,ij,aj,k,second⟩ := v
    exact RimContacts.windowNoLink C mc F fr ij own aj hd l (pos s) (pos t) k first close second
  let good (s) := decide (T s ∨ L s)
  let kind (s) := decide (L s)
  obtain ⟨g,supp⟩ := allButOne _ dense
  have same (s t) (x : T s ∨ L s) (y : T t ∨ L t) : kind s=kind t := by
    apply fourConnected good kind g (fun z ne => decide_eq_true (supp z ne)) _ s t (decide_eq_true x) (decide_eq_true y)
    intro z q r
    have x : T z ∨ L z := of_decide_eq_true q
    have y : T (z+1) ∨ L (z+1) := of_decide_eq_true r
    by_cases l : L z <;> by_cases m : L (z+1)
    · simp [kind,l,m]
    · exact False.elim (gap (y.resolve_right m) l (.inl (by rw [step,add_sub_cancel_right])))
    · exact False.elim (gap (x.resolve_right l) m (.inr (.inr (step z))))
    · simp [kind,l,m]
  have mixed {s t} (x : T s) (y : L t) : False := by
    have notL : ¬ L s := fun v => gap x v (.inr (.inl rfl))
    have eq := same s t (.inl x) (.inr y)
    simp [kind,notL,y] at eq
  have contact {s j} (aj : active j) (mark : At P j (F.site i (pos s)) h) : T s :=
    ⟨j,incl j aj,fun e => out (e ▸ aj),(locate mark).2,(locate mark).1⟩
  have link {s j z} (aj : active j) (mark : At P j z a) (col : C.colour (F.site i (pos s)) z=some (protect h)) : L s := by
    obtain ⟨⟨t,rfl⟩,cj⟩ := locate mark
    exact ⟨j,incl j aj,fun e => out (e ▸ aj),cj,t,col⟩
  have leadTo {s} (l : L s) : ∃ j, LinksTo C F i (protect h) (pos s) j := by
    obtain ⟨j,_,ne,cj,t,col⟩ := l
    exact ⟨j,ne,t,col,protect a,own,cj⟩
  intro s t left right
  rcases left with ⟨j,aj,m⟩|⟨j,x,aj,m,cx⟩ <;> rcases right with ⟨k,ak,n⟩|⟨k,y,ak,n,cy⟩
  · obtain ⟨⟨l,le⟩,hj⟩ := locate m
    obtain ⟨⟨v,ve⟩,hk⟩ := locate n
    have sameJ := RimContacts.sameCircle C mc F fr five (fun e => out (e ▸ aj)) (fun e => out (e ▸ ak)) hj hk
      (pos s) (pos t) l v le ve
    subst k
    exact pos.injective ((F.site i).injective ((marksOnOne m n).1 rfl))
  · exact False.elim (mixed (contact aj m) (link ak n cy))
  · exact False.elim (mixed (contact ak n) (link aj m cx))
  · have seen := link aj m cx
    have many (v : Fin (2*F.half i+1)) (ne : v≠pos g) : ∃ j, LinksTo C F i (protect h) v j := by
      obtain ⟨u,rfl⟩ := pos.surjective v
      exact leadTo ((supp u (fun e => ne (congrArg pos e))).resolve_left (fun touch => mixed touch seen))
    obtain ⟨target,_,_,all⟩ := concentrated C mc F fr i (protect h) (pos g) many
    obtain ⟨⟨l,le⟩,hj⟩ := locate m
    obtain ⟨⟨v,ve⟩,hk⟩ := locate n
    have first := all (pos s) j ⟨fun e => out (e ▸ aj),l,le.symm ▸ cx,protect a,own,hj⟩
    have second := all (pos t) k ⟨fun e => out (e ▸ ak),v,ve.symm ▸ cy,protect a,own,hk⟩
    have eq := first.trans second.symm
    rw [←eq] at n
    have xy := (marksOnOne m n).1 rfl
    rw [←xy] at cy
    rw [C.symmetric] at cx cy
    exact pos.injective ((F.site i).injective (C.proper cx cy))

end FourColorableTotal.Support
