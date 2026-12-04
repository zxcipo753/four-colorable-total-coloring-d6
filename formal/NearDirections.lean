module

public import Closure.FamilyPentagon
import all Closure.FamilyPentagon

@[expose] public section

namespace TriangleFreeTotal
open PlanarTotal PlanarTotal.Closure SimpleGraph MaximalKempe RimRotation RotateBlank
open GenuineLinks LinkConcentration OptionDirections SelectionNetwork PortSelection SingleFamily

variable {X O V : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}
variable (long : ∀ i : Singles F sel, 5≤2*F.half i.val+1)
variable (C : Partial G (Fin 6)) (frames : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
variable {E : Pin V → Pin V → Prop} (P : Ports (rims F long C frames) E)

def opt (i : Singles F sel) (five : 2*halfOffset F i+5=5) (s : Fin 5) : Sites F (selected:=sel) :=
  ⟨i,Fin.cast five.symm s⟩

def Near (i : Singles F sel) (five : 2*halfOffset F i+5=5) (h : Fin 3) : Prop :=
  ∃ g : Fin 5, ∀ s, s≠g → ∃ w, P.route (opt F i five s) h=some w

/-- All near-full terminal routes identify the same physical single.
The displayed physical equalities also imply reverse injectivity. -/
inductive Receiver (i : Singles F sel) (five : 2*halfOffset F i+5=5) (h : Fin 3) : Prop where
  | contact (t : Singles F sel) (diff : i≠t) (all : ∀ s w, P.route (opt F i five s) h=some w →
      w.1=t ∧ physicalSite F long (opt F i five s)=physicalSite F long w) : Receiver i five h
  | link (t : Singles F sel) (diff : i≠t) (same : SamePair F i.val t.val)
      (all : ∀ s w, P.route (opt F i five s) h=some w →
      w.1=t ∧ C.colour (physicalSite F long (opt F i five s)) (physicalSite F long w)=
        some (Residual.protect (P.label i h).val)) : Receiver i five h

private theorem uniformFour : ∀ (good kind : Fin 5 → Bool) (gap : Fin 5),
    (∀ s, s≠gap → good s=true) →
    (∀ s, good s=true → good (s+1)=true → kind s=kind (s+1)) →
    ∀ s t, good s=true → good t=true → kind s=kind t := by
  decide +kernel

variable [Fintype X] [DecidableEq X] [Fintype O]

theorem nearReceiver (mc : Maximum C) (wires : SingleWires F long C frames P)
    (i : Singles F sel) (five : 2*halfOffset F i+5=5) (h : Fin 3) (dense : Near F long C frames P i five h) :
    Receiver F long C frames P i five h := by
  classical
  obtain ⟨g,cover⟩ := dense
  let src := opt F i five
  let pos := (finCongr five.symm).trans (index F long i)
  let site (s : Fin 5) := physicalSite F long (src s)
  let H := Residual.protect (P.label i h).val
  let a := Residual.protect (P.hue i)
  have own : Carries F i.val a := by dsimp [a]; rw [wires.hue]; exact carriesProtected F i
  have step (s : Fin 5) : pos (s+1)=pos s+1 := by
    change index F long i (Fin.cast five.symm (s+1))=_
    rw [castNext,indexNext]; rfl
  let good (s : Fin 5) := (P.route (src s) h).isSome
  let wired (s : Fin 5) := decide (∃ q, E (tip (P.variableAt (src s,h))) q)
  have seen {s} {w} (sw : P.route (src s) h=some w) : good s=true := by simp [good,sw]
  have get {s} (hs : good s=true) : ∃ w, P.route (src s) h=some w := by
    cases sw : P.route (src s) h with
    | none => simp [good,sw] at hs
    | some w => exact ⟨w,rfl⟩
  have meet {s w} (sw : P.route (src s) h=some w) (no : wired s=false) :
      site s=physicalSite F long w ∧ (P.label i h).val=P.hue w.1 :=
    P.meetOfUnwired _ _ _ sw (of_decide_eq_false no)
  have link {s} (yes : wired s=true) :
      ∃ (j : O) (k : Fin (2*F.half j+1)), sel j ∧ i.val≠j ∧
      Carries F j a ∧ C.colour (site s) (F.site j k)=some H := by
    obtain ⟨q,e⟩ := of_decide_eq_true yes
    exact wires.starts _ _ q e
  have contactHue {s w} (sw : P.route (src s) h=some w) (no : wired s=false) : Carries F w.1.val H := by
    dsimp [H]; rw [(meet sw no).2,wires.hue]; exact carriesProtected F _
  have mixed {s t w} (sw : P.route (src s) h=some w) (no : wired s=false) (yes : wired t=true)
      (near : pos t=pos s-1 ∨ pos t=pos s ∨ pos t=pos s+1) : False := by
    obtain ⟨j,k,_,ij,hj,e⟩ := link yes
    exact RimContacts.windowNoLink C mc F frames ij own hj (contactHue sw no)
      (index F long w.1 w.2) (pos s) (pos t) k (meet sw no).1.symm near e
  have next (s : Fin 5) (hs : good s=true) (ht : good (s+1)=true) : wired s=wired (s+1) := by
    obtain ⟨u,su⟩ := get hs
    obtain ⟨w,tw⟩ := get ht
    cases e : wired s <;> cases f : wired (s+1)
    · rfl
    · exact False.elim (mixed su e f (.inr (.inr (step s))))
    · exact False.elim (mixed tw f e (.inl (by rw [step,add_sub_cancel_right])))
    · rfl
  have uniform := uniformFour good wired g (fun s ne => by obtain ⟨w,sw⟩ := cover s ne; exact seen sw) next
  let r : Fin 5 := g+1
  have away : r≠g := (by decide : ∀ x : Fin 5, x+1≠x) g
  obtain ⟨w0,base⟩ := cover r away
  have i0 : i≠w0.1 := ((P.route_iff _ _ _).mp base).1
  cases root : wired r with
  | false =>
    apply Receiver.contact w0.1 i0
    intro s w hit
    have no := (uniform s r (seen hit) (seen base)).trans root
    refine ⟨Subtype.ext ?_, (meet hit no).1⟩
    exact RimContacts.sameCircle C mc F frames ((lengthEq F long i).symm.trans five)
      (fun e => ((P.route_iff _ _ _).mp hit).1 (Subtype.ext e)) (fun e => i0 (Subtype.ext e))
      (contactHue hit no) (contactHue base root) (pos s) (pos r) _ _ (meet hit no).1.symm (meet base root).1.symm
  | true =>
    have yes {s w} (hit : P.route (src s) h=some w) : wired s=true := (uniform s r (seen hit) (seen base)).trans root
    have raw {s : Fin 5} {j : O} {k} (ne : i.val≠j) (hj : Carries F j a)
        (e : C.colour (site s) (F.site j k)=some H) : LinksTo C F i.val H (pos s) j :=
      ⟨ne,k,e,a,own,hj⟩
    have hits (t : Fin (2*F.half i.val+1)) (ne : t≠pos g) : ∃ j, LinksTo C F i.val H t j := by
      obtain ⟨s,rfl⟩ := pos.surjective t
      obtain ⟨w,hit⟩ := cover s (fun eq => ne (congrArg pos eq))
      obtain ⟨j,k,_,ij,hj,e⟩ := link (yes hit)
      exact ⟨j,raw ij hj e⟩
    obtain ⟨j,ij,pair,all⟩ := concentrated C mc F frames i.val H (pos g) hits
    have ends {s w} (hit : P.route (src s) h=some w) : sel j ∧ ∃ k, C.colour (site s) (F.site j k)=some H := by
      obtain ⟨t,k,st,it,ht,e⟩ := link (yes hit)
      have eq := all (pos s) t (raw it ht e)
      subst t
      exact ⟨st,k,e⟩
    let target : Singles F sel := ⟨j,(ends base).1,singleOfSame F i.property.2 pair⟩
    have distinct : i≠target := fun e => ij (congrArg Subtype.val e)
    apply Receiver.link target distinct pair
    intro s w hit
    obtain ⟨k,e⟩ := (ends hit).2
    let z : Sites F (selected:=sel) := ⟨target,(index F long target).symm k⟩
    have eq : physicalSite F long z=F.site j k := congrArg (F.site j) ((index F long target).apply_symm_apply k)
    have actual : C.colour (site s) (physicalSite F long z)=some H := by rw [eq]; exact e
    obtain ⟨b,wire⟩ := wires.direct (src s) z distinct pair h actual
    have route := (P.route_iff (src s) h z).mpr ⟨distinct,Or.inr ⟨b,.edge wire⟩⟩
    have same := Option.some.inj (hit.symm.trans route)
    rw [same]; exact ⟨rfl,actual⟩

#print axioms TriangleFreeTotal.nearReceiver

end TriangleFreeTotal
