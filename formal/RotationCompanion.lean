module

public import RotationSupport

@[expose] public section

namespace FourColorableTotal.Rotation

open PlanarTotal.MaximalKempe PlanarTotal.RotateBlank PlanarTotal.GenuineLinks

variable {V I : Type*} {G : SimpleGraph V}
variable (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
variable (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))

private theorem bothNeighbours {k : ℕ} (site : Fin (2*k+1) ↪ V)
    {m y z} (ne : y≠z) (ey : OnRim site (site m) y) (ez : OnRim site (site m) z) :
    (site (m-1)=y ∧ site (m+1)=z) ∨ (site (m-1)=z ∧ site (m+1)=y) := by
  rcases neighbours site ey with a|a <;> rcases neighbours site ez with b|b <;> grind

private theorem oppositeIndex {k : ℕ} (m : Fin (2*k+1)) : (m-1)+2=m+1 := by
  have two : (1 : Fin (2*k+1))+1=2 := by
    apply Fin.ext; simp [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]
  rw [←two,←add_assoc,sub_add_cancel]

private theorem smallCycle {k : ℕ} (small : k<2) (a b : Fin (2*k+1)) (ab : a≠b) :
    a+1=b ∨ b+1=a := by
  interval_cases k <;> revert a b <;> decide

private theorem fiveImpossible {k : ℕ} (site : Fin (2*k+1) ↪ V) (size : k=2)
    (rim : ∀ i, G.Adj (site i) (site (i+1))) (two : ∀ i, G.Adj (site i) (site (i+2)))
    (noFive : G.CliqueFree 5) : False := by
  classical
  subst k
  apply noFive (Finset.univ.map site)
  refine ⟨?_,by simp⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  have diff : i≠j := fun eq => ne (congrArg site eq)
  rcases (show ∀ a b : Fin 5, a≠b → a+1=b ∨ b+1=a ∨ a+2=b ∨ b+2=a by decide) i j diff with e|e|e|e
  · exact e ▸ rim i
  · exact e ▸ (rim j).symm
  · exact e ▸ two i
  · exact e ▸ (two j).symm

include fr in
/-- Three consecutive edges of the step-two cycle locate a companion
whose opposite chord avoids every possible occurrence of either hue. -/
theorem companion {i r s} (noFive : G.CliqueFree 5) (long : 2≤F.half i)
    (own : Carries F i r) (unstable : ¬Stable C F r s i) :
    ∃ j, 2≤F.half j ∧ Stable C F r s j ∧
      OnRim (F.site j) (F.site i 0) (F.site i (0+2)) ∧
      OnRim (F.site j) (F.site i 2) (F.site i (2+2)) := by
  classical
  have chord (n) : Possible C F s (F.site i n) (F.site i (n+2)) := by
    by_contra absent
    exact unstable ⟨n,fun e => noStepTwo long _ n ((possibleAt C F fr own n).mp e),absent⟩
  have seven : 3≤F.half i := by
    by_contra! small
    exact fiveImpossible (F.site i) (by omega) (fr i).along (fun n => adjacent C F fr (chord n)) noFive
  let x := F.site i
  have plus24 : (2 : Fin (2*F.half i+1))+2=4 := by
    apply Fin.ext; simp (disch := omega) [Fin.val_add,Nat.mod_eq_of_lt]
  have plus46 : (4 : Fin (2*F.half i+1))+2=6 := by
    apply Fin.ext; simp (disch := omega) [Fin.val_add,Nat.mod_eq_of_lt]
  have diff04 : x 0≠x 4 := by
    intro e; have t := congrArg Fin.val (x.injective e)
    simp (disch := omega) [Nat.mod_eq_of_lt] at t
  have diff02 : x 0≠x 2 := by
    intro e; have t := congrArg Fin.val (x.injective e)
    simp (disch := omega) [Nat.mod_eq_of_lt] at t
  have diff06 : x 0≠x 6 := by
    intro e; have t := congrArg Fin.val (x.injective e)
    simp (disch := omega) [Nat.mod_eq_of_lt] at t
  have diff26 : x 2≠x 6 := by
    intro e; have t := congrArg Fin.val (x.injective e)
    simp (disch := omega) [Nat.mod_eq_of_lt] at t
  have e20 : Possible C F s (x 2) (x 0) := reversePossible C F (by simpa only [zero_add] using chord 0)
  have e24 : Possible C F s (x 2) (x 4) := by simpa only [plus24] using chord 2
  have e46 : Possible C F s (x 4) (x 6) := by simpa only [plus46] using chord 4
  have carrier : ∃ j, Carries F j s ∧ ∃ m, F.site j m=x 2 := by
    rcases e20 with a|⟨j,h,on⟩
    · rcases e24 with b|⟨j,h,on⟩
      · exact False.elim (diff04 (C.proper a b))
      · exact ⟨j,h,hasSite on⟩
    · exact ⟨j,h,hasSite on⟩
  obtain ⟨j,hue,m,at2⟩ := carrier
  have atSite {a b : V} {n} (pos : F.site j n=a) (q : Possible C F s a b) :
      OnRim (F.site j) a b := by subst a; exact (possibleAt C F fr hue n).mp q
  have rim20 := atSite at2 e20
  have rim24 := atSite at2 e24
  obtain ⟨t,at4⟩ := hasSite (onSymm rim24)
  have rim46 := atSite at4 e46
  have around2 := bothNeighbours _ diff04 (at2 ▸ rim20 : OnRim _ (F.site j m) _) (at2 ▸ rim24 : OnRim _ (F.site j m) _)
  have around4 := bothNeighbours _ diff26 (at4 ▸ onSymm rim24 : OnRim _ (F.site j t) _) (at4 ▸ rim46 : OnRim _ (F.site j t) _)
  have clear : Clear C F r s (x 0) (x 4) := by
    constructor
    · intro q
      have on := (possibleAt C F fr own 0).mp q
      rcases neighbours x on with e|e
      · have t := congrArg Fin.val (eq_sub_iff_add_eq.mp (x.injective e))
        simp (disch := omega) [Fin.val_add,Nat.mod_eq_of_lt] at t
      · have t := congrArg Fin.val (x.injective e)
        simp (disch := omega) [Nat.mod_eq_of_lt] at t
    · intro q
      have on := atSite at4 (reversePossible C F q)
      rw [←at4] at on
      rcases neighbours (F.site j) on with e|e <;> rcases around4 with ⟨a,b⟩|⟨a,b⟩ <;> grind
  have stable : Stable C F r s j := by
    refine ⟨m-1,?_⟩
    rw [oppositeIndex]
    rcases around2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact clear
    · exact reverseClear C F clear
  have big : 2≤F.half j := by
    by_contra! small
    obtain ⟨u,at0⟩ := hasSite (onSymm rim20)
    have ne : u≠t := fun e => diff04 (at0.symm.trans ((congrArg (F.site j) e).trans at4))
    apply clear.2
    apply Or.inr; refine ⟨j,hue,?_⟩
    rcases smallCycle small u t ne with e|e
    · exact ⟨u,.inl ⟨at0.symm,e.symm ▸ at4.symm⟩⟩
    · exact ⟨t,.inr ⟨e.symm ▸ at0.symm,at4.symm⟩⟩
  exact ⟨j,big,stable,by simpa only [zero_add] using onSymm rim20,by simpa only [plus24] using rim24⟩

end FourColorableTotal.Rotation
