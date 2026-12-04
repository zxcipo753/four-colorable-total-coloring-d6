module

public import RotationCompanion

@[expose] public section
namespace FourColorableTotal.Rotation

open PlanarTotal.MaximalKempe PlanarTotal.RotateBlank PlanarTotal.GenuineLinks
open PlanarTotal.RimRotation PlanarTotal.RetagRotation PlanarTotal.RankedFrames
open PlanarTotal.TriangleIsolation
variable {V I : Type*} {G : SimpleGraph V}
variable (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)
abbrev Angles := (i : I) → Fin (2*F.half i+1)

def Rotated (r : Angles F) (flip : I → Bool) (D : Partial G (Fin 6)) : Prop :=
  (∀ i, Frame D (shift (F.site i) (r i))
    (if flip i then F.second i else F.first i) (if flip i then F.first i else F.second i)) ∧
  ∀ x y, (∀ i, ¬OnRim (F.site i) x y) → D.colour x y=C.colour x y

def Clean (D : Partial G (Fin 6)) (p h : Fin 6) (i : I) (n : Fin (2*F.half i+1)) :=
  D.colour (F.site i n) (F.site i (n+2))≠some p ∧ D.colour (F.site i n) (F.site i (n+2))≠some h

private theorem stableSwap {p h i} : Stable C F p h i ↔ Stable C F h p i := by
  constructor <;> rintro ⟨n,offA,offB⟩ <;> exact ⟨n,offB,offA⟩

private theorem stableClean {p h i n r f D} (rot : Rotated C F r f D)
    (both : Clear C F p h (F.site i n) (F.site i (n+2))) : Clean F D p h i n :=
  ⟨fun e => both.1 (rotatedPossible C F D r f rot.1 rot.2 e),
   fun e => both.2 (rotatedPossible C F D r f rot.1 rot.2 e)⟩

private theorem onCompanion
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (noFive : G.CliqueFree 5) {i r s} (long : 2≤F.half i)
    (own : Carries F i r) (unstable : ¬Stable C F r s i)
    {q f B} (base : Rotated C F q f B) :
    ∃ j n, 2≤F.half j ∧ Stable C F r s j ∧
      OnRim (F.site j) (F.site i n) (F.site i (n+2)) ∧ Clean F B r s i n := by
  obtain ⟨j,big,stable,on0,on2⟩ := companion C F fr noFive long own unstable
  have noR (n) : B.colour (F.site i n) (F.site i (n+2))≠some r := fun e =>
    noStepTwo long _ _ ((possibleAt C F fr own n).mp (rotatedPossible C F B q f base.1 base.2 e))
  by_cases col : B.colour (F.site i 0) (F.site i (0+2))=some s
  · refine ⟨j,2,big,stable,on2,noR _,?_⟩
    intro second
    rw [zero_add,B.symmetric] at col
    have eq := congrArg Fin.val ((F.site i).injective (B.proper col second))
    simp (disch := omega) [Fin.val_add,Nat.mod_eq_of_lt] at eq
  · exact ⟨j,0,big,stable,on0,noR _,col⟩

/-- The anchors of the long rims work jointly, and the anchors of the short
rims remain free for the subsequent escaping-component switch. -/
theorem simultaneous [Fintype V] [DecidableEq V] [Fintype I]
    (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
    (cover : ∀ x y, G.Adj x y → C.colour x y=none →
      ∃ i, sameEdge x y (F.site i (start _)) (F.site i (finish _)))
    (noFive : G.CliqueFree 5) (p h : Fin 6) (f : I → Bool) :
    ∃ a : Angles F, (∀ i, F.half i=1 → a i=0) ∧
      ∀ q B, (∀ j, 2≤F.half j → q j=a j) → Rotated C F q f B →
      ∀ i, 2≤F.half i → (Carries F i p ∨ Carries F i h) →
        ∃ n, a i=n+1 ∧ Clean F B p h i n := by
  classical
  let fixed (i : I) : Fin (2*F.half i+1) :=
    if st : Stable C F p h i then st.choose else 0
  let initial (i : I) : Fin (2*F.half i+1) := fixed i+1
  obtain ⟨S,_,_,frames,_,_,off,_⟩ := completeRotation C F fr cover initial f
  have base : Rotated C F initial f S.colouring := ⟨frames,off⟩
  let mixed (i : I) := Carries F i p ∨ Carries F i h
  have witnesses (i : I) (big : 2≤F.half i) (active : mixed i) (bad : ¬Stable C F p h i) :
      ∃ n, ∃ j, 2≤F.half j ∧ Stable C F p h j ∧
        OnRim (F.site j) (F.site i n) (F.site i (n+2)) ∧ Clean F S.colouring p h i n := by
    rcases active with hp|hh
    · obtain ⟨j,n,t⟩ := onCompanion C F fr noFive big hp bad base
      exact ⟨n,j,t⟩
    · obtain ⟨j,n,l,st,on,x,y⟩ := onCompanion C F fr noFive big hh
        (fun z => bad ((stableSwap C F).mpr z)) base
      exact ⟨n,j,l,(stableSwap C F).mpr st,on,y,x⟩
  let n (i : I) : Fin (2*F.half i+1) :=
    if ok : 2≤F.half i ∧ mixed i ∧ ¬Stable C F p h i then
      (witnesses i ok.1 ok.2.1 ok.2.2).choose else fixed i
  let a (i : I) : Fin (2*F.half i+1) := if 2≤F.half i then n i+1 else 0
  refine ⟨a,fun i short => by simp [a,short],?_⟩
  intro q B same rot i big active
  refine ⟨n i,by simp [a,big],?_⟩
  by_cases st : Stable C F p h i
  · apply stableClean C F rot
    simpa [n,fixed,st] using st.choose_spec
  · have ok : 2≤F.half i ∧ mixed i ∧ ¬Stable C F p h i := ⟨big,active,st⟩
    have thisN : n i=(witnesses i ok.1 ok.2.1 ok.2.2).choose := by simp [n,ok]
    obtain ⟨j,long,universal,on,clean⟩ := (witnesses i ok.1 ok.2.1 ok.2.2).choose_spec
    have angle : q j=initial j := by rw [same j long]; simp [a,n,initial,long,universal]
    have old := frames j
    have newFrame := rot.1 j
    rw [angle] at newFrame
    have agree := agreeOnRim B S.colouring _ newFrame old ((shiftRim ..).mpr on)
    rw [thisN]
    exact ⟨fun e => clean.1 (agree.symm.trans e),fun e => clean.2 (agree.symm.trans e)⟩

#print axioms FourColorableTotal.Rotation.simultaneous
end FourColorableTotal.Rotation
