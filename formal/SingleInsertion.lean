module

public import CriticalFamily
public import Closure.SingleFamily

@[expose] public section
namespace FourColorableTotal.Support

open PlanarTotal PlanarTotal.Closure PlanarTotal.Closure.Residual
open MaximalKempe RimRotation RotateBlank MarkedRotations TriangleInsertion SubfamilyMarks
open SingleFamily
variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}

private theorem colours (i : Singles F sel) :
    ((F.first i.val=protect (protectedHue F i)) ∧ 4≤(F.second i.val).val) ∨
    ((F.second i.val=protect (protectedHue F i)) ∧ 4≤(F.first i.val).val) := by
  rcases i.property.2 with ⟨left,right⟩|⟨left,right⟩
  · exact .inl ⟨Fin.ext (by simp [protectedHue,protect,left]),right⟩
  · exact .inr ⟨Fin.ext (by simp [protectedHue,protect,not_lt.mpr right]),right⟩

theorem setSingle (P : Choice F) (i : Singles F sel) (n : Fin (2*F.half i.val+1)) :
    ∃ Q : Choice F, (∀ j, j≠i.val → ∀ x c, At Q j x c ↔ At P j x c) ∧
      ∀ x c, At Q i.val x c ↔ x=F.site i.val n ∧ c=protectedHue F i := by
  classical
  let rev := decide ((F.first i.val).val<4)
  let Q : Choice F := ⟨Function.update P.anchor i.val n,Function.update P.reverse i.val rev⟩
  refine ⟨Q,?_,?_⟩
  · intro j ne x c
    simp [At,Choice.firstEnd,Choice.secondEnd,Choice.firstHue,Choice.secondHue,Q,ne]
  · have atN : Q.secondEnd i.val=F.site i.val n := by
      change F.site i.val (Function.update P.anchor i.val n i.val+0)=_; simp
    have plan : Q.secondHue i.val=protect (protectedHue F i) ∧ 4≤(Q.firstHue i.val).val := by
      rcases colours F i with ⟨e,high⟩|⟨e,high⟩
      · have low : (F.first i.val).val<4 := by rw [e]; exact (protectedHue F i).isLt
        have turn : rev=true := decide_eq_true low
        simpa only [Choice.secondHue,Choice.firstHue,Q,Function.update_self,turn,ite_true] using And.intro e high
      · have turn : rev=false := decide_eq_false (not_lt.mpr high)
        simpa only [Choice.secondHue,Choice.firstHue,Q,Function.update_self,turn,Bool.false_eq_true,ite_false] using And.intro e high
    intro x c
    have no : Q.firstHue i.val ≠ protect c := by
      intro e; have le := plan.2; rw [e] at le; exact (not_lt_of_ge le) c.isLt
    simp only [At,no,and_false,false_or,atN,plan.1,protectInj.eq_iff]
    tauto

theorem insertSingle (P : Choice F) (i : Singles F sel) (A : O → Prop)
    (ok : CompatibleOn P G A) (out : ¬A i.val) (n : Fin (2*F.half i.val+1))
    (free : ∀ j, A j → ∀ c, ¬At P j (F.site i.val n) c)
    (clear : ¬Blocked P A G i.val n (protectedHue F i)) :
    ∃ Q : Choice F, CompatibleOn Q G (fun j => j=i.val ∨ A j) := by
  obtain ⟨Q,keep,here⟩ := setSingle F P i n
  let x := F.site i.val n
  let Old (v : X) (a : Hue) := ∃ j, A j ∧ At P j v a
  have kinds {j v a} (use : j=i.val ∨ A j) (mark : At Q j v a) :
      (v=x ∧ a=protectedHue F i) ∨ Old v a := by
    rcases use with rfl|h
    · exact .inl ((here _ _).mp mark)
    · exact .inr ⟨j,h,(keep j (fun e => out (e ▸ h)) _ _).mp mark⟩
  have absent (c) : ¬Old x c := fun ⟨j,aj,t⟩ => free j aj c t
  have safe {w} (m : Old w (protectedHue F i)) : ¬G.Adj x w :=
    fun e => m.elim (fun j ⟨aj,t⟩ => clear ⟨j,w,aj,t,e⟩)
  refine ⟨Q,?_,?_⟩
  · intro j l z c d hj hl m n'
    rcases kinds hj m with ⟨e,t⟩|⟨j,aj,m⟩ <;> rcases kinds hl n' with ⟨f,r⟩|⟨l,al,n'⟩
    · exact t.trans r.symm
    · exact False.elim (absent d (e ▸ (show Old z d from ⟨l,al,n'⟩)))
    · exact False.elim (absent c (f ▸ (show Old z c from ⟨j,aj,m⟩)))
    · exact ok.one aj al m n'
  · intro j l z w c hj hl m n' edge
    rcases kinds hj m with ⟨e,t⟩|⟨j,aj,m⟩ <;> rcases kinds hl n' with ⟨f,r⟩|⟨l,al,n'⟩
    · exact edge.ne (e.trans f.symm)
    · exact safe (t ▸ (show Old w c from ⟨l,al,n'⟩)) (e ▸ edge)
    · exact safe (r ▸ (show Old z c from ⟨j,aj,m⟩)) (f ▸ edge.symm)
    · exact ok.independent aj al m n' edge

end FourColorableTotal.Support
