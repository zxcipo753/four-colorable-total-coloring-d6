module

public import DirectionSupport
public import PentagonIndices

@[expose] public section
namespace FourColorableTotal.Support

open PlanarTotal PlanarTotal.Closure PlanarTotal.Closure.Residual SimpleGraph
open MaximalKempe RimRotation RotateBlank GenuineLinks RankedFrames MarkedRotations TriangleInsertion
open SubfamilyMarks MinimalFamily SingleFamily TriangleFreeTotal Finset
open scoped Classical

variable {X O : Type*} {G : SimpleGraph X} (F : Family X (Fin 6) O) {sel : O → Prop}
variable (long : ∀ i : Singles F sel, 5≤2*F.half i.val+1) (C : Partial G (Fin 6))

def Sparse := ∀ (i : Singles F sel) (five : 2*halfOffset F i+5=5), ∃ h : Hue, h≠protectedHue F i ∧
  (univ.filter (Supports C F sel i.val (pentPos F long i five) (protectedHue F i) h)).card≤3

/-- In a minimal incompatible family one of the three outside directions
of every single pentagon supports at most three physical sites. -/
theorem pentagonSupport [Fintype X] [DecidableEq X] [DecidableRel G.Adj] [Fintype O]
    (S : Scheme G) (bound : ∀ x, G.degree x≤6) (mc : Maximum S.colouring)
    (rank : ∀ B, Valid B → ¬Better (ranks G) B S)
    (fr : ∀ j, Frame S.colouring (F.site j) (F.first j) (F.second j))
    (A : Finset O) (minimal : MinimalFailure F G A)
    (lens : ∀ i : Singles F (·∈A), 5≤2*F.half i.val+1) : Sparse F lens S.colouring := by
  classical
  intro i five
  let a := protectedHue F i
  let pos := pentPos F lens i five
  let active := fun j => j∈A.erase i.val
  have out : ¬active i.val := notMem_erase _ _
  have incl (j) (present : active j) : j∈A := (mem_erase.mp present).2
  obtain ⟨P,ok⟩ := minimal.2 _ (erase_ssubset i.property.1)
  have conflict (s : Fin 5) : (∃ j c, active j ∧ At P j (F.site i.val (pos s)) c) ∨
      Blocked P active G i.val (pos s) a := by
    by_contra! safe
    obtain ⟨Q,fits⟩ := insertSingle F P i active ok out (pos s) (by
      intro j pres c m; exact safe.1 j c pres m) safe.2
    apply minimal.1
    have use (j) (aj : j∈A) : j=i.val ∨ active j :=
      Or.imp_right (fun ne => mem_erase.mpr ⟨ne,aj⟩) (eq_or_ne j i.val)
    exact ⟨Q,fun {j l x c d} hj hl m n => fits.one (use j hj) (use l hl) m n,
      fun {j l x y c} hj hl m n => fits.independent (use j hj) (use l hl) m n⟩
  have sites (s : Fin 5) : ∃ h : Hue, h≠a ∧ Hit S.colouring F i.val pos P active a h s := by
    rcases conflict s with ⟨j,h,pres,mark⟩|bad
    · obtain ⟨⟨t,same⟩,hue⟩ := locate mark
      refine ⟨h,?_,.inl ⟨j,pres,mark⟩⟩
      intro e; subst h
      exact F.colourDisjoint ((mem_erase.mp pres).1) same hue (carriesProtected F i)
    · obtain ⟨c,early,_,ban⟩ := witnessed bound S mc rank F fr P active i.val out (carriesProtected F i) bad
      change c.val<a.val at early
      let h : Hue := ⟨c.val,lt_trans early a.isLt⟩
      have eq : protect h=c := Fin.ext rfl
      exact ⟨h,fun e => Nat.ne_of_lt early (congrArg Fin.val e),.inr (eq.symm ▸ ban)⟩
  by_contra! large
  choose hue other hit using sites
  have inj : Function.Injective hue := by
    intro s t eq
    apply oneHit S.colouring F (·∈A) i.val pos fr mc ((lengthEq F lens i).symm.trans five)
      (pentNext F lens i five) P active incl out a (hue s) (carriesProtected F i)
      (large (hue s) (other s)) s t (hit s) (eq ▸ hit t)
  have card := Fintype.card_le_of_injective hue inj
  simp at card

#print axioms FourColorableTotal.Support.pentagonSupport
end FourColorableTotal.Support
