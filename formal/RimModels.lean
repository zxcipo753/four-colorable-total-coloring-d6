module

public import PhysicalSlots
public import Replacement

@[expose] public section

namespace TriangleFreeTotal
open PlanarTotal PlanarTotal.Closure MaximalKempe RimRotation RotateBlank GenuineLinks
open OptionDirections SelectionNetwork PortSelection SingleFamily PartDensity
open SimpleGraph Finset

variable {X K : Type*} {G : SimpleGraph X} (C : Partial G K)

/-- Cyclic coordinates include both the original blank and the confinement
of either rim colour at every site. -/
structure Boundary (n : Nat) [NeZero n] (a b : K) where
  site : Fin n ↪ X
  edge : ∀ j, G.Adj (site j) (site (j+1))
  blank : ∃ j, C.colour (site j) (site (j+1))=none
  confined : ∀ j y, (C.colour (site j) y=some a ∨ C.colour (site j) y=some b) →
    y=site (j+1) ∨ y=site (j-1)

structure Spokes {n : Nat} [NeZero n] (u : Fin 5 ↪ X) (v : Fin n ↪ X) (h : K) where
  pos : Fin 5 ↪ Fin n
  paint : ∀ i, C.colour (u i) (v (pos i))=some h
  apart : ∀ i j, u i≠v j
  gap : ∀ i, ¬(pos i+1=pos (i+1) ∨ pos (i+1)+1=pos i)

def DisjointSites {n m : Nat} (r : Fin n ↪ X) (s : Fin m ↪ X) := ∀ i j, r i≠s j

def Neighbours {n : Nat} [NeZero n] (i j : Fin n) := i+1=j ∨ j+1=i

theorem neighbourEdge {n : Nat} [NeZero n] {f : Fin n ↪ X}
    (edge : ∀ i, G.Adj (f i) (f (i+1))) {i j : Fin n} (ne : Neighbours i j) : G.Adj (f i) (f j) := by
  rcases ne with e|e
  · exact e ▸ edge i
  · exact e ▸ (edge j).symm

variable {O : Type*} (F : Family X K O)
variable {i j : O} {n : Nat} [NeZero n]

def boundaryOf (fr : Frame C (F.site i) (F.first i) (F.second i))
    (pos : Fin n ≃ Fin (2*F.half i+1)) (step : ∀ k, pos (k+1)=pos k+1)
    (pair : (F.first i=F.first j ∧ F.second i=F.second j) ∨
      (F.first i=F.second j ∧ F.second i=F.first j)) : Boundary C n (F.first j) (F.second j) where
  site := pos.toEmbedding.trans (F.site i)
  edge k := by change G.Adj (F.site i (pos k)) (F.site i (pos (k+1))); rw [step]; exact fr.along _
  blank := by
    refine ⟨pos.symm (finish _),?_⟩
    change C.colour (F.site i (pos (pos.symm (finish _)))) (F.site i (pos (pos.symm (finish _)+1)))=none
    rw [step,pos.apply_symm_apply,endStep]
    exact fr.blank
  confined k y hit := by
    change C.colour (F.site i (pos k)) y=_ ∨ C.colour (F.site i (pos k)) y=_ at hit
    have here : OnRim (F.site i) (F.site i (pos k)) y := by
      apply fr.covers
      rcases pair with ⟨a,b⟩|⟨a,b⟩
      · simpa only [a,b] using hit
      · simpa only [a,b,or_comm] using hit
    change y=F.site i (pos (k+1)) ∨ y=F.site i (pos (k-1))
    rcases here with ⟨l,⟨eq,close⟩|⟨eq,close⟩⟩
    · have e := (F.site i).injective eq
      rw [step,e]; exact Or.inl close
    · have e := (F.site i).injective eq
      have backward : pos (k-1)=l := by
        apply add_right_cancel (b:=1)
        rw [←step,sub_add_cancel,e]
      rw [backward]; exact Or.inr close

end TriangleFreeTotal
