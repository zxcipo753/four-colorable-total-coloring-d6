module

public import Slots
public import NearDirections
import all Closure.PhysicalOptions

@[expose] public section

namespace TriangleFreeTotal
open Finset SimpleGraph PlanarTotal PlanarTotal.Closure
open MaximalKempe RimRotation RotateBlank OptionDirections SelectionNetwork PortSelection SingleFamily PartDensity
open scoped Classical

section Physical
variable {W I X D : Type*} {G : SimpleGraph X} {owner : W → I} {m : I → Nat}
variable [Fintype W] [DecidableEq W] [DecidableEq I]
variable {J H : SimpleGraph W} [DecidableRel H.Adj]
variable {ex : Exclusions owner D} (R : SingleRims G owner m)

omit [Fintype W] [DecidableEq W] in
theorem onlyOneSlot (route : W → Fin 3 → Option W) {v : W} {h : Fin 3}
    (only : ∀ k, k≠h → route v k=none) : (active route v).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  have eq {k} (hk : k∈active route v) : k=h := by
    by_contra no
    simp [active,only k no] at hk
  intro a b ha hb; exact (eq ha).trans (eq hb).symm

def threePositions (j : Fin (2*m i+5)) : Finset (Fin (2*m i+5)) := {j-1,j,j+1}

omit [DecidableEq I] in
theorem threePositionsCard (i : I) (j : Fin (2*m i+5)) : (threePositions j).card=3 := by
  have forward (k : Fin (2*m i+5)) : k≠k+1 := (show (cycleGraph (2*m i+5)).Adj k (k+1) by rw [cycleGraph_adj]; right; abel).ne
  have one : j-1≠j := fun eq => forward (j-1) (by rw [sub_add_cancel]; exact eq)
  have two : j-1≠j+1 := by
    intro eq
    have degree := cycleGraph_degree_three_le (v:=j)
    rw [cycleGraph_degree_two_le] at degree; simp [eq] at degree
  simp [threePositions,one,two,forward]

def touchesDouble (E : Exclusions owner D) (i : I) := ∃ v d, owner v=i ∧ E.atDouble v=some d

noncomputable def physicalData (routes : LocalRoutes J R ex)
    (sub : ∀ {x y}, H.Adj x y → J.Adj x y) : Slots.Data H owner := by
  classical
  let met (i : I) := decide (touchesDouble ex i)
  have touched (i : I) (yes : met i=true) : touchesDouble ex i := of_decide_eq_true yes
  have untouched (i : I) (no : met i=false) : ¬touchesDouble ex i := of_decide_eq_false no
  refine ⟨routes.route,ex.neighbours,?_,?_,?_,met,?_,?_,?_⟩
  · intro d
    exact (routes.cover ⟨d.toProd,sub d.adj⟩).imp (ex.neighbour_iff _ _).mpr id
  · intro v
    cases hd : ex.atDouble v with
    | none =>
      have cap := Finset.card_filter_le (univ : Finset (Fin 3)) (fun k => (routes.route v k).isSome=true)
      simpa [Exclusions.neighbours,hd,active] using cap
    | some d =>
      obtain ⟨h,only⟩ := routes.atContact _ _ hd
      have one := onlyOneSlot routes.route only
      have two := ex.atMostTwo v
      omega
  · intro i
    rw [R.partLength]
    by_cases z : m i=0
    · left; omega
    · right; omega
  · intro i five yes
    obtain ⟨j,block⟩ := routes.window i ((R.partLength i).symm.trans five) (touched i yes)
    let B := (threePositions j).map (R.option i)
    refine ⟨B,?_,?_,?_⟩
    · intro w hw; obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.belongs _ _⟩
    · simp [B,threePositionsCard]
    · intro w hw; obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨h,only⟩ := block k (by simpa [threePositions] using hk)
      exact onlyOneSlot routes.route only
  · intro i five yes
    obtain ⟨u,d,who,hu⟩ := (touched i yes)
    exact ex.twoInPart i d (fun v hv e he => routes.oneDouble i ((R.partLength i).symm.trans five) v u e d hv who he hu)
  · intro i _ no v who
    have absent : ¬touchesDouble ex i := untouched i no
    cases hd : ex.atDouble v with
    | none => simp [Exclusions.neighbours,hd]
    | some d => exact False.elim (absent ⟨v,d,who,hd⟩)
end Physical

end TriangleFreeTotal
