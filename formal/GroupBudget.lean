module

public import Closure.PartDensity
import all Closure.PartDensity

@[expose] public section

namespace FourColorableTotal.Density
open Finset SimpleGraph PlanarTotal.Closure
open PlanarTotal.Closure.Transversal PlanarTotal.Closure.PartDensity

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
variable (J : SimpleGraph W) [DecidableRel J.Adj] (owner : W → I)

/-- Only pentagons of degree sum thirteen need a charge. Their five
paid darts terminate on a part of length at least seven. -/
structure Charges where
  paid : J.Dart → Bool
  sizes : ∀ i, lengthOf owner i = 5 ∨ 7 ≤ lengthOf owner i
  far : ∀ d, paid d = true → 7 ≤ lengthOf owner (target J owner d)
  seven : ∀ i, lengthOf owner i=7 →
    (fibre (univ.filter (fun d => paid d=true)) (target J owner) i).card≤15
  pentagon : ∀ i, lengthOf owner i = 5 →
    (fibre univ (source J owner) i).card ≤ 12 ∨
    ((fibre univ (source J owner) i).filter (fun d => paid d = false)).card ≤ 8 ∧
    ((fibre univ (source J owner) i).filter (fun d => paid d = true)).card ≤ 5

omit [Fintype I] in
theorem degreeBudget (charges : Charges J owner) (sub : ∀ w, J.degree w ≤ 3)
    (S : Finset I) : let t := partUnion owner S
    2*(J.induce (↑t : Set W)).edgeFinset.card + 18*S.card ≤ 6*t.card := by
  classical
  let R := kept J owner S
  let B := R.filter (fun d => charges.paid d=true)
  let o := fun i => (fibre R (source J owner) i).card
  let p := fun i => (fibre B (source J owner) i).card
  let q := fun i => (fibre B (target J owner) i).card
  have retained {d : J.Dart} (hd : d ∈ R) : source J owner d∈S ∧ target J owner d∈S :=
    (Finset.mem_filter.mp hd).2
  have oo : ∑ i∈S, o i = R.card := sumFibres R S _ (fun _ h => (retained h).1)
  have pp : ∑ i∈S, p i = B.card := sumFibres B S _ (fun _ h => (retained (Finset.mem_filter.mp h).1).1)
  have qq : ∑ i∈S, q i = B.card := sumFibres B S _ (fun _ h => (retained (Finset.mem_filter.mp h).1).2)
  have nn : ∑ i∈S, lengthOf owner i = (partUnion owner S).card :=
    Finset.sum_card_fiberwise_eq_card_filter univ S owner
  have empty {i} (short : lengthOf owner i < 7) : q i = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hb,e⟩ := Finset.mem_filter.mp hd
    have far := charges.far d (Finset.mem_filter.mp hb).2
    rw [e] at far
    omega
  have each (i : I) : 5*o i + q i + 90 ≤ 30*lengthOf owner i + p i := by
    rcases charges.sizes i with eq|long
    · have z := empty (i:=i) (by omega)
      rcases charges.pentagon i eq with cheap|⟨eight,five⟩
      · have small : o i ≤ 12 :=
          (Finset.card_le_card (fibreMono (Finset.subset_univ R) _ i)).trans cheap
        omega
      · let A := fibre R (source J owner) i
        have pa : A.filter (fun d => charges.paid d=true) = fibre B (source J owner) i := by
          ext d; simp [A,B,fibre,and_assoc,and_comm,and_left_comm]
        have np : (A.filter (fun d => charges.paid d=false)).card ≤ 8 := by
          exact (Finset.card_le_card (Finset.filter_subset_filter _ (fibreMono (Finset.subset_univ R) _ i))).trans eight
        have yes : p i ≤ 5 := by
          change (fibre B (source J owner) i).card ≤ 5
          rw [←pa]
          exact (Finset.card_le_card (Finset.filter_subset_filter _ (fibreMono (Finset.subset_univ R) _ i))).trans five
        have split := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun d => charges.paid d=true)
        simp only [Bool.not_eq_true,pa] at split
        change p i + (A.filter (fun d => charges.paid d=false)).card = o i at split
        omega
    · have out : o i ≤ 3*lengthOf owner i := (atEnd J owner sub R i).1
      by_cases large : 8 ≤ lengthOf owner i
      · have inc : q i ≤ 3*lengthOf owner i := (atEnd J owner sub B i).2
        omega
      · have seven : lengthOf owner i=7 := by omega
        have cap := charges.seven i seven
        have inc : q i≤15 := (Finset.card_le_card (fibreMono
          (Finset.filter_subset_filter _ (Finset.subset_univ R)) (target J owner) i)).trans cap
        omega
  have all := Finset.sum_le_sum (s:=S) (fun i _ => each i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,oo,pp,qq,nn,Finset.sum_const,smul_eq_mul] at all
  have edges : R.card = 2*(J.induce (↑(partUnion owner S) : Set W)).edgeFinset.card := keptCard J owner S
  dsimp
  omega

theorem chargeTransversal (charges : Charges J owner) (sub : ∀ w, J.degree w ≤ 3) :
    ∃ f : I → W, (∀ i, owner (f i)=i) ∧ ∀ i j, i≠j → ¬J.Adj (f i) (f j) :=
  densityTransversal J owner sub (degreeBudget J owner charges sub)

#print axioms FourColorableTotal.Density.chargeTransversal

end FourColorableTotal.Density
