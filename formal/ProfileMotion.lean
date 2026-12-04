module
public import SpokeTables.Shapes
@[expose] public section

namespace TriangleFreeTotal.LocalModel
open SimpleGraph PlanarTotal.MaximalKempe
variable {n : Nat} [NeZero n]

def sign (b : Bool) (x : Fin n) := if b then -x else x

def motion (a : Fin n) (b : Bool) : Fin n ≃ Fin n where
  toFun x := sign b x+a
  invFun x := sign b (x-a)
  left_inv x := by cases b <;> simp [sign]
  right_inv x := by cases b <;> simp [sign]

theorem oriented (a : Fin n) (r : Bool) (i : Fin n) :
    Neighbours (motion a r i) (motion a r (i+1)) := by
  cases r
  · left; simp [motion,sign]; abel
  · right; simp [motion,sign]; abel

theorem preserves (a : Fin n) (r : Bool) {i j : Fin n} :
    Neighbours (motion a r i) (motion a r j) ↔ Neighbours i j := by
  cases r <;> simp only [Neighbours,motion,Equiv.coe_fn_mk,sign,ite_false,ite_true,Bool.false_eq_true]
  · constructor <;> rintro (h|h)
    · left; linear_combination (norm := abel) h
    · right; linear_combination (norm := abel) h
    · left; linear_combination (norm := abel) h
    · right; linear_combination (norm := abel) h
  · constructor <;> rintro (h|h)
    · right; linear_combination (norm := abel) h
    · left; linear_combination (norm := abel) h
    · right; linear_combination (norm := abel) h
    · left; linear_combination (norm := abel) h

def ValidMap (p : Fin 5 → Fin n) := (∀ i j, p i=p j → i=j) ∧ ∀ i, ¬Neighbours (p i) (p (i+1))

def Cover (t : Nat) (charts : Fin t → Fin 5 → Fin n) := ∀ p : Fin 5 → Fin n, ValidMap p →
  ∃ (j : Fin t) (a : Fin n) (b : Bool), ∀ i, p i=motion a b (charts j i)

def ZeroForms (t : Nat) (charts : Fin t → Fin 5 → Fin n) := ∀ b c d e : Fin n,
  let p := ![0,b,c,d,e]
  (∀ i j : Fin 5, p i=p j → i=j) → (∀ i, ¬Neighbours (p i) (p (i+1))) →
  ∃ j r, ∀ i, p i=sign r (charts j i)

theorem coverOfZero {t : Nat} (charts : Fin t → Fin 5 → Fin n) (forms : ZeroForms t charts) : Cover t charts := by
  intro p hp
  let a := p 0
  let z (i : Fin 5) := p i-a
  have atZ (i : Fin 5) : motion a false (z i)=p i := by simp [z,motion,sign]
  have inj (i j) (eq : z i=z j) : i=j := hp.1 i j (by rw [←atZ i,←atZ j,eq])
  have gap (i) : ¬Neighbours (z i) (z (i+1)) :=
    fun near => hp.2 i (atZ i ▸ atZ (i+1) ▸ (preserves a false).mpr near)
  have tab : ![0,z 1,z 2,z 3,z 4]=z := by
    funext i
    fin_cases i <;> simp [z,a]
  have f := forms (z 1) (z 2) (z 3) (z 4)
  dsimp only at f
  rw [tab] at f
  obtain ⟨j,r,eq⟩ := f inj gap
  exact ⟨j,a,r,fun i => by
    change p i=sign r (charts j i)+a
    rw [←eq]; exact (sub_add_cancel (p i) a).symm⟩

set_option synthInstance.maxHeartbeats 2000000
set_option synthInstance.maxSize 500
set_option maxHeartbeats 400000000
set_option maxRecDepth 300000

theorem coversFive : Cover 1 profiles5 := by
  apply coverOfZero
  unfold ZeroForms Neighbours sign
  decide +kernel

end TriangleFreeTotal.LocalModel
