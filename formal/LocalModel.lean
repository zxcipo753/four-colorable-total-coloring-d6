module

public import RimModels

@[expose] public section

namespace TriangleFreeTotal.LocalModel
open Finset
variable {n m : Nat} [NeZero n] [NeZero m]

abbrev Node (n m : Nat) := Fin 5 ⊕ (Fin n ⊕ Fin m)
abbrev Edge (n m : Nat) := Node n m ⊕ (Fin 5 ⊕ Fin 5)
def u (i : Fin 5) : Node n m := .inl i
def v (i : Fin n) : Node n m := .inr (.inl i)
def w (i : Fin m) : Node n m := .inr (.inr i)
def rim (x : Node n m) : Edge n m := .inl x
def hSpoke (s : Fin 5) : Edge n m := .inr (.inl s)
def kSpoke (s : Fin 5) : Edge n m := .inr (.inr s)

def ends (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) : Edge n m → Node n m × Node n m
  | .inl (.inl i) => (u i,u (i+1))
  | .inl (.inr (.inl i)) => (v i,v (i+1))
  | .inl (.inr (.inr i)) => (w i,w (i+1))
  | .inr (.inl i) => (u i,v (p i))
  | .inr (.inr i) => (u i,w (q i))

def arc (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (e : Edge n m × Bool) : Node n m × Node n m :=
  if e.2 then (ends p q e.1).swap else ends p q e.1

def Access (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (x : Node n m) (c : Fin 4) : Prop :=
  c=0 ∨ c=1 ∨ (c=2 ∧ ∃ i, x=u i ∨ x=v (p i)) ∨ (c=3 ∧ ∃ i, x=u i ∨ x=w (q i))

instance (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (x : Node n m) (c : Fin 4) :
    Decidable (Access p q x c) := by unfold Access; infer_instance

/-- A certificate has a proper four-colour partial assignment on the
specified edge set, an exterior-compatible palette, and at most two blanks. -/
structure Sound (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (ink : Edge n m → Option (Fin 4)) : Prop where
  faithful : ∀ e f, arc p q e=arc p q f → e=f
  proper : ∀ e f, (arc p q e).1=(arc p q f).1 → (ink e.1).isSome=true →
    ink e.1=ink f.1 → (arc p q e).2=(arc p q f).2
  allowed : ∀ e c, ink e.1=some c → Access p q (arc p q e).1 c
  blanks : ((univ : Finset (Edge n m)).filter (fun e => ink e=none)).card≤2

def idx : Edge n m → Nat
  | .inl (.inl i) => i.val
  | .inl (.inr (.inl i)) => 5+i.val
  | .inl (.inr (.inr i)) => 5+n+i.val
  | .inr (.inl i) => 5+n+m+i.val
  | .inr (.inr i) => 10+n+m+i.val

def readInk (row : List Nat) (e : Edge n m) : Option (Fin 4) :=
  let c := row.getD (idx e) 4
  if h : c<4 then some ⟨c,h⟩ else none

theorem arc_reverse (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (e : Edge n m) (b : Bool) :
    arc p q (e,!b)=(arc p q (e,b)).swap := by cases b <;> simp [arc]

end TriangleFreeTotal.LocalModel

namespace TriangleFreeTotal.Region
open PlanarTotal.MaximalKempe Finset
variable {X K E : Type*} [Fintype X] [Fintype E] [DecidableEq E]
variable {G : SimpleGraph X} (R : Region G E) (C : Partial G K)
open scoped Classical

theorem threeBlanks (mc : Maximum C) (ink : E → Option K) (proper : R.MatchingOn ink)
    (available : R.Available C ink)
    (blanks : ((univ : Finset E).filter (fun e => ink e=none)).card≤2)
    (e f g : E) (ef : e≠f) (eg : e≠g) (fg : f≠g)
    (old : ∀ j∈({e,f,g} : Finset E), C.colour (R.arc (j,false)).1 (R.arc (j,false)).2=none) : False := by
  classical
  let A := (univ : Finset E).filter (fun j => (ink j).isSome)
  let B := (univ : Finset E).filter (fun j => (C.colour (R.arc (j,false)).1 (R.arc (j,false)).2).isSome)
  have newEq : (univ.filter (fun z : E × Bool => (ink z.1).isSome=true))=A ×ˢ (univ : Finset Bool) := by
    ext z; simp [A]
  have same (j : E) (b : Bool) :
      C.colour (R.arc (j,b)).1 (R.arc (j,b)).2 = C.colour (R.arc (j,false)).1 (R.arc (j,false)).2 := by
    cases b
    · rfl
    · have back := R.reverse j false
      simp only [Bool.not_false] at back
      rw [back]; exact C.symmetric _ _
  have oldEq : R.inside C=B ×ˢ (univ : Finset Bool) := by
    ext z; simp [inside,B,same z.1 z.2]
  have keep := R.noGain C ink mc proper available
  rw [newEq,oldEq] at keep
  simp only [card_product,card_univ,Fintype.card_bool] at keep
  have counts := card_filter_add_card_filter_not (s:=univ) (p:=fun j : E => (ink j).isSome=true)
  have split := card_filter_add_card_filter_not (s:=univ) (p:=fun j : E =>
    (C.colour (R.arc (j,false)).1 (R.arc (j,false)).2).isSome=true)
  have lower : 3≤((univ : Finset E).filter (fun j =>
      ¬(C.colour (R.arc (j,false)).1 (R.arc (j,false)).2).isSome=true)).card := by
    have inc : ({e,f,g} : Finset E)⊆univ.filter (fun j => ¬(C.colour (R.arc (j,false)).1 (R.arc (j,false)).2).isSome=true) := by
      intro j mem
      exact mem_filter.mpr ⟨mem_univ _,by simp [old j mem]⟩
    simpa [ef,eg,fg] using card_le_card inc
  have missing : ((univ : Finset E).filter (fun j => ¬(ink j).isSome=true)).card≤2 := by
    simpa only [Option.isSome_iff_ne_none,ne_eq,not_not] using blanks
  change A.card+_= _ at counts
  change B.card+_= _ at split
  omega

end TriangleFreeTotal.Region
