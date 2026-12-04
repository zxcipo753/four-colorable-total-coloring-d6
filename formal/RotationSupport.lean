module

public import GenuineLinks
public import PreparedRims

@[expose] public section

namespace FourColorableTotal.Rotation

open PlanarTotal.MaximalKempe PlanarTotal.RotateBlank PlanarTotal.GenuineLinks
open PlanarTotal.RetagRotation
variable {V I : Type*} {G : SimpleGraph V}
variable (C : Partial G (Fin 6)) (F : Family V (Fin 6) I)

def Possible (s : Fin 6) (x y : V) : Prop :=
  C.colour x y = some s ∨ ∃ j, Carries F j s ∧ OnRim (F.site j) x y

def Clear (p h : Fin 6) (x y : V) : Prop :=
  ¬Possible C F p x y ∧ ¬Possible C F h x y

def Stable (p h : Fin 6) (i : I) : Prop :=
  ∃ n, Clear C F p h (F.site i n) (F.site i (n+2))

theorem reversePossible {s x y} (e : Possible C F s x y) : Possible C F s y x := by
  rcases e with e | ⟨j, hue, rim⟩
  · exact .inl ((C.symmetric _ _).trans e)
  · exact .inr ⟨j, hue, onSymm rim⟩

theorem reverseClear {p h x y} (e : Clear C F p h x y) : Clear C F p h y x :=
  ⟨fun f => e.1 (reversePossible C F f), fun f => e.2 (reversePossible C F f)⟩

variable (fr : ∀ i, Frame C (F.site i) (F.first i) (F.second i))
include fr in
theorem possibleAt {s j} (hue : Carries F j s) (n) {y} :
    Possible C F s (F.site j n) y ↔ OnRim (F.site j) (F.site j n) y := by
  refine ⟨?_, fun e => .inr ⟨j,hue,e⟩⟩
  rintro (e | ⟨l,col,on⟩)
  · apply (fr j).covers
    rcases hue with rfl | rfl
    · exact .inl e
    · exact .inr e
  · by_cases eq : j=l
    · subst l; exact on
    obtain ⟨m,atSite⟩ := hasSite on
    exact False.elim (F.colourDisjoint eq atSite.symm hue col)

include fr in
theorem adjacent {s x y} (e : Possible C F s x y) : G.Adj x y := by
  rcases e with e | ⟨j,_,m,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact C.supported e
  · exact (fr j).along m
  · exact ((fr j).along m).symm

theorem neighbours {k : ℕ} (site : Fin (2*k+1) ↪ V) {n y}
    (on : OnRim site (site n) y) : y=site (n-1) ∨ y=site (n+1) := by
  obtain ⟨m,⟨atN,other⟩|⟨atN,other⟩⟩ := on
  · rw [site.injective atN]
    exact .inr other
  · rw [site.injective atN,add_sub_cancel_right]
    exact .inl other

private theorem stepDistinct {k : ℕ} (hk : 2≤k) :
    (2 : Fin (2*k+1)) ≠ 1 ∧ (3 : Fin (2*k+1)) ≠ 0 := by
  constructor <;> intro e <;> apply_fun Fin.val at e <;>
    simp [Nat.mod_eq_of_lt (show 3<2*k+1 by omega),
      Nat.mod_eq_of_lt (show 2<2*k+1 by omega), Nat.mod_eq_of_lt (show 1<2*k+1 by omega)] at e

theorem noStepTwo {k : ℕ} (hk : 2≤k) (site : Fin (2*k+1) ↪ V)
    (n) : ¬OnRim site (site n) (site (n+2)) := by
  intro on
  rcases neighbours site on with e | e
  · have eq := eq_sub_iff_add_eq.mp (site.injective e)
    have z : n+(3 : Fin (2*k+1))=n+0 := by
      have three : (2 : Fin (2*k+1))+1=3 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 3<2*k+1 by omega), Nat.mod_eq_of_lt (show 2<2*k+1 by omega), Nat.mod_eq_of_lt (show 1<2*k+1 by omega)]
      simpa only [add_assoc,three,add_zero] using eq
    exact (stepDistinct hk).2 (add_left_cancel z)
  · exact (stepDistinct hk).1 (add_left_cancel (site.injective e))

/-- Edges that can acquire one active colour during any joint rotation. -/
theorem rotatedPossible (D : Partial G (Fin 6))
    (r : (i : I) → Fin (2*F.half i+1)) (f : I → Bool)
    (frames : ∀ i, Frame D (shift (F.site i) (r i))
      (if f i then F.second i else F.first i) (if f i then F.first i else F.second i))
    (fixed : ∀ x y, (∀ i, ¬OnRim (F.site i) x y) → D.colour x y=C.colour x y)
    {x y s} (e : D.colour x y=some s) : Possible C F s x y := by
  classical
  by_cases existsRim : ∃ i, OnRim (F.site i) x y
  · obtain ⟨i,on⟩ := existsRim
    apply Or.inr
    refine ⟨i,?_,on⟩
    rcases edgeCases D _ (frames i) ((shiftRim ..).mpr on) with ⟨_,none'⟩ | a | b
    · simp [e] at none'
    · have := Option.some.inj (e.symm.trans a)
      cases z : f i <;> simp [z,Carries] at * <;> tauto
    · have := Option.some.inj (e.symm.trans b)
      cases z : f i <;> simp [z,Carries] at * <;> tauto
  · exact .inl ((fixed _ _ (fun i on => existsRim ⟨i,on⟩)).symm.trans e)

end FourColorableTotal.Rotation
