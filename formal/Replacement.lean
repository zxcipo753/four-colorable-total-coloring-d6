module

public import MaximalKempe

@[expose] public section

namespace TriangleFreeTotal
open PlanarTotal.MaximalKempe Finset
open scoped Classical

variable {V K E : Type*} {G : SimpleGraph V} [Fintype V] [Fintype E]

/-- An embedded finite set of unoriented edges, indexed in both directions. -/
structure Region (G : SimpleGraph V) (E : Type*) where
  arc : E × Bool ↪ V × V
  reverse : ∀ i b, arc (i,!b) = (arc (i,b)).swap
  edge : ∀ p, G.Adj (arc p).1 (arc p).2

namespace Region
variable (R : Region G E) (C : Partial G K)

noncomputable def support : Finset (V × V) := univ.map R.arc

omit [Fintype V] in
theorem mem_support {e : V × V} : e ∈ R.support ↔ ∃ p, R.arc p = e := by
  simp [support]

variable (ink : E → Option K)

def MatchingOn : Prop := ∀ p q : E × Bool, ∀ c,
  (R.arc p).1=(R.arc q).1 → ink p.1=some c → ink q.1=some c →
  (R.arc p).2=(R.arc q).2

def Available : Prop := ∀ p : E × Bool, ∀ c, ink p.1=some c → ∀ z,
  C.colour (R.arc p).1 z=some c → ((R.arc p).1,z)∈R.support

noncomputable def lookup (x y : V) : Option K := by
  classical exact if h : ∃ p, R.arc p=(x,y) then ink h.choose.1 else C.colour x y

omit [Fintype V] in
theorem lookup_on (p : E × Bool) : R.lookup C ink (R.arc p).1 (R.arc p).2=ink p.1 := by
  classical
  have h : ∃ q, R.arc q=((R.arc p).1,(R.arc p).2) := ⟨p,rfl⟩
  unfold lookup
  rw [dite_eq_left h, R.arc.injective h.choose_spec]

omit [Fintype V] in
theorem lookup_off {x y} (h : (x,y) ∉ R.support) : R.lookup C ink x y = C.colour x y := by
  classical simp [lookup,mt R.mem_support.mpr h]

omit [Fintype V] in
theorem opposite {x y : V} (h : (x,y) ∈ R.support) : (y,x) ∈ R.support := by
  obtain ⟨⟨i,b⟩,he⟩ := R.mem_support.mp h
  exact R.mem_support.mpr ⟨(i,!b),by rw [R.reverse,he]; rfl⟩

noncomputable def replace (prop : R.MatchingOn ink) (free : R.Available C ink) : Partial G K where
  colour := R.lookup C ink
  symmetric x y := by
    classical
    by_cases on : (x,y)∈R.support
    · obtain ⟨⟨i,b⟩,e⟩ := R.mem_support.mp on
      have r := R.reverse i b
      rw [e] at r
      simpa only [e,r,Prod.swap_prod_mk] using (R.lookup_on C ink (i,b)).trans (R.lookup_on C ink (i,!b)).symm
    · rw [R.lookup_off C ink on,R.lookup_off C ink (fun h => on (R.opposite h)),C.symmetric]
  supported := by
    intro x y c h
    by_cases on : (x,y)∈R.support
    · obtain ⟨p,eq⟩ := R.mem_support.mp on
      simpa only [eq] using R.edge p
    · exact C.supported ((R.lookup_off C ink on).symm.trans h)
  proper := by
    intro x y z c first second
    by_cases left : (x,y)∈R.support <;> by_cases right : (x,z)∈R.support
    · obtain ⟨p,ep⟩ := R.mem_support.mp left
      obtain ⟨q,eq⟩ := R.mem_support.mp right
      have l := R.lookup_on C ink p
      have r := R.lookup_on C ink q
      simp only [ep,eq] at l r
      simpa only [ep,eq] using prop p q c (by simp [ep,eq]) (l.symm.trans first) (r.symm.trans second)
    · obtain ⟨p,ep⟩ := R.mem_support.mp left
      have l := R.lookup_on C ink p
      simp only [ep] at l
      have h := free p c (l.symm.trans first) z (by simpa [ep,R.lookup_off C ink right] using second)
      exact False.elim (right (by simpa only [ep] using h))
    · obtain ⟨q,eq⟩ := R.mem_support.mp right
      have r := R.lookup_on C ink q
      simp only [eq] at r
      have h := free q c (r.symm.trans second) y (by simpa [eq,R.lookup_off C ink left] using first)
      exact False.elim (left (by simpa only [eq] using h))
    · exact C.proper ((R.lookup_off C ink left).symm.trans first) ((R.lookup_off C ink right).symm.trans second)

noncomputable def inside (B : Partial G K) := (univ : Finset (E × Bool)).filter
  (fun p => (B.colour (R.arc p).1 (R.arc p).2).isSome)

theorem insideCard (B : Partial G K) : (R.inside B).card =
    ((used B).filter (fun e => e∈R.support)).card := by
  classical
  have eq : (R.inside B).map R.arc = (used B).filter (fun e => e∈R.support) := by
    ext e
    simp only [inside,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,used,mem_support]
    constructor
    · rintro ⟨p,h,rfl⟩; exact ⟨h,p,rfl⟩
    · rintro ⟨h,p,rfl⟩; exact ⟨p,h,rfl⟩
  rw [←eq,Finset.card_map]

theorem noGain (maximal : Maximum C) (prop : R.MatchingOn ink) (free : R.Available C ink) :
    ((univ : Finset (E × Bool)).filter (fun p => (ink p.1).isSome)).card ≤ (R.inside C).card := by
  classical
  let B := R.replace C ink prop free
  have counted (p : E × Bool) : B.colour (R.arc p).1 (R.arc p).2 = ink p.1 := R.lookup_on C ink p
  have outside : (used B).filter (fun e => e∉R.support) = (used C).filter (fun e => e∉R.support) := by
    ext e; rcases e with ⟨x,y⟩
    by_cases h : (x,y)∈R.support
    · simp [h]
    · simp [used,h,B,replace,R.lookup_off C ink h]
  have old := Finset.card_filter_add_card_filter_not (s:=used C) (p:=fun e => e∈R.support)
  have new := Finset.card_filter_add_card_filter_not (s:=used B) (p:=fun e => e∈R.support)
  rw [←R.insideCard C] at old
  rw [←R.insideCard B,outside] at new
  have less := maximal B
  have internal : R.inside B = univ.filter (fun p : E × Bool => (ink p.1).isSome) := by
    ext p; simp [inside,counted p]
  rw [internal] at new
  omega

#print axioms TriangleFreeTotal.Region.noGain
end Region
end TriangleFreeTotal
