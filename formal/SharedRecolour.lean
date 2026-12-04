module

public import SharedPatterns
public import Reindex
public import RealizeCharts
public import SpokeTables.F55Row00

@[expose] public section
namespace FourColorableTotal.Shared

open TriangleFreeTotal PlanarTotal.MaximalKempe Finset
variable {X : Type*} [Fintype X] {G : SimpleGraph X}

private def embed (u v : Fin 5 ↪ X) (apart : DisjointSites u v) : Node ↪ X where
  toFun := Sum.elim u v
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (u.injective e)
    · exact False.elim (apart i j e)
    · exact False.elim (apart j i e.symm)
    · exact congrArg Sum.inr (v.injective e)

private def next : Node → Node
  | .inl i => .inl (i+1)
  | .inr j => .inr (j+1)

private def prev : Node → Node
  | .inl i => .inl (i-1)
  | .inr j => .inr (j-1)

private theorem improve (C : Partial G (Fin 6)) (mc : Maximum C) {a b h k : Fin 6}
    (ab : a≠b) (hk : h≠k) (U V : Boundary C 5 a b) (apart : DisjointSites U.site V.site)
    (p q : Fin 5 → Fin 5) (ontoP : Function.Surjective p) (ontoQ : Function.Surjective q)
    (hp : ∀ i, C.colour (U.site i) (V.site (p i))=some h)
    (kq : ∀ i, C.colour (U.site i) (V.site (q i))=some k)
    (ink : Edge → Fin 4) (ok : Sound p q ink) : False := by
  classical
  let f := embed U.site V.site apart
  let palette : Fin 4 → Fin 6 := ![a,b,h,k]
  have fresh {c : Fin 6} {j} (col : C.colour (U.site 0) (V.site j)=some c) (e : c=a ∨ c=b) : False := by
    rcases U.confined 0 _ (e.elim (fun t => .inl (t ▸ col)) (fun t => .inr (t ▸ col))) with l|r
    · exact apart _ _ l.symm
    · exact apart _ _ r.symm
  have inj : Function.Injective palette := by
    have ah : a≠h := fun e => fresh (hp 0) (.inl e.symm)
    have bh : b≠h := fun e => fresh (hp 0) (.inr e.symm)
    have ak : a≠k := fun e => fresh (kq 0) (.inl e.symm)
    have bk : b≠k := fun e => fresh (kq 0) (.inr e.symm)
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [palette,eq_comm]
  have edges (e : Edge) : G.Adj (f (ends p q e).1) (f (ends p q e).2) := by
    rcases e with (i|i)|(i|i)
    · exact U.edge i
    · exact V.edge i
    · exact C.supported (hp i)
    · exact C.supported (kq i)
  let R : Region G Edge := {
    arc := ⟨fun e => (f (arc p q e).1,f (arc p q e).2),fun e g eq =>
      ok.1 e g (Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq)))⟩
    reverse := by intro e d; cases d <;> rfl
    edge := by rintro ⟨e,b⟩; cases b
               · exact edges e
               · exact (edges e).symm }
  let paint (e : Edge) := some (palette (ink e))
  have proper : R.MatchingOn paint := by
    intro e g c same first second
    have hue := inj (Option.some.inj (first.trans second.symm))
    exact congrArg f (ok.2 e g (f.injective same) hue)
  have member (e : Edge) : (f (ends p q e).1,f (ends p q e).2)∈R.support :=
    R.mem_support.mpr ⟨(e,false),rfl⟩
  have forward (z : Node) : (f z,f (next z))∈R.support := by
    rcases z with i|i
    · exact member (.inl (.inl i))
    · exact member (.inl (.inr i))
  have backward (z : Node) : (f z,f (prev z))∈R.support := by
    have eq : next (prev z)=z := by rcases z with i|i <;> simp [next,prev]
    simpa only [eq] using R.opposite (forward (prev z))
  have confined (z : Node) (y : X) (old : C.colour (f z) y=some a ∨ C.colour (f z) y=some b) :
      (f z,y)∈R.support := by
    have adj : y=f (next z) ∨ y=f (prev z) := by
      rcases z with i|i
      · exact U.confined i y old
      · exact V.confined i y old
    rcases adj with rfl|rfl
    · exact forward z
    · exact backward z
  have spoke (t : Fin 5 → Fin 5) (onto : Function.Surjective t) (c : Fin 6)
      (col : ∀ i, C.colour (U.site i) (V.site (t i))=some c)
      (inside : ∀ i, (U.site i,V.site (t i))∈R.support) (z : Node) (y : X)
      (old : C.colour (f z) y=some c) : (f z,y)∈R.support := by
    rcases z with i|j
    · rw [C.proper old (col i)]
      exact inside i
    · obtain ⟨i,rfl⟩ := onto j
      rw [C.proper old ((C.symmetric _ _).trans (col i))]
      exact R.opposite (inside i)
  have allowed : R.Available C paint := by
    intro e c new y old
    have hc : palette (ink e.1)=c := Option.some.inj new
    subst c
    let z := (arc p q e).1
    change C.colour (f z) y=some (palette (ink e.1)) at old
    change (f z,y)∈R.support
    generalize ink e.1=t at old
    fin_cases t
    · exact confined z y (.inl old)
    · exact confined z y (.inr old)
    · exact spoke p ontoP h hp (fun i => member (.inr (.inl i))) z y old
    · exact spoke q ontoQ k kq (fun i => member (.inr (.inr i))) z y old
  obtain ⟨i,blank⟩ := U.blank
  let hole : Edge × Bool := (.inl (.inl i),false)
  have absent : hole∉R.inside C := by
    intro inside
    have col := (mem_filter.mp inside).2
    change (C.colour (U.site i) (U.site (i+1))).isSome=true at col
    simp [blank] at col
  have bound := R.noGain C paint mc proper allowed
  have all : (univ.filter fun e : Edge × Bool => (paint e.1).isSome)=univ := by simp [paint]
  rw [all] at bound
  have sub : R.inside C ⊆ univ := subset_univ _
  exact absent ((Finset.eq_of_subset_of_card_le sub bound).symm ▸ mem_univ hole)

open TriangleFreeTotal.LocalModel in
/-- Full spoke matchings to the same pentagon contradict maximality on the original graph. -/
theorem shared (C : Partial G (Fin 6)) (mc : Maximum C) {a b h k : Fin 6}
    (ab : a≠b) (hk : h≠k) (U V : Boundary C 5 a b)
    (p : Spokes C U.site V.site h) (q : Spokes C U.site V.site k) : False := by
  obtain ⟨idx,o,rev,pp⟩ := coversFive p.pos ⟨fun _ _ e => p.pos.injective e,p.gap⟩
  have id0 : idx=0 := Subsingleton.elim _ _
  subst idx
  let M := motion o rev
  let V' := reindex C V o rev
  let g : Fin 5 → Fin 5 := fun i => M.symm (q.pos i)
  have vg : ValidMap g := by
    refine ⟨fun i j e => q.pos.injective (M.symm.injective e),?_⟩
    intro i bad
    apply q.gap i
    simpa [g,M,Neighbours] using (preserves o rev).mpr bad
  obtain ⟨idx2,l,back,qq⟩ := coversFive g vg
  have id0 : idx2=0 := Subsingleton.elim _ _
  subst idx2
  have first (i) : C.colour (U.site i) (V'.site (profiles5 0 i))=some h := by
    change C.colour _ (V.site (motion o rev (profiles5 0 i)))=_
    rw [←pp]; exact p.paint i
  have second (i) : C.colour (U.site i) (V'.site (motion l back (profiles5 0 i)))=some k := by
    change C.colour _ (V.site (M (motion l back (profiles5 0 i))))=_
    rw [←qq]; simpa [g] using q.paint i
  have disjoint (i) : profiles5 0 i≠motion l back (profiles5 0 i) := by
    intro eq
    have e := first i
    rw [eq] at e
    exact hk (Option.some.inj (e.symm.trans (second i)))
  obtain ⟨ink,correct⟩ := patterns l back disjoint
  have bij : Function.Surjective (profiles5 0) := by decide +kernel
  exact improve C mc ab hk U V' (fun s t => p.apart s (M t)) _ _ bij
    ((motion l back).surjective.comp bij) first second ink correct

#print axioms FourColorableTotal.Shared.shared
end FourColorableTotal.Shared
