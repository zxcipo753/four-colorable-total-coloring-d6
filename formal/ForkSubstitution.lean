module
public import LocalModel
@[expose] public section

namespace TriangleFreeTotal.LocalModel
open PlanarTotal.MaximalKempe Finset
variable {X : Type*} {G : SimpleGraph X} {K : Type*} {n m : Nat} [NeZero n] [NeZero m]

def embedSites (u₀ : Fin 5 ↪ X) (v₀ : Fin n ↪ X) (w₀ : Fin m ↪ X)
    (uv : DisjointSites u₀ v₀) (uw : DisjointSites u₀ w₀) (vw : DisjointSites v₀ w₀) : Node n m ↪ X where
  toFun := Sum.elim u₀ (Sum.elim v₀ w₀)
  inj' := by
    rintro (i|i|i) (j|j|j) e
    · exact congrArg Sum.inl (u₀.injective e)
    · exact False.elim (uv _ _ e)
    · exact False.elim (uw _ _ e)
    · exact False.elim (uv _ _ e.symm)
    · exact congrArg (Sum.inr ∘ Sum.inl) (v₀.injective e)
    · exact False.elim (vw _ _ e)
    · exact False.elim (uw _ _ e.symm)
    · exact False.elim (vw _ _ e.symm)
    · exact congrArg (Sum.inr ∘ Sum.inr) (w₀.injective e)

def next : Node n m → Node n m
  | .inl i => u (i+1)
  | .inr (.inl i) => v (i+1)
  | .inr (.inr i) => w (i+1)

def prev : Node n m → Node n m
  | .inl i => u (i-1)
  | .inr (.inl i) => v (i-1)
  | .inr (.inr i) => w (i-1)

theorem next_prev (i : Node n m) : next (prev i)=i := by
  rcases i with i|i|i <;> simp [next,prev,u,v,w]

theorem rimEnds (p : Fin 5 → Fin n) (q : Fin 5 → Fin m) (z : Node n m) :
    ends p q (rim z)=(z,next z) := by rcases z with i|i|i <;> rfl

theorem violatesMaximum [Fintype X] (C : Partial G K) (mc : Maximum C)
    {a b h k : K} (ab : a≠b) (hk : h≠k)
    (U : Boundary C 5 a b) (V : Boundary C n a b) (W : Boundary C m a b)
    (uv : DisjointSites U.site V.site) (uw : DisjointSites U.site W.site) (vw : DisjointSites V.site W.site)
    (p : Fin 5 → Fin n) (q : Fin 5 → Fin m)
    (hp : ∀ i, C.colour (U.site i) (V.site (p i))=some h)
    (kq : ∀ i, C.colour (U.site i) (W.site (q i))=some k)
    (ink : Edge n m → Option (Fin 4)) (ok : Sound p q ink) : False := by
  classical
  let f := embedSites U.site V.site W.site uv uw vw
  let palette : Fin 4 → K := ![a,b,h,k]
  have freshV (e : h=a ∨ h=b) : False := by
    have c := hp 0
    rcases U.confined 0 _ (e.elim (fun x => Or.inl (x ▸ c)) (fun x => Or.inr (x ▸ c))) with l|r
    · exact uv _ _ l.symm
    · exact uv _ _ r.symm
  have freshW (e : k=a ∨ k=b) : False := by
    have c := kq 0
    rcases U.confined 0 _ (e.elim (fun x => Or.inl (x ▸ c)) (fun x => Or.inr (x ▸ c))) with l|r
    · exact uw _ _ l.symm
    · exact uw _ _ r.symm
  have inj : Function.Injective palette := by
    intro i j e
    have ah : a≠h := fun x => freshV (.inl x.symm)
    have bh : b≠h := fun x => freshV (.inr x.symm)
    have ak : a≠k := fun x => freshW (.inl x.symm)
    have bk : b≠k := fun x => freshW (.inr x.symm)
    fin_cases i <;> fin_cases j <;> simp_all [palette,eq_comm]
  have edges (e : Edge n m) : G.Adj (f (ends p q e).1) (f (ends p q e).2) := by
    rcases e with (i|i|i)|(i|i)
    · exact U.edge i
    · exact V.edge i
    · exact W.edge i
    · exact C.supported (hp i)
    · exact C.supported (kq i)
  let R : Region G (Edge n m) := {
    arc := ⟨fun e => (f (arc p q e).1,f (arc p q e).2),fun e g eq =>
      ok.faithful e g (Prod.ext (f.injective (congrArg Prod.fst eq)) (f.injective (congrArg Prod.snd eq)))⟩
    reverse := by intro e d; cases d <;> rfl
    edge := by rintro ⟨e,b⟩; cases b
               · exact edges e
               · exact (edges e).symm }
  let paint (e : Edge n m) := (ink e).map palette
  have decoded {e : Edge n m} {c} (col : paint e=some c) : ∃ t, ink e=some t ∧ palette t=c := by
    cases he : ink e with
    | none => simp [paint,he] at col
    | some t => exact ⟨t,rfl,by simpa [paint,he] using col⟩
  have proper : R.MatchingOn paint := by
    intro x y c same cx cy
    obtain ⟨j,jx,jc⟩ := decoded cx
    obtain ⟨l,ly,lc⟩ := decoded cy
    have jl := inj (jc.trans lc.symm)
    subst l
    exact congrArg f (ok.proper x y (f.injective same) (by simp [jx]) (jx.trans ly.symm))
  have member (e : Edge n m) : (f (ends p q e).1,f (ends p q e).2)∈R.support :=
    R.mem_support.mpr ⟨(e,false),rfl⟩
  have forward (z) : (f z,f (next z))∈R.support := by simpa only [rimEnds] using member (rim z)
  have backward (z) : (f z,f (prev z))∈R.support := by
    simpa only [next_prev] using R.opposite (forward (prev z))
  have confined (z : Node n m) (y : X) (old : C.colour (f z) y=some a ∨ C.colour (f z) y=some b) :
      (f z,y)∈R.support := by
    have adj : y=f (next z) ∨ y=f (prev z) := by
      rcases z with i|i|i
      · exact U.confined i y old
      · exact V.confined i y old
      · exact W.confined i y old
    rcases adj with rfl|rfl
    · exact forward z
    · exact backward z
  have allowed : R.Available C paint := by
    intro e c new y old
    obtain ⟨t,read,rfl⟩ := decoded new
    let z := (arc p q e).1
    change C.colour (f z) y=some (palette t) at old
    change (f z,y)∈R.support
    rcases ok.allowed e t read with rfl|rfl|⟨rfl,i,spot|spot⟩|⟨rfl,i,spot|spot⟩
    · exact confined z _ (.inl old)
    · exact confined z _ (.inr old)
    · change z=u i at spot
      rw [spot] at old ⊢
      rw [C.proper old (hp i)]
      exact member (hSpoke i)
    · change z=v (p i) at spot
      rw [spot] at old ⊢
      rw [C.proper old ((C.symmetric _ _).trans (hp i))]
      exact R.opposite (member (hSpoke i))
    · change z=u i at spot
      rw [spot] at old ⊢
      rw [C.proper old (kq i)]
      exact member (kSpoke i)
    · change z=w (q i) at spot
      rw [spot] at old ⊢
      rw [C.proper old ((C.symmetric _ _).trans (kq i))]
      exact R.opposite (member (kSpoke i))
  obtain ⟨i,bi⟩ := U.blank
  obtain ⟨j,bj⟩ := V.blank
  obtain ⟨l,bl⟩ := W.blank
  have few : ((univ : Finset (Edge n m)).filter (fun e => paint e=none)).card≤2 := by
    simpa only [paint,Option.map_eq_none_iff] using ok.blanks
  apply R.threeBlanks C mc paint proper allowed few (rim (u i)) (rim (v j)) (rim (w l))
    (by simp [rim,u,v]) (by simp [rim,u,w]) (by simp [rim,v,w])
  intro e mem
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · exact bi
  · exact bj
  · exact bl

#print axioms TriangleFreeTotal.LocalModel.violatesMaximum
end TriangleFreeTotal.LocalModel
