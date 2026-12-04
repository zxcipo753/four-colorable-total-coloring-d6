import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace FourColorableTotal

/-- A cycle in a graph of maximum degree two fills its whole component.
The degree bound is expressed by the impossibility of a third neighbor. -/
theorem wholeComponent {I X : Type*} (H : SimpleGraph X) (v : I ↪ X)
    (step : I ≃ I) (orbit : ∀ i j, ∃ k : ℕ, step^[k] i = j)
    (apart : ∀ i, step.symm i ≠ step i)
    (edges : ∀ i, H.Adj (v i) (v (step i)))
    (two : ∀ {x a b c}, H.Adj x a → H.Adj x b → H.Adj x c → a ≠ b → c = a ∨ c = b)
    (i : I) (x : X) : H.Reachable (v i) x ↔ x ∈ Set.range v := by
  have closed {a b : X} (ha : a ∈ Set.range v) (ab : H.Adj a b) : b ∈ Set.range v := by
    obtain ⟨j, rfl⟩ := ha
    have prev : H.Adj (v j) (v (step.symm j)) := by simpa using (edges (step.symm j)).symm
    rcases two prev (edges j) ab (fun h => apart j (v.injective h)) with h | h
    · exact ⟨_, h.symm⟩
    · exact ⟨_, h.symm⟩
  constructor
  · intro path
    rw [SimpleGraph.reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact ⟨i, rfl⟩
    | tail _ h ih => exact closed ih h
  · rintro ⟨j, rfl⟩
    obtain ⟨k, rfl⟩ := orbit i j
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (edges _).reachable

/-- Once the two opposite chords have been normalized to start at index zero,
a step of four cannot be an edge of the original cycle. -/
theorem fourthStep (n : ℕ) (hn : 7 ≤ n) : 4 % n ≠ 1 ∧ 4 % n ≠ n-1 := by
  rw [Nat.mod_eq_of_lt (by omega : 4 < n)]
  omega

/-- Simultaneous choices with arbitrary many rims. A non-universal choice
depends on just one companion, which has a universal choice of its own. -/
theorem simultaneous {I X : Type*} [Nonempty X]
    (clean : I → X → (I → X) → Prop) (stable : I → Prop)
    (fixed : ∀ i, stable i → ∃ x, ∀ c, clean i x c)
    (mate : ∀ i, ¬stable i → ∃ j, stable j ∧
      ∀ x (c d : I → X), c j = d j → (clean i x c ↔ clean i x d))
    (available : ∀ i c, ∃ x, clean i x c) :
    ∃ c : I → X, ∀ i, clean i (c i) c := by
  classical
  let first (i : I) := if h : stable i then (fixed i h).choose else Classical.arbitrary X
  let result (i : I) := if stable i then first i else (available i first).choose
  have agrees (i : I) (hi : stable i) : result i = first i := by simp [result, hi]
  refine ⟨result, ?_⟩
  intro i
  by_cases hi : stable i
  · simpa [result, first, hi] using (fixed i hi).choose_spec result
  · obtain ⟨j, hj, control⟩ := mate i hi
    apply (control (result i) first result (agrees j hj).symm).mp
    simpa [result, hi] using (available i first).choose_spec

/-- The exceptional degree profile is forced, after putting the small
support in the last direction. -/
theorem pentagonProfile (a b c : ℕ) (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 3)
    (large : 12 < a + b + c) : a = 5 ∧ b = 5 ∧ c = 3 := by omega

/-- Five distinct sites per group, disjoint within one receiving direction. -/
theorem slots {K : Type*} [Fintype K] {n : ℕ} (land : K × Fin 5 → Fin n)
    (disjoint : Function.Injective land) : Fintype.card K * 5 ≤ n := by
  simpa using Fintype.card_le_of_injective land disjoint

theorem capacity (n a b c : ℕ) (len : 7 ≤ n)
    (ha : a*5 ≤ n) (hb : b*5 ≤ n) (hc : c*5 ≤ n) : a+b+c+18 ≤ 3*n := by omega

/-- Sum the physical degree bounds for an arbitrary induced union. -/
theorem unionBound (s : ℕ) {K : Type*} [Fintype K] (n received : K → ℕ)
    (edges pent long : ℕ) (handshake : 2*edges = pent+long)
    (excess : pent ≤ 12*s + ∑ k, received k)
    (subcubic : long ≤ 3*∑ k, n k) (fit : ∀ k, received k + 18 ≤ 3*n k) :
    2*edges + 18*(s+Fintype.card K) ≤ 6*(5*s+∑ k, n k) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset K)) (fun k _ => fit k)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, ← Finset.mul_sum] at h
  omega

#print axioms FourColorableTotal.wholeComponent
#print axioms FourColorableTotal.fourthStep
#print axioms FourColorableTotal.simultaneous
#print axioms FourColorableTotal.pentagonProfile
#print axioms FourColorableTotal.slots
#print axioms FourColorableTotal.capacity
#print axioms FourColorableTotal.unionBound
end FourColorableTotal
