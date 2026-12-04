import Mathlib.Data.List.Nodup

namespace FourColorableTotal.Forks

def rim (offset : Nat) : List (Nat × Nat) :=
  (List.range 5).map fun i => (offset+i, offset+(i+1)%5)

def spokes (offset shift : Nat) : List (Nat × Nat) :=
  (List.range 5).map fun i => (i, offset+(2*i+shift)%5)

/-- The sentinel 4 denotes a blank. All other entries must be in the allowed
local palette; matching the table lengths prevents truncation by zip. -/
def valid (edges : List (Nat × Nat)) (colors : List Nat) (count blanks : Nat)
    (allowed : Nat → Nat → Bool) : Bool :=
  edges.length == colors.length && colors.count 4 == blanks &&
  colors.all (· ≤ 4) && edges.all (fun (x,y) => x < count && y < count && x != y) &&
  (List.range count).all fun v =>
    let used := (edges.zip colors).filterMap fun ((a,b), h) =>
      if (v = a ∨ v = b) ∧ h ≠ 4 then some h else none
    decide used.Nodup && used.all (allowed v)

def shared (s : Nat) (colors : List Nat) : Bool :=
  valid (rim 0 ++ rim 5 ++ spokes 5 0 ++ spokes 5 s) colors 10 0 (fun _ h => h < 4)

def separate (colors : List Nat) : Bool :=
  valid (rim 0 ++ rim 5 ++ rim 10 ++ spokes 5 0 ++ spokes 10 0) colors 15 1
    (fun v h => h < 4 && (v < 5 || (if v < 10 then h != 3 else h != 2)))

set_option maxRecDepth 10000 in
theorem sharedOne : shared 1 [0,1,2,1,3, 3,1,0,1,2, 1,2,3,0,2, 2,3,0,3,0] = true := by decide
set_option maxRecDepth 10000 in
theorem sharedTwo : shared 2 [0,1,2,3,2, 2,0,3,2,1, 3,2,0,1,1, 1,3,3,0,0] = true := by decide
set_option maxRecDepth 10000 in
theorem separateTargets : separate
    [3,2,3,0,2, 0,1,2,0,2, 1,3,0,1,3, 1,0,1,2,1, 0,1,0,4,3] = true := by decide

#print axioms FourColorableTotal.Forks.sharedOne
#print axioms FourColorableTotal.Forks.sharedTwo
#print axioms FourColorableTotal.Forks.separateTargets
end FourColorableTotal.Forks
