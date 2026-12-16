module
public import Std

@[expose] public section
namespace ViramelisI.Classification

/-! Uniform-role counts for the finite obstructions of §2. An integral
count is compared after cross multiplication; no floating point is used. -/
abbrev Edge := Nat × Nat
abbrev Graph := List Edge

/-- Symmetric table bits ordered 00,01,02,11,12,22, as in Cycle.Table. -/
def entry (m x y : Nat) : Bool :=
  let a := min x y
  let b := max x y
  m.testBit (if a = 0 then b else if a = 1 then 2+b else 5)

def gauge (k : Nat) (g : Option Nat) (eps : Bool) (x y : Nat) : Bool :=
  decide ((x+y)%3 = k) ^^ decide (g = some x) ^^ decide (g = some y) ^^ eps

def tableMask (f : Nat → Nat → Bool) : Nat :=
  ([(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)] : List Edge).zipIdx.foldl
    (fun s (e,i) => if f e.1 e.2 then s + 2^i else s) 0

def identityMask : Nat := tableMask (fun x y => decide (x=y))

def predicted : List Nat :=
  [0,1,2].flatMap fun k =>
    ([none,some 0,some 1,some 2] : List (Option Nat)).flatMap fun g =>
      (if g = some ((2*k)%3) then [false] else [false,true]).map fun eps =>
        tableMask (gauge k g eps)

def roles : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun a => (roles n).map (List.cons a)

def detect (m : Nat) (es : Graph) (xs : List Nat) : Bool :=
  es.foldr (fun (i,j) b => b ^^ entry m (xs[i]?.getD 0) (xs[j]?.getD 0)) false

def detections (m n : Nat) (es : Graph) : Nat := ((roles n).filter (detect m es)).length

def meets (m n : Nat) (es : Graph) : Bool :=
  decide (8 * 3^n ≤ 27*detections m n es)

def clique (n : Nat) : Graph :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i,j) else none

def fourCycle : Graph := [(0,1),(0,3),(1,2),(2,3)]

def fourGraph (bits : Nat) : Graph :=
  ((clique 4).zipIdx.filter (fun (_,i) => bits.testBit i)).map Prod.fst

def passFour (m : Nat) : Bool :=
  (List.range 63).all fun bits => meets m 4 (fourGraph (bits+1))

def passWitnesses (m : Nat) : Bool :=
  meets m 4 fourCycle && ([2,3,4,5].all fun n => meets m n (clique n))

def fourSurvivors := (List.range 64).filter passFour
def witnessSurvivors := (List.range 64).filter passWitnesses

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem candidate_forms_count : predicted.length = 21 ∧ predicted.Nodup := by decide +kernel

theorem identity_four_floor : passFour identityMask = true := by decide +kernel

theorem excluded_examples :
    detections (tableMask (fun x y => decide (x≠y))) 3 (clique 3) = 6 ∧
    detections (tableMask (fun x y => decide (x=y) ^^ decide (x=0) ^^ decide (y=0) ^^ true))
      2 (clique 2) = 2 ∧
    detections (tableMask (fun x y => decide (x=y) ^^ decide (x=0) ^^ decide (y=0)))
      4 (clique 4) = 20 ∧
    detections identityMask 5 (clique 5) = 60 := by decide +kernel

theorem identity_equality_masks :
    ((List.range 63).map (·+1)).filter (fun g => detections identityMask 4 (fourGraph g) == 24)
       = [30,45,51] := by decide +kernel

theorem canonical_second_witness :
    detections (tableMask (gauge 0 none false)) 6
      [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5)] = 240 := by
  decide +kernel

end ViramelisI.Classification
