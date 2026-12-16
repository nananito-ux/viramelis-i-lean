module
public import WitnessExhaustion

@[expose] public section
namespace ViramelisI.Classification

def passFourWitnesses (m : Nat) : Bool :=
  meets m 4 fourCycle && ([2,3,4].all fun n => meets m n (clique n))

def fourWitnessSurvivors := (List.range 64).filter passFourWitnesses

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem four_candidates_exact :
    fourWitnessSurvivors =
      (List.range 64).filter (fun m => predicted.contains m || m == identityMask) := by
  decide +kernel

theorem four_candidates_count : fourWitnessSurvivors.length = 22 := by decide +kernel

end ViramelisI.Classification
