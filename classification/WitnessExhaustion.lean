module
public import ClassificationFinite
@[expose] public section
namespace ViramelisI.Classification
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem all_larger_candidates_exact :
    witnessSurvivors = (List.range 64).filter (fun m => predicted.contains m) := by
  decide +kernel
theorem larger_candidate_count : witnessSurvivors.length = 21 := by decide +kernel
end ViramelisI.Classification
