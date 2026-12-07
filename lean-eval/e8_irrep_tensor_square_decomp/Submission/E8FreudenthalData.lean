import Submission.E8FreudenthalScratch

namespace Submission.E8FreudenthalScratch

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem simpleCoeff_cartan_self (a : E8RootSystem.Index) :
    ∑ i : Fin 8, ∑ j : Fin 8,
      E8RootSystem.simpleCoeff a i * E8RootSystem.simpleCoeff a j *
        CartanMatrix.E₈ i j = 2 := by
  revert a
  decide

end Submission.E8FreudenthalScratch
