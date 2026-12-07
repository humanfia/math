import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

open Set

namespace Topology.JordanBrouwer

def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}


noncomputable def fixedPointLabel {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : GridVertex d N) : CubeLabel d :=
  if hupper : ∃ i, (v.coord i).val = N then
    some (Classical.choose hupper)
  else if hsign : ∃ i, 0 < (v.coord i).val ∧
      0 ≤ v.point hN i - g (v.point hN) i then
    some (Classical.choose hsign)
  else
    none


end Topology.JordanBrouwer
