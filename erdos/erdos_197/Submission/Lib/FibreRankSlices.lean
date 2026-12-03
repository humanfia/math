import Submission.Lib.ResidueArcs

/-! The joint distribution of phase and rank in one colour on an ordinary fibre
at a real layer. Its total mass includes the probability of the colour. -/

namespace Submission.Lib.FibreRankSlices

open MeasureTheory ProbabilityTheory Submission.Lib.RankedDilation
open Submission.Lib.ResidueArcs
noncomputable section

/-- At a real and phase coordinate, retain the ranks of the entries of colour c. -/
def rankKernel (P : Law) (c : Bool) : Kernel (ℝ × Phase) ℝ :=
  (((P : Measure Entry).condKernel).restrict
    (measurable_fst (measurableSet_singleton c))).map Prod.snd

scoped instance (P : Law) (c : Bool) : IsFiniteKernel (rankKernel P c) := by
  delta rankKernel
  infer_instance

/-- The coloured phase-rank measure at ordinary residue s and layer x. -/
def slice (m : Model) (P : Law) (c : Bool) (s : Phase) (x : ℝ) : Measure (Phase × ℝ) :=
  (fibre m s) ⊗ₘ (rankKernel P c).comap (fun z : Phase ↦ (x, z))
    (measurable_const.prodMk measurable_id)

scoped instance (m : Model) (P : Law) (c : Bool) (s : Phase) (x : ℝ) :
    IsFiniteMeasure (slice m P c s x) := by
  letI := fibre_markov m
  delta slice
  infer_instance

end
end Submission.Lib.FibreRankSlices
