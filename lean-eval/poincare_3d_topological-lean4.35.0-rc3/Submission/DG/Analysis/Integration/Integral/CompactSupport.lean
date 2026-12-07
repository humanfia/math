-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/CompactSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option maxSynthPendingDepth 3


noncomputable section

open Set

namespace MeasureTheory

variable {X E 𝕜 : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {Ω : Set X}

theorem LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport
    {f : X → E} (hf : LocallyIntegrableOn f Ω μ) {g : X → 𝕜}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) :
    Integrable (fun x => g x • f x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport (fun x => g x • f x)).trans (tsupport_smul_subset_left g f))).mp
  exact (hf.integrableOn_compact_subset hgs hgc).smul_of_top_right
    (hg.memLp_top_of_hasCompactSupport hgc (μ.restrict (tsupport g)))

theorem LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport
    {f : X → 𝕜} (hf : LocallyIntegrableOn f Ω μ) {g : X → E}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) :
    Integrable (fun x => f x • g x) μ := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((subset_tsupport (fun x => f x • g x)).trans (tsupport_smul_subset_right f g))).mp
  exact (hf.integrableOn_compact_subset hgs hgc).smul_of_top_left
    (hg.memLp_top_of_hasCompactSupport hgc (μ.restrict (tsupport g)))

end MeasureTheory
