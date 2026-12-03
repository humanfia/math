module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Measure/WithDensity.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

open _root_.MeasureTheory

theorem ae_eq_of_integral_mul_eq_on_compactlySupported {Space : Type*} [TopologicalSpace Space]
    [MeasurableSpace Space] [BorelSpace Space] [T2Space Space] [LocallyCompactSpace Space]
    [PseudoMetrizableSpace Space] [SigmaCompactSpace Space] {base : Measure Space}
    [IsLocallyFiniteMeasure base] [SigmaFinite base] {density other : Space → ℝ}
    (hdensity : Measurable density) (hother : Measurable other)
    (hbound : ∀ point, density point ∈ Icc 0 1) (hbound' : ∀ point, other point ∈ Icc 0 1)
    (hintegral : ∀ test : Space → ℝ, Continuous test → HasCompactSupport test →
      (∫ point, density point * test point ∂base) = ∫ point, other point * test point ∂base) :
    density =ᵐ[base] other := by
  let tilt (weight : Space → ℝ) := base.withDensity fun point ↦ ENNReal.ofReal (weight point)
  have htiltLe {weight : Space → ℝ} (hw : ∀ point, weight point ∈ Icc 0 1) :
      tilt weight ≤ base := by
    rw [← withDensity_one (μ := base)]
    exact withDensity_mono (ae_of_all _ fun point ↦ by simpa using (hw point).2)
  let : IsLocallyFiniteMeasure (tilt density) :=
    Measure.isLocallyFiniteMeasure_of_le (htiltLe hbound)
  let : IsLocallyFiniteMeasure (tilt other) :=
    Measure.isLocallyFiniteMeasure_of_le (htiltLe hbound')
  have htiltIntegral {weight : Space → ℝ} (hw : ∀ point, weight point ∈ Icc 0 1)
      (hm : Measurable weight) (test : Space → ℝ) :
      (∫ point, test point ∂tilt weight) = ∫ point, weight point * test point ∂base := by
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun point ↦ by
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (hw point).1])
  have heq : tilt density = tilt other := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro test
    rw [htiltIntegral hbound hdensity, htiltIntegral hbound' hother]
    exact hintegral test test.continuous test.hasCompactSupport
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hdensity.ennreal_ofReal.aemeasurable
    hother.ennreal_ofReal.aemeasurable).mp heq] with point hpoint
  exact (ENNReal.toReal_ofReal (hbound point).1).symm.trans
    ((congrArg ENNReal.toReal hpoint).trans (ENNReal.toReal_ofReal (hbound' point).1))

end MeasureTheory

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
