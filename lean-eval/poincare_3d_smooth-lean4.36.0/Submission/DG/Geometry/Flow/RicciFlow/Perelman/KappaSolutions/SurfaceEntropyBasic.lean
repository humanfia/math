-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyMinimum.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyBasic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyMinimum.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

noncomputable section

open Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

section FiniteMeasure

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable [OpensMeasurableSpace α] [CompactSpace α] [Nonempty α]

theorem entropy_minimum_and_eq_iff_constant
    (μ : Measure α) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {R : α → Real} (hRcont : Continuous R) (hRnonneg : ∀ x, 0 ≤ R x) :
    let A := μ.real Set.univ
    let C := ∫ x, R x ∂μ
    let N := ∫ x, R x * Real.log (R x * A) ∂μ
    C * Real.log C ≤ N ∧ (N = C * Real.log C ↔ ∃ c : Real, ∀ x, R x = c) := by
  let A := μ.real Set.univ
  let C := ∫ x, R x ∂μ
  let N := ∫ x, R x * Real.log (R x * A) ∂μ
  let Z : α → Real := fun x => A * R x
  change C * Real.log C ≤ N ∧ (N = C * Real.log C ↔ ∃ c : Real, ∀ x, R x = c)
  have hApos : 0 < A := measureReal_univ_pos
  have hAne : A ≠ 0 := hApos.ne'
  have hZcont : Continuous Z := continuous_const.mul hRcont
  have hZint : Integrable Z μ :=
    hZcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPhiZint : Integrable (fun x => Z x * Real.log (Z x)) μ :=
    (Real.continuous_mul_log.comp hZcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZmem : ∀ᵐ x ∂μ, Z x ∈ Set.Ici (0 : Real) :=
    Eventually.of_forall (fun x => mul_nonneg hApos.le (hRnonneg x))
  have havgZ : (⨍ x, Z x ∂μ) = C := by
    rw [average_eq, smul_eq_mul]
    change A⁻¹ * (∫ x, A * R x ∂μ) = C
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hAne, one_mul]
  have hPhiZ : (fun x => Z x * Real.log (Z x)) =
      fun x => A * (R x * Real.log (R x * A)) := by
    funext x
    dsimp only [Z]
    rw [mul_comm A (R x)]
    ring
  have havgPhiZ : (⨍ x, Z x * Real.log (Z x) ∂μ) = N := by
    rw [average_eq, smul_eq_mul, hPhiZ]
    change A⁻¹ * (∫ x, A * (R x * Real.log (R x * A)) ∂μ) = N
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hAne, one_mul]
  have hJensen := Real.convexOn_mul_log.map_average_le
    Real.continuous_mul_log.continuousOn isClosed_Ici hZmem hZint hPhiZint
  have hminimum : C * Real.log C ≤ N := by
    simpa only [havgZ, havgPhiZ] using hJensen
  refine ⟨hminimum, ?_⟩
  constructor
  · intro heq
    obtain hconst | hstrict :=
      Real.strictConvexOn_mul_log.ae_eq_const_or_map_average_lt
        Real.continuous_mul_log.continuousOn isClosed_Ici hZmem hZint hPhiZint
    · have hZeq : Z = fun _ => C := by
        apply MeasureTheory.Measure.eq_of_ae_eq (μ := μ) _ hZcont continuous_const
        filter_upwards [hconst] with x hx
        exact hx.trans havgZ
      refine ⟨C / A, ?_⟩
      intro x
      apply (eq_div_iff hAne).2
      have hx : A * R x = C := congrFun hZeq x
      simpa only [mul_comm] using hx
    · have hlt : C * Real.log C < N := by
        simpa only [havgZ, havgPhiZ] using hstrict
      exact False.elim (hlt.ne heq.symm)
  · rintro ⟨c, hc⟩
    have hZeq : Z = fun _ => A * c := by
      funext x
      exact congrArg (fun r => A * r) (hc x)
    have hCeq : C = A * c := by
      rw [← havgZ, hZeq]
      exact average_const μ (A * c)
    calc
      N = ⨍ x, Z x * Real.log (Z x) ∂μ := havgPhiZ.symm
      _ = (A * c) * Real.log (A * c) := by
        rw [hZeq]
        exact average_const μ ((A * c) * Real.log (A * c))
      _ = C * Real.log C := by rw [hCeq]

end FiniteMeasure

section MetricScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [CompactSpace M] [Nonempty M]

local instance surfaceEntropyMeasurable : MeasurableSpace M := borel M
local instance surfaceEntropyBorel : BorelSpace M := ⟨rfl⟩

theorem surfaceEntropy_minimum
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := fun x : M => metricScalarAt (I := I) g x
    let A := μ.real Set.univ
    let C := ∫ x, R x ∂μ
    let N := ∫ x, R x * Real.log (R x * A) ∂μ
    C * Real.log C ≤ N ∧
      (N = C * Real.log C ↔ ∃ c : Real, ∀ x, metricScalarAt (I := I) g x = c) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let : μ.IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  exact entropy_minimum_and_eq_iff_constant μ (metricScalar_smooth g).continuous
    (fun x => (hpositive x).le)

end MetricScalar

end

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyMinimum.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyBasic.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)


def surfaceArea (g : SmoothRiemannianMetric I M) : ℝ :=
  (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ


def totalScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x ∂(riemannianVolumeMeasure (I := I) (M := M) g)


def meanScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  totalScalarCurvature g / surfaceArea g


def surfaceEntropy (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x *
    Real.log (metricScalarAt (I := I) g x * surfaceArea g)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)

omit [T2Space M] [CompactSpace M] in
theorem metricScalarAt_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt (I := I) (scaleMetric c hc g) x = c⁻¹ * metricScalarAt (I := I) g x := by
  let S : SolutionOn (I := I) (M := M) ancientTimeInterval :=
    ⟨⟨fun _ => g⟩⟩
  have h := congrFun (congrFun (parabolicSolution_scalar (I := I) S 0 c hc
    (by change (0 : ℝ) ≤ 0; exact le_rfl)) 0) x
  change metricScalarAt (I := I) (scaleMetric c hc g) x =
    c⁻¹ * metricScalarAt (I := I) g x at h
  exact h

omit [CompleteSpace E] in
theorem surfaceVolume_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    riemannianVolumeMeasure (I := I) (M := M) (scaleMetric c hc g) =
      ENNReal.ofReal c • riemannianVolumeMeasure (I := I) (M := M) g := by
  have h := volume_scaleMetric (I := I) (M := M) c hc g
  rw [hdim, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc.le] at h
  exact h

omit [CompleteSpace E] in
theorem surfaceArea_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    surfaceArea (scaleMetric c hc g) = c * surfaceArea g := by
  unfold surfaceArea
  rw [surfaceVolume_scaleMetric g hdim c hc, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc.le]


theorem totalScalarCurvature_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    totalScalarCurvature (scaleMetric c hc g) = totalScalarCurvature g := by
  unfold totalScalarCurvature
  simp_rw [metricScalarAt_scaleMetric]
  rw [surfaceVolume_scaleMetric g hdim c hc, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul, integral_const_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]


theorem surfaceEntropy_scaleMetric
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (c : ℝ) (hc : 0 < c) :
    surfaceEntropy (scaleMetric c hc g) = surfaceEntropy g := by
  have hproduct (x : M) :
      metricScalarAt (I := I) (scaleMetric c hc g) x * surfaceArea (scaleMetric c hc g) =
        metricScalarAt (I := I) g x * surfaceArea g := by
    rw [metricScalarAt_scaleMetric, surfaceArea_scaleMetric g hdim c hc]
    field_simp [hc.ne']
  unfold surfaceEntropy
  simp_rw [hproduct, metricScalarAt_scaleMetric]
  rw [surfaceVolume_scaleMetric g hdim c hc, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  simp_rw [mul_assoc]
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]


theorem surfaceEntropy_lower_and_eq_iff_constant [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x) :
    totalScalarCurvature g * Real.log (totalScalarCurvature g) ≤ surfaceEntropy g ∧
      (surfaceEntropy g = totalScalarCurvature g * Real.log (totalScalarCurvature g) ↔
        ∃ c : ℝ, ∀ x : M, metricScalarAt (I := I) g x = c) :=
  surfaceEntropy_minimum g hpositive

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceEntropyBasic.lean ======
