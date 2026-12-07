-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Trace.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/LocalFormula.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartLocalIbp.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartInvariance.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/Global.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Support
import Submission.DG.Geometry.Operator.DirectionalDerivative
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Basic.ENNReal.Basic
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Trace.lean ======
section


open Set

namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_linearMap_trace
    {K W : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup W] [NormedSpace K W] [FiniteDimensional K W]
    {A : K → (W →L[K] W)} {A' : W →L[K] W} {s : Set K} {t : K}
    (hA : HasDerivWithinAt A A' s t) :
    HasDerivWithinAt (fun r => LinearMap.trace K W (A r).toLinearMap)
      (LinearMap.trace K W A'.toLinearMap) s t := by
  let tr : (W →L[K] W) →L[K] K :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace K W).comp
      (LinearMap.toContinuousLinearMap : (W →ₗ[K] W) ≃ₗ[K] (W →L[K] W)).symm.toLinearMap)
  exact tr.hasFDerivAt.comp_hasDerivWithinAt t hA

theorem hasDerivAt_linearMap_trace
    {K W : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup W] [NormedSpace K W] [FiniteDimensional K W]
    {A : K → (W →L[K] W)} {A' : W →L[K] W} {t : K}
    (hA : HasDerivAt A A' t) :
    HasDerivAt (fun r => LinearMap.trace K W (A r).toLinearMap)
      (LinearMap.trace K W A'.toLinearMap) t := by
  exact (hasDerivWithinAt_linearMap_trace (s := univ) hA.hasDerivWithinAt).hasDerivAt
    Filter.univ_mem

theorem trace_fderivWithin_eq_sum
    {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K E) {u : E → E} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt K s x) (hu : DifferentiableWithinAt K u s x) :
    LinearMap.trace K E (fderivWithin K u s x).toLinearMap =
      ∑ i, fderivWithin K (fun y => b.repr (u y) i) s x (b i) := by
  classical
  let _ : FiniteDimensional K E := Module.Finite.of_basis b
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  let L : E →L[K] K := (b.coord i).toContinuousLinearMap
  have hderiv := (L.hasFDerivAt.comp_hasFDerivWithinAt x hu.hasFDerivWithinAt).fderivWithin hs
  simp only [Matrix.diag, LinearMap.toMatrix_apply]
  rw [show (fun y => b.repr (u y) i) = L ∘ u by rfl, hderiv]
  rfl

theorem trace_fderiv_eq_sum
    {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι K E) {u : E → E} {x : E}
    (hu : DifferentiableAt K u x) :
    LinearMap.trace K E (fderiv K u x).toLinearMap =
      ∑ i, fderiv K (fun y => b.repr (u y) i) x (b i) := by
  simpa only [fderivWithin_univ] using
    trace_fderivWithin_eq_sum b uniqueDiffWithinAt_univ hu.differentiableWithinAt

theorem trace_fderivWithin_conj
    {K V W : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V]
    [NormedAddCommGroup W] [NormedSpace K W]
    (e : V ≃L[K] W) {u : V → V} {s : Set V} {x : W}
    (hs : UniqueDiffWithinAt K (e.symm ⁻¹' s) x) :
    LinearMap.trace K W (fderivWithin K (e ∘ u ∘ e.symm) (e.symm ⁻¹' s) x).toLinearMap =
      LinearMap.trace K V (fderivWithin K u s (e.symm x)).toLinearMap := by
  rw [e.comp_fderivWithin hs, e.symm.comp_right_fderivWithin hs]
  exact LinearMap.trace_conj' (fderivWithin K u s (e.symm x)).toLinearMap e.toLinearEquiv

theorem trace_fderiv_conj
    {K V W : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V]
    [NormedAddCommGroup W] [NormedSpace K W]
    (e : V ≃L[K] W) (u : V → V) (x : W) :
    LinearMap.trace K W (fderiv K (e ∘ u ∘ e.symm) x).toLinearMap =
      LinearMap.trace K V (fderiv K u (e.symm x)).toLinearMap := by
  simpa only [preimage_univ, fderivWithin_univ] using
    trace_fderivWithin_conj (s := univ) (u := u) e uniqueDiffWithinAt_univ

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Trace.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/LocalFormula.lean ======
section



noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def localDivergenceWithin (g : SmoothRiemannianMetric I M)
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun x =>
    (∑ i : Fin (Module.finrank ℝ E),
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun y : E =>
            chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
          (extChartAt I α x))
      / chartDensity (I := I) g α x

@[simp] lemma localDivergenceWithin_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    localDivergenceWithin (I := I) g α X x =
      (∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
        / chartDensity (I := I) g α x := rfl

omit [Module.Finite ℝ E] in
lemma extChartAt_mem_interior_target_of_isInteriorPoint
    (α : M) {x : M} (hx_source : x ∈ (chartAt H α).source)
    (hx_int : x ∈ I.interior M) :
    extChartAt I α x ∈ interior (extChartAt I α).target := by
  have h := (I.isInteriorPoint_iff_of_mem_atlas (M := M) (n := ∞)
      (e := chartAt H α) (x := x)
      (by exact (by decide : (∞ : WithTop ℕ∞) ≠ 0))
      (chart_mem_atlas H α) hx_source).1 hx_int
  exact h

theorem localDivergenceWithin_eq_localDivergence_of_isInteriorPoint
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_source : x ∈ (chartAt H α).source)
    (hx_int : x ∈ I.interior M) :
    localDivergenceWithin (I := I) g α X x =
      localDivergence (I := I) g α X x := by
  classical
  have hy_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_mem_interior_target_of_isInteriorPoint
      (I := I) α hx_source hx_int
  have hsum :
      (∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
        = ∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y : E =>
                chartCoeffOnE (I := I) α X i y *
                  chartDensityOnE (I := I) g α y)
              (extChartAt I α x) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact partialDerivWithin_extChartAt_target_eq_partialDeriv
      (I := I) (M := M) α i
      (fun y : E =>
        chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
      hy_int
  rw [localDivergenceWithin_def, localDivergence_def, hsum]

lemma partialDerivWithin_chartCoeffOnE_mul_chartDensityOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target := by
  have hu : ContDiffOn ℝ ∞
      (fun z : E =>
        chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  have hUD : UniqueDiffOn ℝ (extChartAt I α).target :=
    uniqueDiffOn_extChartAt_target (I := I) α
  exact partialDerivWithin_contDiffOn_top_of_uniqueDiffOn (i := i) hu hUD

omit [Module.Finite ℝ E] in
private lemma extChartAt_contMDiffOn_chartAt_source (α : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E) (chartAt H α).source :=
  contMDiffOn_extChartAt (I := I) (x := α)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma extChartAt_mapsTo_target (α : M) :
    Set.MapsTo (extChartAt I α : M → E) (chartAt H α).source
      (extChartAt I α).target := by
  intro x hx
  have hx' : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  exact (extChartAt I α).map_source hx'

lemma localDivergenceWithin_summand_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun y : E =>
            chartCoeffOnE (I := I) α X i y *
              chartDensityOnE (I := I) g α y)
          (extChartAt I α x))
      (chartAt H α).source := by
  have hpartial : ContDiffOn ℝ ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target :=
    partialDerivWithin_chartCoeffOnE_mul_chartDensityOnE_contDiffOn
      (I := I) g α X i
  have hpartialM : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target := hpartial.contMDiffOn
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
      (chartAt H α).source :=
    extChartAt_contMDiffOn_chartAt_source (I := I) α
  have hsubset : (chartAt H α).source ⊆
      (extChartAt I α : M → E) ⁻¹' (extChartAt I α).target :=
    fun x hx => extChartAt_mapsTo_target (I := I) α hx
  exact hpartialM.comp hchart hsubset

lemma localDivergenceWithin_numerator_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
      (chartAt H α).source :=
  contMDiffOn_finsetSum
    (fun i _ => localDivergenceWithin_summand_contMDiffOn (I := I) g α X i)

private lemma chartDensity_contMDiffOn_chartAt_source
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity (I := I) g α) (chartAt H α).source :=
  chartDensity_contMDiffOn (I := I) g α

private lemma chartDensity_ne_zero_on_chartAt_source
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ x ∈ (chartAt H α).source, chartDensity (I := I) g α x ≠ 0 :=
  fun _ hx => ne_of_gt (chartDensity_pos (I := I) g α hx)

theorem localDivergenceWithin_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (localDivergenceWithin (I := I) g α X)
      (chartAt H α).source := by
  have hnum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
      (chartAt H α).source :=
    localDivergenceWithin_numerator_contMDiffOn (I := I) g α X
  have hden : ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity (I := I) g α)
      (chartAt H α).source :=
    chartDensity_contMDiffOn_chartAt_source (I := I) g α
  exact hnum.div₀ hden (chartDensity_ne_zero_on_chartAt_source (I := I) g α)

theorem localDivergenceWithin_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (localDivergenceWithin (I := I) g α X) (chartAt H α).source :=
  (localDivergenceWithin_contMDiffOn (I := I) g α X).continuousOn

theorem localDivergenceWithin_eq_trace_fderivWithin
    (g : SmoothRiemannianMetric I M) (alpha : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ (chartAt H alpha).source) :
    localDivergenceWithin (I := I) g alpha X x =
      LinearMap.trace Real E
        (fderivWithin Real
          (fun y : E => chartDensityOnE (I := I) g alpha y •
            ((trivializationAt E (TangentSpace I) alpha)
              ⟨(extChartAt I alpha).symm y, X ((extChartAt I alpha).symm y)⟩).2)
          (extChartAt I alpha).target (extChartAt I alpha x)).toLinearMap /
        chartDensity (I := I) g alpha x := by
  let b := chartModelBasis E
  let u : E → E := fun y => chartDensityOnE (I := I) g alpha y •
    ((trivializationAt E (TangentSpace I) alpha)
      ⟨(extChartAt I alpha).symm y, X ((extChartAt I alpha).symm y)⟩).2
  have hu_eq : u = fun y => ∑ i, (chartCoeffOnE (I := I) alpha X i y *
      chartDensityOnE (I := I) g alpha y) • b i := by
    funext y
    rw [← b.sum_repr (u y)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [u, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hu : ContDiffOn Real ∞ u (extChartAt I alpha).target := by
    rw [hu_eq]
    exact ContDiffOn.sum fun i _ =>
      (chartCoeffOnE_mul_chartDensityOnE_contDiffOn g alpha X i).smul contDiffOn_const
  have hxy : extChartAt I alpha x ∈ (extChartAt I alpha).target := by
    apply (extChartAt I alpha).map_source
    simpa only [extChartAt_source_eq_chartAt_source] using hx
  have htrace := DifferentialGeometry.Analysis.trace_fderivWithin_eq_sum b
    (uniqueDiffOn_extChartAt_target (I := I) alpha _ hxy)
    (hu.differentiableOn (by simp) _ hxy)
  rw [localDivergenceWithin_def]
  change _ = LinearMap.trace Real E
    (fderivWithin Real u (extChartAt I alpha).target (extChartAt I alpha x)).toLinearMap / _
  rw [htrace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivWithin
  congr 2
  funext y
  simp only [u, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/LocalFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartLocalIbp.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def chartImageOfTsupport (α : M) (φ : M → ℝ) : Set E :=
  (extChartAt I α) '' tsupport φ

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isCompact
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsCompact (chartImageOfTsupport (I := I) α φ) := by
  unfold chartImageOfTsupport
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport φ) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hx
  exact (hφ_compactSupport : IsCompact (tsupport φ)).image_of_continuousOn hcontOn

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_subset_target
    (α : M) {φ : M → ℝ}
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    chartImageOfTsupport (I := I) α φ ⊆ (extChartAt I α).target := by
  intro y hy
  rcases hy with ⟨x, hxsupp, hxy⟩
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hxsupp
  have : (extChartAt I α) x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  rwa [hxy] at this

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isClosed
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsClosed (chartImageOfTsupport (I := I) α φ) :=
  (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support).isClosed

omit [Module.Finite ℝ E] in
private lemma chartImageOfTsupport_subset_interior_target
    (α : M) {φ : M → ℝ}
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    chartImageOfTsupport (I := I) α φ ⊆ interior (extChartAt I α).target := by
  intro y hy
  rcases hy with ⟨x, hxsupp, hxy⟩
  have hx_source : x ∈ (chartAt H α).source := hφ_support hxsupp
  have hx_int : x ∈ I.interior M := hφ_int hxsupp
  have h := extChartAt_mem_interior_target_of_isInteriorPoint
    (I := I) (M := M) α hx_source hx_int
  rwa [hxy] at h

private def vwIntegrandOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y => (extChartAt I α).target.indicator
    (fun z => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y

private lemma vwIntegrandOnE_apply_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    vwIntegrandOnE (I := I) g α X i y =
      chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y :=
  Set.indicator_of_mem hy _

private lemma vwIntegrandOnE_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∉ (extChartAt I α).target) :
    vwIntegrandOnE (I := I) g α X i y = 0 :=
  Set.indicator_of_notMem hy _

private lemma vwIntegrandOnE_contDiffOn_interior_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (vwIntegrandOnE (I := I) g α X i)
      (interior (extChartAt I α).target) := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun y : E => chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  refine (hsmooth.mono interior_subset).congr ?_
  intro y hy
  rw [vwIntegrandOnE_apply_of_mem (I := I) g α X i (interior_subset hy)]

private def phiOnE (α : M) (φ : M → ℝ) : E → ℝ :=
  fun y => (extChartAt I α).target.indicator
    (fun z => φ ((extChartAt I α).symm z)) y

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_mem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = φ ((extChartAt I α).symm y) :=
  Set.indicator_of_mem hy _

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_notMem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∉ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = 0 :=
  Set.indicator_of_notMem hy _

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_eq_scalarOnE_on_target
    (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = scalarOnE (I := I) α φ y := by
  rw [phiOnE_apply_of_mem (I := I) α φ hy]
  rfl

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiffOn_interior_target
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (phiOnE (I := I) α φ)
      (interior (extChartAt I α).target) := by
  have hsmooth : ContDiffOn ℝ ∞
      (scalarOnE (I := I) α φ) (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hφ
  refine (hsmooth.mono interior_subset).congr ?_
  intro y hy
  exact phiOnE_eq_scalarOnE_on_target (I := I) α φ (interior_subset hy)

omit [Module.Finite ℝ E] in
private lemma contDiff_of_smooth_on_open_zero_outside
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsClosed K)
    (hKU : K ⊆ U) {f : E → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_zero : ∀ y, y ∉ K → f y = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf_smooth.contDiffWithinAt hy).contDiffAt (hU.mem_nhds hy)
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hKc_open : IsOpen Kᶜ := hK.isOpen_compl
    have hf_zero_on : Kᶜ ∈ 𝓝 y := hKc_open.mem_nhds hyK
    have hzero_at : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) y :=
      (contDiff_const).contDiffAt
    refine hzero_at.congr_of_eventuallyEq ?_
    filter_upwards [hf_zero_on] with z hz
    exact hf_zero z hz

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_support_subset_chartImage
    (α : M) (φ : M → ℝ) :
    Function.support (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT] at hy
    refine ⟨(extChartAt I α).symm y, ?_, ?_⟩
    · exact subset_tsupport _ hy
    · exact (extChartAt I α).right_inv hyT
  · rw [phiOnE_apply_of_notMem (I := I) α φ hyT] at hy
    exact (hy rfl).elim

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_tsupport_subset_chartImage
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    tsupport (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  refine closure_minimal (phiOnE_support_subset_chartImage (I := I) α φ) ?_
  exact chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_hasCompactSupport
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    HasCompactSupport (phiOnE (I := I) α φ) := by
  refine HasCompactSupport.intro
    (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
  intro y hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
    by_contra hne
    have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
    have : y ∈ chartImageOfTsupport (I := I) α φ :=
      ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
    exact hy this
  · exact phiOnE_apply_of_notMem (I := I) α φ hyT

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiff
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ContDiff ℝ ∞ (phiOnE (I := I) α φ) := by
  refine contDiff_of_smooth_on_open_zero_outside
    (U := interior (extChartAt I α).target)
    isOpen_interior
    (K := chartImageOfTsupport (I := I) α φ)
    (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
    (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
  · exact phiOnE_contDiffOn_interior_target (I := I) α hφ
  · intro y hy
    by_cases hyT : y ∈ (extChartAt I α).target
    · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
      by_contra hne
      have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
      have : y ∈ chartImageOfTsupport (I := I) α φ :=
        ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
      exact hy this
    · exact phiOnE_apply_of_notMem (I := I) α φ hyT

private lemma vwIntegrandOnE_differentiableOn_interior_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ y ∈ interior (extChartAt I α).target,
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y := by
  intro y hy
  have h_at : ContDiffWithinAt ℝ ∞
      (vwIntegrandOnE (I := I) g α X i)
      (interior (extChartAt I α).target) y :=
    vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i y hy
  exact ((h_at.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp))

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma fderiv_phiOnE_eq_fderiv_scalarOnE
    (α : M) (φ : M → ℝ)
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    fderiv ℝ (phiOnE (I := I) α φ) y =
      fderiv ℝ (scalarOnE (I := I) α φ) y := by
  have h_eq : phiOnE (I := I) α φ =ᶠ[𝓝 y] scalarOnE (I := I) α φ := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact phiOnE_eq_scalarOnE_on_target (I := I) α φ (interior_subset hz)
  exact Filter.EventuallyEq.fderiv_eq h_eq

private theorem ibp_per_index
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M)
    (i : Fin (Module.finrank ℝ E)) :
    ∫ y, vwIntegrandOnE (I := I) g α X i y *
        fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) =
      -∫ y, fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support hφ_int
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hvw_diff_on_interior :=
    vwIntegrandOnE_differentiableOn_interior_target (I := I) g α X i
  have hphi_tsupp_in_interior_target : tsupport (phiOnE (I := I) α φ) ⊆
      interior (extChartAt I α).target := by
    refine (phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support).trans ?_
    exact chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int
  have hvw_diff_tsupp_phi : ∀ y ∈ tsupport (phiOnE (I := I) α φ),
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y :=
    fun y hy => hvw_diff_on_interior y (hphi_tsupp_in_interior_target hy)
  have hphi_diff : ∀ y, DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y => hphi_smooth.differentiable (by simp) |>.differentiableAt
  have hphi_diff_tsupp_vw : ∀ y ∈ tsupport (vwIntegrandOnE (I := I) g α X i),
      DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y _ => hphi_diff y
  have : IsFiniteMeasureOnCompacts (modelHaar (E := E)) := by infer_instance
  have hI1_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside
      (U := interior (extChartAt I α).target)
      isOpen_interior
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
    · exact (vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i).mul
        ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support hφ_int).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI1_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hfg_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI1_smooth.continuous.integrable_of_hasCompactSupport hI1_compactSupport
  have hI2_smooth : ContDiff ℝ ∞
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside
      (U := interior (extChartAt I α).target)
      isOpen_interior
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (interior (extChartAt I α).target) :=
        (vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i).fderiv_of_isOpen
          isOpen_interior (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (interior (extChartAt I α).target) := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) (interior (extChartAt I α).target) :=
        hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support hφ_int).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI2_compactSupport : HasCompactSupport
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hf'g_int : Integrable
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI2_smooth.continuous.integrable_of_hasCompactSupport hI2_compactSupport
  have hI3_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine contDiff_of_smooth_on_open_zero_outside
      (U := interior (extChartAt I α).target)
      isOpen_interior
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
    · have hphi_smooth_total : ContDiff ℝ ∞ (phiOnE (I := I) α φ) := hphi_smooth
      have hphi_fderiv_total : ContDiff ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ)) := by
        have := hphi_smooth_total.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
        exact this
      have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (interior (extChartAt I α).target) := hphi_fderiv_total.contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (interior (extChartAt I α).target) := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
          (interior (extChartAt I α).target) :=
        hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [hfderiv_zero]
      have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
        rw [fderiv_const]
        rfl
      rw [hfderiv_const_zero]
      simp
  have hI3_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
        fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
      hphi_zero_on_nhd.fderiv_eq
    rw [hfderiv_zero]
    have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
      rw [fderiv_const]
      rfl
    rw [hfderiv_const_zero]
    simp
  have hfg'_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (modelHaar (E := E)) :=
    hI3_smooth.continuous.integrable_of_hasCompactSupport hI3_compactSupport
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g_int hfg'_int hfg_int
    hvw_diff_tsupp_phi hphi_diff_tsupp_vw

private lemma localDivergenceWithin_continuousOn_baseSet
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (localDivergenceWithin (I := I) g α X) (chartAt H α).source :=
  localDivergenceWithin_continuousOn (I := I) g α X

private lemma localDivergenceWithin_mul_phi_measurable
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Measurable (fun x => localDivergenceWithin (I := I) g α X x * φ x) := by
  set s : Set M := (chartAt H α).source
  have hs_open : IsOpen s := (chartAt H α).open_source
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hldiv_cont_s : ContinuousOn (localDivergenceWithin (I := I) g α X) s :=
    localDivergenceWithin_continuousOn_baseSet (I := I) g α X
  have hφ_cont_s : ContinuousOn φ s := hφ_cont.continuousOn
  have hprod_cont_s : ContinuousOn
      (fun x => localDivergenceWithin (I := I) g α X x * φ x) s :=
    hldiv_cont_s.mul hφ_cont_s
  have h_zero_off : ∀ x ∉ s, localDivergenceWithin (I := I) g α X x * φ x = 0 := by
    intro x hx
    have hxsupp : x ∉ tsupport φ := fun h => hx (hφ_support h)
    have : φ x = 0 := by
      by_contra hne
      exact hxsupp (subset_tsupport _ hne)
    rw [this, mul_zero]
  classical
  have hzero_cont : ContinuousOn (fun _ : M => (0 : ℝ)) sᶜ := continuousOn_const
  have hpiecewise_meas : Measurable (s.piecewise
      (fun x => localDivergenceWithin (I := I) g α X x * φ x)
      (fun _ : M => (0 : ℝ))) :=
    hprod_cont_s.measurable_piecewise hzero_cont hs_meas
  have h_eq : (fun x => localDivergenceWithin (I := I) g α X x * φ x) =
      s.piecewise (fun x => localDivergenceWithin (I := I) g α X x * φ x)
        (fun _ : M => (0 : ℝ)) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h_zero_off x hx]
  rw [h_eq]
  exact hpiecewise_meas

private lemma tangentSectionAction_measurable
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    Measurable (tangentSectionAction (I := I) X φ) := by
  have h_zero_off : ∀ x, x ∉ tsupport φ →
      tangentSectionAction (I := I) X φ x = 0 := by
    intro x hx
    have hOpen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hphi_zero_on_nhd : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hOpen_compl.mem_nhds hx] with z hz
      by_contra hne
      exact hz (subset_tsupport _ hne)
    have hmfderiv_zero : mfderiv I 𝓘(ℝ) φ x = 0 := by
      have h_eq : mfderiv I 𝓘(ℝ) φ x = mfderiv I 𝓘(ℝ) (fun _ : M => (0 : ℝ)) x :=
        Filter.EventuallyEq.mfderiv_eq hphi_zero_on_nhd
      rw [h_eq, mfderiv_const]; rfl
    change mfderiv I 𝓘(ℝ) φ x (X x) = 0
    rw [hmfderiv_zero]; rfl
  have h_meas_support : ContinuousOn (tangentSectionAction (I := I) X φ)
      (tsupport φ) := by
    have h_in_smooth_domain : tsupport φ ⊆
        (extChartAt I α).source ∩
          (extChartAt I α) ⁻¹' interior (extChartAt I α).target := by
      intro x hx
      have hx_source : x ∈ (chartAt H α).source := hφ_support hx
      have hx_intM : x ∈ I.interior M := hφ_int hx
      refine ⟨?_, ?_⟩
      · rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_source
      · exact extChartAt_mem_interior_target_of_isInteriorPoint
          (I := I) (M := M) α hx_source hx_intM
    have h_cmd := (tangentSectionAction_contMDiffOn (I := I) α X hφ).mono
      h_in_smooth_domain
    exact h_cmd.continuousOn
  set T : Set M := tsupport φ with hT_def
  have hT_closed : IsClosed T := isClosed_tsupport _
  have hT_meas : MeasurableSet T := hT_closed.measurableSet
  classical
  have hzero_cont : ContinuousOn (fun _ : M => (0 : ℝ)) Tᶜ := continuousOn_const
  have hpiecewise_meas : Measurable (T.piecewise
      (tangentSectionAction (I := I) X φ)
      (fun _ : M => (0 : ℝ))) :=
    h_meas_support.measurable_piecewise hzero_cont hT_meas
  have h_eq : tangentSectionAction (I := I) X φ =
      T.piecewise (tangentSectionAction (I := I) X φ) (fun _ : M => (0 : ℝ)) := by
    funext x
    by_cases hx : x ∈ T
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h_zero_off x hx]
  rw [h_eq]
  exact hpiecewise_meas

private lemma localDivergenceWithin_mul_phi_pullback_zero_off_chartImage
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ}
    {y : E} (hyT : y ∈ (extChartAt I α).target)
    (hy : y ∉ chartImageOfTsupport (I := I) α φ) :
    chartDensity (I := I) g α ((extChartAt I α).symm y) *
      (localDivergenceWithin (I := I) g α X ((extChartAt I α).symm y) *
        φ ((extChartAt I α).symm y)) = 0 := by
  have hsymm_notin : (extChartAt I α).symm y ∉ tsupport φ := by
    intro hsymm_in
    apply hy
    refine ⟨(extChartAt I α).symm y, hsymm_in, ?_⟩
    exact (extChartAt I α).right_inv hyT
  have hφ_zero : φ ((extChartAt I α).symm y) = 0 := by
    by_contra hne
    exact hsymm_notin (subset_tsupport _ hne)
  rw [hφ_zero, mul_zero, mul_zero]

private lemma localDivergenceWithin_mul_phi_pullback_eq_on_chartImage
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ}
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M)
    {y : E} (hy_image : y ∈ chartImageOfTsupport (I := I) α φ) :
    chartDensity (I := I) g α ((extChartAt I α).symm y) *
      (localDivergenceWithin (I := I) g α X ((extChartAt I α).symm y) *
        φ ((extChartAt I α).symm y)) =
      (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
        phiOnE (I := I) α φ y := by
  classical
  have hyT : y ∈ (extChartAt I α).target :=
    chartImageOfTsupport_subset_target (I := I) α hφ_support hy_image
  have hy_int : y ∈ interior (extChartAt I α).target :=
    chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int hy_image
  have hsymm : (extChartAt I α) ((extChartAt I α).symm y) = y :=
    (extChartAt I α).right_inv hyT
  have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hyT
  have hsymmbase : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
    exact hsymmsrc
  have hρ_pos : 0 < chartDensity (I := I) g α ((extChartAt I α).symm y) :=
    chartDensity_pos (I := I) g α hsymmbase
  rw [localDivergenceWithin_def]
  rw [hsymm]
  rw [phiOnE_apply_of_mem (I := I) α φ hyT]
  have h_partial_eq : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I α).target i
        (fun z : E =>
          chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y := by
    intro i
    rw [partialDerivWithin_extChartAt_target_eq_partialDeriv
          (I := I) (M := M) α i _ hy_int]
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have htarget_nhd : (extChartAt I α).target ∈ 𝓝 y := by
      refine Filter.mem_of_superset (isOpen_interior.mem_nhds hy_int) ?_
      exact interior_subset
    have h_eq : (fun z : E =>
          chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) =ᶠ[𝓝 y]
        vwIntegrandOnE (I := I) g α X i := by
      filter_upwards [htarget_nhd] with z hz
      exact (vwIntegrandOnE_apply_of_mem (I := I) g α X i hz).symm
    rw [h_eq.fderiv_eq]
  rw [Finset.sum_congr rfl (fun i _ => h_partial_eq i)]
  field_simp

private lemma lhs_chart_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ∫ x, localDivergenceWithin (I := I) g α X x * φ x
        ∂(chartLocalMeasure (I := I) g α) =
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  classical
  set h : M → ℝ := fun x => localDivergenceWithin (I := I) g α X x * φ x with hh_def
  have hh_meas : Measurable h :=
    localDivergenceWithin_mul_phi_measurable (I := I) g α X hφ.continuous hφ_support
  rw [integral_chartLocalMeasure (I := I) g α h hh_meas]
  have hT_meas := measurableSet_extChartAt_target (I := I) α
  rw [show ∫ y, (∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) from ?_]
  · refine setIntegral_congr_fun hT_meas ?_
    intro y hyT
    by_cases hy_image : y ∈ chartImageOfTsupport (I := I) α φ
    · have hy_int : y ∈ interior (extChartAt I α).target :=
        chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int hy_image
      have heq := localDivergenceWithin_mul_phi_pullback_eq_on_chartImage
        (I := I) g α X hφ_support hφ_int hy_image
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          h ((extChartAt I α).symm y) = _
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          (localDivergenceWithin (I := I) g α X ((extChartAt I α).symm y) *
            φ ((extChartAt I α).symm y)) = _
      rw [heq]
      rfl
    · have hzero_lhs := localDivergenceWithin_mul_phi_pullback_zero_off_chartImage
        (I := I) g α X (φ := φ) hyT hy_image
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          h ((extChartAt I α).symm y) = _
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          (localDivergenceWithin (I := I) g α X ((extChartAt I α).symm y) *
            φ ((extChartAt I α).symm y)) = _
      rw [hzero_lhs]
      have hsymm_notin : (extChartAt I α).symm y ∉ tsupport φ := by
        intro hsymm_in
        apply hy_image
        refine ⟨(extChartAt I α).symm y, hsymm_in, ?_⟩
        exact (extChartAt I α).right_inv hyT
      have hφ_zero : φ ((extChartAt I α).symm y) = 0 := by
        by_contra hne
        exact hsymm_notin (subset_tsupport _ hne)
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        rw [phiOnE_apply_of_mem (I := I) α φ hyT, hφ_zero]
      symm
      change (∑ i : Fin (Module.finrank ℝ E),
          fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
            phiOnE (I := I) α φ y = 0
      rw [hphi_zero, mul_zero]
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := modelHaar (E := E))
      (s := (extChartAt I α).target) ?_).symm
    intro y hy
    rw [phiOnE_apply_of_notMem (I := I) α φ hy, mul_zero]

private lemma rhs_chart_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        ∂(modelHaar (E := E)) := by
  classical
  have htsa_meas : Measurable (tangentSectionAction (I := I) X φ) :=
    tangentSectionAction_measurable (I := I) α X hφ hφ_support hφ_int
  rw [integral_chartLocalMeasure (I := I) g α (tangentSectionAction (I := I) X φ)
      htsa_meas]
  have hT_meas := measurableSet_extChartAt_target (I := I) α
  rw [show ∫ y, (∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        ∂(modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        ∂(modelHaar (E := E)) from ?_]
  · refine setIntegral_congr_fun hT_meas ?_
    intro y hyT
    by_cases hy_image : y ∈ chartImageOfTsupport (I := I) α φ
    · have hy_int : y ∈ interior (extChartAt I α).target :=
        chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int hy_image
      have hyT' := hyT
      have hsymm : (extChartAt I α) ((extChartAt I α).symm y) = y :=
        (extChartAt I α).right_inv hyT
      have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hyT
      have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
        exact hsymmsrc
      have h_int_at_symm : extChartAt I α ((extChartAt I α).symm y) ∈
          interior (extChartAt I α).target := by
        rw [hsymm]; exact hy_int
      have htsa_eq := tangentSectionAction_chartLocal (I := I) α X hφ hsymmchart
        h_int_at_symm
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) = _
      rw [htsa_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [vwIntegrandOnE_apply_of_mem (I := I) g α X i hyT']
      have h_fd : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (scalarOnE (I := I) α φ) y :=
        fderiv_phiOnE_eq_fderiv_scalarOnE (I := I) α φ hy_int
      rw [h_fd]
      rw [hsymm]
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          (chartCoeff (I := I) α X i ((extChartAt I α).symm y) *
            fderiv ℝ (scalarOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        = chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y *
            fderiv ℝ (scalarOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
      have h_coeff : chartCoeffOnE (I := I) α X i y =
          chartCoeff (I := I) α X i ((extChartAt I α).symm y) := rfl
      have h_density : chartDensityOnE (I := I) g α y =
          chartDensity (I := I) g α ((extChartAt I α).symm y) := rfl
      rw [h_coeff, h_density]
      ring
    · have hsymm_notin : (extChartAt I α).symm y ∉ tsupport φ := by
        intro hsymm_in
        apply hy_image
        refine ⟨(extChartAt I α).symm y, hsymm_in, ?_⟩
        exact (extChartAt I α).right_inv hyT
      have htsa_zero : tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) = 0 := by
        have hOpen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
        have hphi_zero_on_nhd : φ =ᶠ[𝓝 ((extChartAt I α).symm y)]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hOpen_compl.mem_nhds hsymm_notin] with z hz
          by_contra hne
          exact hz (subset_tsupport _ hne)
        have hmfderiv_zero : mfderiv I 𝓘(ℝ) φ ((extChartAt I α).symm y) = 0 := by
          have h_eq : mfderiv I 𝓘(ℝ) φ ((extChartAt I α).symm y) =
              mfderiv I 𝓘(ℝ) (fun _ : M => (0 : ℝ)) ((extChartAt I α).symm y) :=
            Filter.EventuallyEq.mfderiv_eq hphi_zero_on_nhd
          rw [h_eq, mfderiv_const]; rfl
        change mfderiv I 𝓘(ℝ) φ ((extChartAt I α).symm y) (X ((extChartAt I α).symm y)) = 0
        rw [hmfderiv_zero]; rfl
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) = _
      rw [htsa_zero, mul_zero]
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy_image] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have h_fd_zero : fderiv ℝ (phiOnE (I := I) α φ) y = 0 := by
        have heq : fderiv ℝ (phiOnE (I := I) α φ) y =
            fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
          hphi_zero_on_nhd.fderiv_eq
        rw [heq]
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
        rw [fderiv_const]; rfl
      symm
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [h_fd_zero]
      simp
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := modelHaar (E := E))
      (s := (extChartAt I α).target) ?_).symm
    intro y hy
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [vwIntegrandOnE_apply_of_notMem (I := I) g α X i hy, zero_mul]

private lemma summand_int_lhs
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) *
        phiOnE (I := I) α φ y) (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support hφ_int
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hI_smooth : ContDiff ℝ ∞
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside
      (U := interior (extChartAt I α).target)
      isOpen_interior
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (interior (extChartAt I α).target) :=
        (vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i).fderiv_of_isOpen
          isOpen_interior (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (interior (extChartAt I α).target) := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) (interior (extChartAt I α).target) :=
        hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul hphi_smooth.contDiffOn
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI_compactSupport : HasCompactSupport
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

private lemma summand_int_rhs
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      vwIntegrandOnE (I := I) g α X i y *
        fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support hφ_int
  have hI_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine contDiff_of_smooth_on_open_zero_outside
      (U := interior (extChartAt I α).target)
      isOpen_interior
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_interior_target (I := I) α hφ_support hφ_int) ?_ ?_
    · have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (interior (extChartAt I α).target) :=
        (hphi_smooth.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (interior (extChartAt I α).target) := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
          (interior (extChartAt I α).target) :=
        hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_interior_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y = 0 := by
        have heq : fderiv ℝ (phiOnE (I := I) α φ) y =
            fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
          hphi_zero_on_nhd.fderiv_eq
        rw [heq]
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
        rw [fderiv_const]; rfl
      rw [hfderiv_zero]; simp
  have hI_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y = 0 := by
      have heq : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [heq]
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
      rw [fderiv_const]; rfl
    rw [hfderiv_zero]; simp
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

theorem chart_local_ibp_within
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ∫ x, localDivergenceWithin (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      -∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) := by
  classical
  rw [lhs_chart_target (I := I) g α X hφ hφ_support hφ_int]
  rw [rhs_chart_target (I := I) g α X hφ hφ_compactSupport hφ_support hφ_int]
  have h_lhs_distrib :
      (fun y : E => (∑ i : Fin (Module.finrank ℝ E),
            fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) *
              phiOnE (I := I) α φ y) =
        (fun y : E => ∑ i : Fin (Module.finrank ℝ E),
          fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) *
            phiOnE (I := I) α φ y) := by
    funext y
    rw [Finset.sum_mul]
  rw [h_lhs_distrib]
  rw [integral_finsetSum (s := Finset.univ)
        (fun i _ => summand_int_lhs (I := I) g α X hφ hφ_compactSupport hφ_support hφ_int i)]
  have h_each : ∀ i : Fin (Module.finrank ℝ E),
      ∫ y, fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E))
      = -∫ y, vwIntegrandOnE (I := I) g α X i y *
            fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E)) := by
    intro i
    have h_ibp := ibp_per_index (I := I) g α X hφ hφ_compactSupport hφ_support hφ_int i
    linarith [h_ibp]
  rw [Finset.sum_congr rfl (fun i _ => h_each i)]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← integral_finsetSum (s := Finset.univ)
        (fun i _ => summand_int_rhs (I := I) g α X hφ hφ_compactSupport hφ_support hφ_int i)]

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartLocalIbp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartInvariance.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_localDivergenceWithin_eq_of_interior_overlap_support
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source ∩ (chartAt H β).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ∫ x, localDivergenceWithin (I := I) g α X x * φ x
        ∂(chartLocalMeasure (I := I) g α) =
      ∫ x, localDivergenceWithin (I := I) g β X x * φ x
        ∂(chartLocalMeasure (I := I) g β) := by
  have hsupp_α : tsupport φ ⊆ (chartAt H α).source := hφ_support.trans Set.inter_subset_left
  have hsupp_β : tsupport φ ⊆ (chartAt H β).source := hφ_support.trans Set.inter_subset_right
  have hibp_α := chart_local_ibp_within (I := I) g α X hφ hφ_compactSupport hsupp_α hφ_int
  have hibp_β := chart_local_ibp_within (I := I) g β X hφ hφ_compactSupport hsupp_β hφ_int
  rw [hibp_α, hibp_β]
  refine congrArg Neg.neg ?_
  set U : Set M := (chartAt H α).source ∩ (chartAt H β).source with hU_def
  have hU_open : IsOpen U := IsOpen.inter (chartAt H α).open_source (chartAt H β).open_source
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have htsa_support : ∀ x ∉ U, tangentSectionAction (I := I) X φ x = 0 := by
    intro x hx
    have hxsupp : x ∉ tsupport φ := fun h => hx (hφ_support h)
    have hOpen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hphi_zero_on_nhd : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hOpen_compl.mem_nhds hxsupp] with z hz
      by_contra hne
      exact hz (subset_tsupport _ hne)
    have hmfderiv_zero : mfderiv I 𝓘(ℝ) φ x = 0 := by
      have h_eq : mfderiv I 𝓘(ℝ) φ x = mfderiv I 𝓘(ℝ) (fun _ : M => (0 : ℝ)) x :=
        Filter.EventuallyEq.mfderiv_eq hphi_zero_on_nhd
      rw [h_eq, mfderiv_const]; rfl
    change mfderiv I 𝓘(ℝ) φ x (X x) = 0
    rw [hmfderiv_zero]; rfl
  have htsa_α : ∫ x, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g α) =
      ∫ x in U, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g α) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero htsa_support]
  have htsa_β : ∫ x, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g β) =
      ∫ x in U, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g β) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero htsa_support]
  rw [htsa_α, htsa_β]
  have h_meas_eq : (chartLocalMeasure (I := I) g α).restrict U =
      (chartLocalMeasure (I := I) g β).restrict U :=
    chartLocalMeasure_restrict_overlap_eq (I := I) g α β
  rw [show ∫ x in U, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g α) =
        ∫ x, tangentSectionAction (I := I) X φ x
          ∂((chartLocalMeasure (I := I) g α).restrict U) from rfl]
  rw [show ∫ x in U, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g β) =
        ∫ x, tangentSectionAction (I := I) X φ x
          ∂((chartLocalMeasure (I := I) g β).restrict U) from rfl]
  rw [h_meas_eq]

private lemma chartLocalMeasure_open_pos_of_interior_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    {V : Set M} (hVopen : IsOpen V) {x₁ : M} (hx₁V : x₁ ∈ V)
    (hVsub : V ⊆ (chartAt H α).source)
    (hx₁_int : x₁ ∈ I.interior M) :
    0 < chartLocalMeasure (I := I) g α V := by
  classical
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hx₁_chart : x₁ ∈ (chartAt H α).source := hVsub hx₁V
  have hx₁_target_int : extChartAt I α x₁ ∈ interior (extChartAt I α).target :=
    extChartAt_mem_interior_target_of_isInteriorPoint
      (I := I) (M := M) α hx₁_chart hx₁_int
  have hx₁_range_int : extChartAt I α x₁ ∈ interior (Set.range I) := by
    have h_subset : interior (extChartAt I α).target ⊆ interior (Set.range I) := by
      change interior ((chartAt H α).extend I).target ⊆ _
      exact OpenPartialHomeomorph.interior_extend_target_subset_interior_range _
    exact h_subset hx₁_target_int
  have hind_meas : Measurable (V.indicator (fun _ : M => (1 : ℝ≥0∞))) :=
    (measurable_const).indicator hVmeas
  have hlint := chartLocalMeasure_lintegral (I := I) g α hind_meas
  have hVvol : chartLocalMeasure (I := I) g α V =
      ∫⁻ x, V.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ chartLocalMeasure (I := I) g α := by
    rw [lintegral_indicator hVmeas, setLIntegral_const, one_mul]
  rw [hVvol, hlint]
  set T : Set E := (extChartAt I α).target with hT_def
  have hT_meas : MeasurableSet T := measurableSet_extChartAt_target (I := I) α
  have hVsub' : V ⊆ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hVsub
  have hV_nhds : V ∈ 𝓝 x₁ := hVopen.mem_nhds hx₁V
  have hx₁source : x₁ ∈ (extChartAt I α).source := hVsub' hx₁V
  have hImageNhd : (extChartAt I α) '' V ∈ 𝓝 ((extChartAt I α) x₁) :=
    extChartAt_image_nhds_mem_nhds_of_mem_interior_range (I := I) (M := M)
      (x := α) (y := x₁) hx₁source hx₁_range_int hV_nhds
  rcases mem_nhds_iff.mp hImageNhd with ⟨W, hW_sub, hW_open, hW_mem⟩
  have hW_meas : MeasurableSet W := hW_open.measurableSet
  have hW_ne : W.Nonempty := ⟨(extChartAt I α) x₁, hW_mem⟩
  have hW_pos : 0 < (modelHaar (E := E)) W := hW_open.measure_pos _ hW_ne
  have hW_sub_T : W ⊆ T := by
    intro y hyW
    rcases hW_sub hyW with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := hVsub' hxV
    have : (extChartAt I α) x ∈ T := (extChartAt I α).map_source hxsrc
    rwa [hxy] at this
  have hdensity_on_W : ∀ y ∈ W, 0 < chartDensity g α ((extChartAt I α).symm y) := by
    intro y hyW
    rcases hW_sub hyW with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := hVsub' hxV
    have hleft : (extChartAt I α).symm y = x := by
      rw [← hxy]; exact (extChartAt I α).left_inv hxsrc
    rw [hleft]
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hVsub hxV
    exact chartDensity_pos (I := I) g α hxbase
  have hind_on_W : ∀ y ∈ W,
      V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) = 1 := by
    intro y hyW
    rcases hW_sub hyW with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := hVsub' hxV
    have hleft : (extChartAt I α).symm y = x := by
      rw [← hxy]; exact (extChartAt I α).left_inv hxsrc
    rw [hleft, Set.indicator_of_mem hxV]
  have h_restrict_subset :
      ∫⁻ y in W, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
            V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
              ∂(modelHaar (E := E))
        ≤ ∫⁻ y in T, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
            V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
              ∂(modelHaar (E := E)) :=
    lintegral_mono_set hW_sub_T
  refine lt_of_lt_of_le ?_ h_restrict_subset
  by_contra h0
  have h0' : ¬ (0 < ∫⁻ y in W, ENNReal.ofReal
      (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
          ∂(modelHaar (E := E))) := h0
  have h0eq :
      ∫⁻ y in W, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
          V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
            ∂(modelHaar (E := E)) = 0 :=
    le_antisymm (not_lt.mp h0') bot_le
  have haem_density_T : AEMeasurable
      (fun y : E => chartDensity g α ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict (extChartAt I α).target) := by
    have hcontOn : ContinuousOn
        (fun y : E => chartDensity g α ((extChartAt I α).symm y))
        (extChartAt I α).target := by
      refine (chartDensity_continuousOn (I := I) g α).comp
        (continuousOn_extChartAt_symm (I := I) α) ?_
      intro y hy
      have : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy
      rw [extChartAt_source_eq_chartAt_source (I := I)] at this
      exact this
    exact hcontOn.aemeasurable hT_meas
  have haem_density_W : AEMeasurable
      (fun y : E => chartDensity g α ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) :=
    haem_density_T.mono_measure (Measure.restrict_mono hW_sub_T le_rfl)
  have h1 : AEMeasurable
      (fun y : E => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)))
      ((modelHaar (E := E)).restrict W) :=
    ENNReal.measurable_ofReal.comp_aemeasurable haem_density_W
  have hsymm_aem_T : AEMeasurable (extChartAt I α).symm
      ((modelHaar (E := E)).restrict (extChartAt I α).target) :=
    (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT_meas
  have hsymm_aem_W : AEMeasurable (extChartAt I α).symm
      ((modelHaar (E := E)).restrict W) :=
    hsymm_aem_T.mono_measure (Measure.restrict_mono hW_sub_T le_rfl)
  have h2 : AEMeasurable
      (fun y : E => V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) :=
    hind_meas.comp_aemeasurable hsymm_aem_W
  have haem_integrand : AEMeasurable
      (fun y : E => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) := h1.mul h2
  have hae_zero := (MeasureTheory.lintegral_eq_zero_iff' haem_integrand).mp h0eq
  have hW_ae_zero :
      ∀ᵐ y ∂(modelHaar (E := E)), y ∈ W →
        ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
          V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) = 0 :=
    (MeasureTheory.ae_restrict_iff' hW_meas).mp hae_zero
  have hW_zero : (modelHaar (E := E)) W = 0 := by
    have hyNotW : ∀ᵐ y ∂(modelHaar (E := E)), y ∉ W := by
      filter_upwards [hW_ae_zero] with y hy
      intro hyW
      have hpos : 0 < ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
          V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) := by
        rw [hind_on_W y hyW, mul_one]
        exact ENNReal.ofReal_pos.mpr (hdensity_on_W y hyW)
      exact (ne_of_gt hpos) (hy hyW)
    exact measure_eq_zero_iff_ae_notMem.mpr hyNotW
  exact (ne_of_gt hW_pos) hW_zero

private lemma exists_open_neighborhood_positive
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hfcont : ContinuousOn f U)
    {x : M} (hxU : x ∈ U) (hfx : 0 < f x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, f x / 2 < f y := by
  classical
  have hfx2 : 0 < f x / 2 := by positivity
  have hfcont_at : ContinuousAt f x :=
    (hfcont x hxU).continuousAt (hU.mem_nhds hxU)
  have hfx_lt : f x / 2 < f x := by linarith
  obtain ⟨V₀, hV₀_nhd, hV₀⟩ : ∃ V₀ ∈ 𝓝 x, ∀ y ∈ V₀, f x / 2 < f y := by
    have := hfcont_at.eventually (p := fun y => f x / 2 < y) ?_
    · exact ⟨_, this, fun y hy => hy⟩
    · exact eventually_nhds_iff.mpr ⟨Ioi (f x / 2), fun _ => id, isOpen_Ioi, hfx_lt⟩
  rcases mem_nhds_iff.mp hV₀_nhd with ⟨W, hW_sub, hW_open, hxW⟩
  refine ⟨W ∩ U, hW_open.inter hU, ⟨hxW, hxU⟩, Set.inter_subset_right, ?_⟩
  intro y hy
  exact hV₀ y (hW_sub hy.1)

private lemma exists_smooth_bump_in_open [T2Space M]
    {V : Set M} (hVopen : IsOpen V) {x : M} (hxV : x ∈ V) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ V ∧ (∀ y, 0 ≤ φ y) ∧ 0 < φ x := by
  classical
  have hVnhd : V ∈ 𝓝 x := hVopen.mem_nhds hxV
  obtain ⟨f, _, hfsupp_subset⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hVnhd
  refine ⟨f, f.contMDiff, f.hasCompactSupport, hfsupp_subset, ?_, ?_⟩
  · intro y; exact f.nonneg
  · rw [f.eq_one]; exact one_pos

omit [Module.Finite ℝ E] in
private lemma isOpen_interior_M : IsOpen (I.interior M) :=
  I.isOpen_interior (M := M) (n := ∞) (by exact (by decide : (∞ : WithTop ℕ∞) ≠ 0))

private theorem localDivergenceWithin_chart_invariance_pos [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) (hx_β : x ∈ (chartAt H β).source)
    (hx_int : x ∈ I.interior M)
    (hΔpos : 0 < localDivergenceWithin (I := I) g α X x -
      localDivergenceWithin (I := I) g β X x) :
    False := by
  classical
  set U : Set M := (chartAt H α).source ∩ (chartAt H β).source ∩ I.interior M
    with hU_def
  have hUopen : IsOpen U := by
    refine IsOpen.inter ?_ isOpen_interior_M
    exact IsOpen.inter (chartAt H α).open_source (chartAt H β).open_source
  have hxU : x ∈ U := ⟨⟨hx_α, hx_β⟩, hx_int⟩
  set Δ : M → ℝ := fun y => localDivergenceWithin (I := I) g α X y -
      localDivergenceWithin (I := I) g β X y with hΔ_def
  have hα_contOn : ContinuousOn (localDivergenceWithin (I := I) g α X) U := by
    refine (localDivergenceWithin_continuousOn (I := I) g α X).mono ?_
    intro x' hx'; exact hx'.1.1
  have hβ_contOn : ContinuousOn (localDivergenceWithin (I := I) g β X) U := by
    refine (localDivergenceWithin_continuousOn (I := I) g β X).mono ?_
    intro x' hx'; exact hx'.1.2
  have hΔ_contOn : ContinuousOn Δ U := hα_contOn.sub hβ_contOn
  obtain ⟨V, hVopen, hxV, hVU, hΔ_pos⟩ :=
    exists_open_neighborhood_positive (M := M) hUopen hΔ_contOn hxU hΔpos
  obtain ⟨φ, hφ_smooth, hφ_compactSupport, hφ_support, hφ_nonneg, hφx_pos⟩ :=
    exists_smooth_bump_in_open (I := I) hVopen hxV
  have hsupp_overlap : tsupport φ ⊆
      (chartAt H α).source ∩ (chartAt H β).source := by
    intro y hy
    exact (hVU (hφ_support hy)).1
  have hsupp_int : tsupport φ ⊆ I.interior M := by
    intro y hy
    exact (hVU (hφ_support hy)).2
  have hint_eq := integral_localDivergenceWithin_eq_of_interior_overlap_support
    (I := I) g α β X hφ_smooth hφ_compactSupport hsupp_overlap hsupp_int
  have hrestrict_eq := chartLocalMeasure_restrict_overlap_eq (I := I) g α β
  set Uoverlap : Set M := (chartAt H α).source ∩ (chartAt H β).source
    with hUoverlap_def
  have hsupp_in_overlap : tsupport φ ⊆ Uoverlap := hsupp_overlap
  have hβ_int_via_restrict :
      ∫ y, localDivergenceWithin (I := I) g β X y * φ y
        ∂(chartLocalMeasure (I := I) g β) =
        ∫ y, localDivergenceWithin (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g α) := by
    have hzero_off : ∀ y ∉ Uoverlap, localDivergenceWithin (I := I) g β X y * φ y = 0 := by
      intro y hy
      have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_overlap h)
      have : φ y = 0 := by
        by_contra hne; exact hy_support (subset_tsupport _ hne)
      rw [this, mul_zero]
    have hβ_to_U : ∫ y, localDivergenceWithin (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g β) =
        ∫ y in Uoverlap, localDivergenceWithin (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g β) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm
    have hα_to_U : ∫ y, localDivergenceWithin (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g α) =
        ∫ y in Uoverlap, localDivergenceWithin (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g α) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm
    rw [hβ_to_U, hα_to_U]
    change ∫ y, localDivergenceWithin (I := I) g β X y * φ y
          ∂((chartLocalMeasure (I := I) g β).restrict Uoverlap) =
        ∫ y, localDivergenceWithin (I := I) g β X y * φ y
          ∂((chartLocalMeasure (I := I) g α).restrict Uoverlap)
    rw [← hrestrict_eq]
  have hsupp_α_chart : tsupport φ ⊆ (chartAt H α).source :=
    hsupp_overlap.trans Set.inter_subset_left
  have hsupp_β_chart : tsupport φ ⊆ (chartAt H β).source :=
    hsupp_overlap.trans Set.inter_subset_right
  have h1_int : Integrable
      (fun y => localDivergenceWithin (I := I) g α X y * φ y)
      (chartLocalMeasure (I := I) g α) := by
    have h_cont_total : Continuous
        (fun y => localDivergenceWithin (I := I) g α X y * φ y) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ (chartAt H α).source
      · have hα_at : ContinuousAt (localDivergenceWithin (I := I) g α X) y :=
          ((localDivergenceWithin_continuousOn (I := I) g α X) y hy).continuousAt
            ((chartAt H α).open_source.mem_nhds hy)
        exact hα_at.mul hφ_smooth.continuous.continuousAt
      · have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_α_chart h)
        have h_open : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
        have hphi_zero_nhd : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hy_support] with z hz
          by_contra hne; exact hz (subset_tsupport _ hne)
        have hzero_nhd : (fun z => localDivergenceWithin (I := I) g α X z * φ z) =ᶠ[𝓝 y]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hphi_zero_nhd] with z hz
          rw [hz, mul_zero]
        exact (continuous_const.continuousAt.congr hzero_nhd.symm)
    have h_compact_support : HasCompactSupport (fun y =>
        localDivergenceWithin (I := I) g α X y * φ y) :=
      hφ_compactSupport.mul_left
    have hsupp_α' : tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y) ⊆
        (chartAt H α).source := by
      refine subset_trans ?_ hsupp_α_chart
      refine closure_minimal ?_ (isClosed_tsupport φ)
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hne
      have : φ y = 0 := by
        by_contra hne'; exact hne (subset_tsupport _ hne')
      exact hy (by rw [this, mul_zero])
    have hμ_support_bound : chartLocalMeasure (I := I) g α
          (tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y)) < ⊤ :=
      chartLocalMeasure_compact_lt_top (I := I) g α h_compact_support hsupp_α'
    obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖localDivergenceWithin (I := I) g α X y * φ y‖ ≤ C :=
      h_compact_support.exists_bound_of_continuous h_cont_total
    refine ⟨h_cont_total.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hbnd : ∀ᵐ y ∂(chartLocalMeasure (I := I) g α),
        ENNReal.ofReal (‖localDivergenceWithin (I := I) g α X y * φ y‖) ≤
        ENNReal.ofReal C *
          (tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y)).indicator
            (fun _ => (1 : ℝ≥0∞)) y := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y)
      · rw [Set.indicator_of_mem hy, mul_one]
        exact ENNReal.ofReal_le_ofReal (hC y)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have : localDivergenceWithin (I := I) g α X y * φ y = 0 := by
          by_contra hne; exact hy (subset_tsupport _ hne)
        rw [this]; simp
    calc ∫⁻ y, ENNReal.ofReal ‖localDivergenceWithin (I := I) g α X y * φ y‖
          ∂(chartLocalMeasure (I := I) g α)
        ≤ ∫⁻ y, ENNReal.ofReal C *
            (tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y)).indicator
              (fun _ => (1 : ℝ≥0∞)) y
          ∂(chartLocalMeasure (I := I) g α) := lintegral_mono_ae hbnd
      _ = ENNReal.ofReal C * chartLocalMeasure (I := I) g α
            (tsupport (fun y => localDivergenceWithin (I := I) g α X y * φ y)) := by
            rw [lintegral_const_mul _ ((measurable_const).indicator
              (isClosed_tsupport _).measurableSet)]
            rw [lintegral_indicator (isClosed_tsupport _).measurableSet]
            rw [setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support_bound
  have h2_int : Integrable
      (fun y => localDivergenceWithin (I := I) g β X y * φ y)
      (chartLocalMeasure (I := I) g α) := by
    have h_cont_total : Continuous
        (fun y => localDivergenceWithin (I := I) g β X y * φ y) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ (chartAt H β).source
      · have hβ_at : ContinuousAt (localDivergenceWithin (I := I) g β X) y :=
          ((localDivergenceWithin_continuousOn (I := I) g β X) y hy).continuousAt
            ((chartAt H β).open_source.mem_nhds hy)
        exact hβ_at.mul hφ_smooth.continuous.continuousAt
      · have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_β_chart h)
        have h_open : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
        have hphi_zero_nhd : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hy_support] with z hz
          by_contra hne; exact hz (subset_tsupport _ hne)
        have hzero_nhd : (fun z => localDivergenceWithin (I := I) g β X z * φ z) =ᶠ[𝓝 y]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hphi_zero_nhd] with z hz
          rw [hz, mul_zero]
        exact (continuous_const.continuousAt.congr hzero_nhd.symm)
    have h_compact_support : HasCompactSupport
        (fun y => localDivergenceWithin (I := I) g β X y * φ y) := hφ_compactSupport.mul_left
    have hsupp_α' : tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y) ⊆
        (chartAt H α).source := by
      refine subset_trans ?_ hsupp_α_chart
      refine closure_minimal ?_ (isClosed_tsupport φ)
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hne
      have : φ y = 0 := by
        by_contra hne'; exact hne (subset_tsupport _ hne')
      exact hy (by rw [this, mul_zero])
    have hμ_support_bound : chartLocalMeasure (I := I) g α
          (tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y)) < ⊤ :=
      chartLocalMeasure_compact_lt_top (I := I) g α h_compact_support hsupp_α'
    obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖localDivergenceWithin (I := I) g β X y * φ y‖ ≤ C :=
      h_compact_support.exists_bound_of_continuous h_cont_total
    refine ⟨h_cont_total.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hbnd : ∀ᵐ y ∂(chartLocalMeasure (I := I) g α),
        ENNReal.ofReal (‖localDivergenceWithin (I := I) g β X y * φ y‖) ≤
        ENNReal.ofReal C *
          (tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y)).indicator
            (fun _ => (1 : ℝ≥0∞)) y := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y)
      · rw [Set.indicator_of_mem hy, mul_one]
        exact ENNReal.ofReal_le_ofReal (hC y)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have : localDivergenceWithin (I := I) g β X y * φ y = 0 := by
          by_contra hne; exact hy (subset_tsupport _ hne)
        rw [this]; simp
    calc ∫⁻ y, ENNReal.ofReal ‖localDivergenceWithin (I := I) g β X y * φ y‖
          ∂(chartLocalMeasure (I := I) g α)
        ≤ ∫⁻ y, ENNReal.ofReal C *
            (tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y)).indicator
              (fun _ => (1 : ℝ≥0∞)) y
          ∂(chartLocalMeasure (I := I) g α) := lintegral_mono_ae hbnd
      _ = ENNReal.ofReal C * chartLocalMeasure (I := I) g α
            (tsupport (fun y => localDivergenceWithin (I := I) g β X y * φ y)) := by
            rw [lintegral_const_mul _ ((measurable_const).indicator
              (isClosed_tsupport _).measurableSet)]
            rw [lintegral_indicator (isClosed_tsupport _).measurableSet]
            rw [setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support_bound
  have hΔ_int_zero :
      ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) = 0 := by
    have hexpand : (fun y => Δ y * φ y) =
        fun y => localDivergenceWithin (I := I) g α X y * φ y -
          localDivergenceWithin (I := I) g β X y * φ y := by
      funext y; simp [Δ, sub_mul]
    rw [hexpand, integral_sub h1_int h2_int, hint_eq, ← hβ_int_via_restrict]
    ring
  have hΔ_int_pos :
      0 < ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := by
    have hV_sub_α : V ⊆ (chartAt H α).source := by
      intro y hy
      exact ((hVU hy).1).1
    have hφx_half_pos : 0 < φ x / 2 := by linarith
    obtain ⟨V₀, hV₀_open, hxV₀, hV₀_sub_V, hφ_pos_V₀⟩ :
        ∃ V₀ : Set M, IsOpen V₀ ∧ x ∈ V₀ ∧ V₀ ⊆ V ∧ ∀ y ∈ V₀, φ x / 2 < φ y :=
      exists_open_neighborhood_positive (M := M) hVopen hφ_smooth.continuous.continuousOn
        hxV hφx_pos
    have hV₀_sub_α : V₀ ⊆ (chartAt H α).source := hV₀_sub_V.trans hV_sub_α
    have hV₀_int : x ∈ V₀ := hxV₀
    have hμ_V₀_pos : 0 < chartLocalMeasure (I := I) g α V₀ :=
      chartLocalMeasure_open_pos_of_interior_mem (I := I) g α hV₀_open hxV₀ hV₀_sub_α
        hx_int
    have hLC : LocallyCompactSpace M := by
      have _hE : ProperSpace E := FiniteDimensional.proper ℝ E
      have _hH : LocallyCompactSpace H := I.locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace H M
    obtain ⟨K, hK_compact, hxK_int, hK_sub_V₀⟩ :=
      exists_compact_subset hV₀_open hxV₀
    set V₁ : Set M := interior K with hV₁_def
    have hV₁_open : IsOpen V₁ := isOpen_interior
    have hxV₁ : x ∈ V₁ := hxK_int
    have hV₁_sub_V₀ : V₁ ⊆ V₀ := interior_subset.trans hK_sub_V₀
    have hV₁_sub_K : V₁ ⊆ K := interior_subset
    have hV₁_sub_α : V₁ ⊆ (chartAt H α).source := hV₁_sub_V₀.trans hV₀_sub_α
    have hμ_V₁_pos : 0 < chartLocalMeasure (I := I) g α V₁ :=
      chartLocalMeasure_open_pos_of_interior_mem (I := I) g α hV₁_open hxV₁ hV₁_sub_α
        hx_int
    have hμ_V₁_lt_top : chartLocalMeasure (I := I) g α V₁ < ⊤ := by
      apply lt_of_le_of_lt (measure_mono hV₁_sub_K)
      have hK_chart_α : K ⊆ (chartAt H α).source := hK_sub_V₀.trans hV₀_sub_α
      exact chartLocalMeasure_compact_lt_top (I := I) g α hK_compact hK_chart_α
    have hΔ_int : Integrable (fun y => Δ y * φ y) (chartLocalMeasure (I := I) g α) := by
      have hexpand : (fun y => Δ y * φ y) =
          fun y => localDivergenceWithin (I := I) g α X y * φ y -
            localDivergenceWithin (I := I) g β X y * φ y := by
        funext y; simp [Δ, sub_mul]
      rw [hexpand]
      exact Integrable.sub h1_int h2_int
    set c : ℝ := Δ x / 2 * (φ x / 2) with hc_def
    have hc_pos : 0 < c := by
      have h1 : 0 < Δ x / 2 := by linarith
      exact mul_pos h1 hφx_half_pos
    have hbound_V₁ : ∀ y ∈ V₁, c ≤ Δ y * φ y := by
      intro y hy
      have hy_V₀ : y ∈ V₀ := hV₁_sub_V₀ hy
      have hy_V : y ∈ V := hV₀_sub_V hy_V₀
      have hΔy : Δ x / 2 < Δ y := hΔ_pos y hy_V
      have hφy : φ x / 2 < φ y := hφ_pos_V₀ y hy_V₀
      have hΔy_pos : 0 < Δ y := by linarith
      have hφy_pos : 0 < φ y := by linarith
      calc c = Δ x / 2 * (φ x / 2) := rfl
        _ ≤ Δ y * (φ x / 2) := by
            apply mul_le_mul_of_nonneg_right hΔy.le; linarith
        _ ≤ Δ y * φ y := by
            apply mul_le_mul_of_nonneg_left hφy.le; linarith
    have hΔphi_nonneg : ∀ y, 0 ≤ Δ y * φ y := by
      intro y
      by_cases hy : y ∈ V
      · have hΔy : Δ x / 2 < Δ y := hΔ_pos y hy
        have hΔy_pos : 0 < Δ y := by linarith
        exact mul_nonneg hΔy_pos.le (hφ_nonneg y)
      · have hy_support : y ∉ tsupport φ := fun h => hy (hφ_support h)
        have hφy : φ y = 0 := by
          by_contra hne; exact hy_support (subset_tsupport _ hne)
        rw [hφy, mul_zero]
    have hV₁_meas : MeasurableSet V₁ := hV₁_open.measurableSet
    have hint_const : ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) =
        (chartLocalMeasure (I := I) g α V₁).toReal * c := by
      rw [setIntegral_const]
      change (chartLocalMeasure (I := I) g α).real V₁ * c = _
      rw [Measure.real]
    have hΔphi_int_on_V₁ : IntegrableOn (fun y => Δ y * φ y) V₁
        (chartLocalMeasure (I := I) g α) := hΔ_int.integrableOn
    have hc_int_on_V₁ : IntegrableOn (fun _ => c) V₁
        (chartLocalMeasure (I := I) g α) :=
      integrableOn_const (hs := hμ_V₁_lt_top.ne)
    have hLB_V₁ : ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) ≤
        ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := by
      refine setIntegral_mono_on hc_int_on_V₁ hΔphi_int_on_V₁ hV₁_meas ?_
      intro y hy; exact hbound_V₁ y hy
    have hLB_total : ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) ≤
        ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) :=
      MeasureTheory.setIntegral_le_integral hΔ_int
        (Filter.Eventually.of_forall hΔphi_nonneg)
    calc 0 < (chartLocalMeasure (I := I) g α V₁).toReal * c := by
            apply mul_pos
            · rw [ENNReal.toReal_pos_iff]
              exact ⟨hμ_V₁_pos, hμ_V₁_lt_top⟩
            · exact hc_pos
      _ = ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) := hint_const.symm
      _ ≤ ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := hLB_V₁
      _ ≤ ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := hLB_total
  linarith

private theorem localDivergenceWithin_chart_invariance_of_isInteriorPoint [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M}
    (hx_α : x ∈ (chartAt H α).source)
    (hx_β : x ∈ (chartAt H β).source)
    (hx_int : x ∈ I.interior M) :
    localDivergenceWithin (I := I) g α X x = localDivergenceWithin (I := I) g β X x := by
  classical
  by_contra hne
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hΔneg | hΔpos
  · refine localDivergenceWithin_chart_invariance_pos
      (I := I) g β α X hx_β hx_α hx_int ?_
    linarith
  · exact localDivergenceWithin_chart_invariance_pos
      (I := I) g α β X hx_α hx_β hx_int hΔpos

theorem localDivergenceWithin_chart_invariance
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (alpha beta : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (ha : x ∈ (chartAt H alpha).source) (hb : x ∈ (chartAt H beta).source) :
    localDivergenceWithin g alpha X x = localDivergenceWithin g beta X x := by
  have hca := (localDivergenceWithin_continuousOn g alpha X).continuousAt
    ((chartAt H alpha).open_source.mem_nhds ha)
  have hcb := (localDivergenceWithin_continuousOn g beta X).continuousAt
    ((chartAt H beta).open_source.mem_nhds hb)
  by_contra hne
  have hev := (hca.sub hcb).eventually_ne (sub_ne_zero.mpr hne)
  have hmem : {y | localDivergenceWithin g alpha X y - localDivergenceWithin g beta X y ≠ 0} ∩
      ((chartAt H alpha).source ∩ (chartAt H beta).source) ∈ 𝓝 x :=
    Filter.inter_mem hev (Filter.inter_mem
      ((chartAt H alpha).open_source.mem_nhds ha) ((chartAt H beta).open_source.mem_nhds hb))
  obtain ⟨y, hy, hyint⟩ := mem_closure_iff_nhds.mp (I.dense_interior (M := M) x) _ hmem
  exact hy.1 (sub_eq_zero.mpr (localDivergenceWithin_chart_invariance_of_isInteriorPoint g alpha beta X
    hy.2.1 hy.2.2 hyint))

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/ChartInvariance.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/Global.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def divergenceGWithBoundary
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun x => localDivergenceWithin (I := I) g x X x

@[simp] lemma divergence_g_with_boundary_def
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceGWithBoundary (I := I) g X x =
      localDivergenceWithin (I := I) g x X x := rfl

theorem voss_weyl_divergence_with_boundary_formula [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) :
    divergenceGWithBoundary (I := I) g X x =
      localDivergenceWithin (I := I) g α X x := by
  unfold divergenceGWithBoundary
  exact localDivergenceWithin_chart_invariance
    (I := I) g x α X (mem_chart_source H x) hx_α

theorem divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_int : x ∈ I.interior M) :
    divergenceGWithBoundary (I := I) g X x = divergenceG (I := I) g X x := by
  unfold divergenceGWithBoundary
  rw [divergence_g_def]
  exact localDivergenceWithin_eq_localDivergence_of_isInteriorPoint
    (I := I) g x X (mem_chart_source H x) hx_int

theorem divergence_g_with_boundary_contMDiff [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(Real) ∞ (divergenceGWithBoundary g X) := by
  intro x
  have hx := (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  have hlocal := (localDivergenceWithin_contMDiffOn g x X x (mem_chart_source H x)).contMDiffAt hx
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  exact voss_weyl_divergence_with_boundary_formula g x X hy


theorem divergence_g_with_boundary_contMDiffOn_interior [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (divergenceGWithBoundary (I := I) g X)
      (I.interior M) :=
  (divergence_g_with_boundary_contMDiff g X).contMDiffOn


theorem divergence_g_with_boundary_continuousOn_interior [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (divergenceGWithBoundary (I := I) g X) (I.interior M) :=
  (divergence_g_with_boundary_contMDiffOn_interior (I := I) g X).continuousOn

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/Divergence/Global.lean ======
