-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Cauchy.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/ResidualMemW1p.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/VariationalIdentity.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedData.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThree.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/CanonicalDerivedData.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedH2Interior.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThreeSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.SmoothApproxSeq.Identification
import Submission.DG.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBound
import Submission.DG.Analysis.Elliptic.Regularity.SmoothFChartResidual.Linearity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.ResidualRegularity.BilinearH1ComplFromDomainPow
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.Differentiated.CrossTermIBP
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP
import Submission.DG.Analysis.Elliptic.Regularity.DiffChart.Differentiated.EffectiveSource
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolev
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Submission.DG.Analysis.Integration.Lp.ContinuousOn
import Submission.DG.Analysis.Sobolev.Approximation.Density.Smooth
import Submission.DG.Analysis.Elliptic.Regularity.ChartBilinear.UniformDiffQuotBoundFromDomain.WeakPartialDerivativeBound
import Submission.DG.Analysis.Elliptic.Regularity.ChartHk.H2NonSmooth
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import Submission.DG.Analysis.Sobolev.Euclidean.Multiplication.MultiplyQuantK

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Cauchy.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace SmoothApproxSeqCauchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1ComplResidual
open DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification
open DifferentialGeometry.Analysis.Laplacian.SmoothFChartResidualBilinearBound
open DifferentialGeometry.Analysis.Laplacian.SmoothFChartResidualLinearity
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def smoothScalarSub
    {g : SmoothRiemannianMetric I M}
    (v₁ v₂ : SmoothScalar g) : SmoothScalar g :=
  { toFun := fun x => v₁.toFun x - v₂.toFun x
    smooth := v₁.smooth.sub v₂.smooth }

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma smoothScalarSub_toFun
    {g : SmoothRiemannianMetric I M}
    (v₁ v₂ : SmoothScalar g) :
    (smoothScalarSub v₁ v₂).toFun = fun x => v₁.toFun x - v₂.toFun x := rfl

theorem smoothApproxSeq_smoothFChartResidual_wkpNorm_cauchy
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y =>
          smoothFChartResidual
            (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification.smoothApproxSeq
              (I := I) (M := M) g hu_h m) y -
          smoothFChartResidual
            (I := I) (M := M) g α
            (DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification.smoothApproxSeq
              (I := I) (M := M) g hu_h n) y)
        (chartTargetEuclid (I := I) (M := M) α) ≤ ENNReal.ofReal ε := by
  classical
  intro ε hε
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    wkpNorm_smoothFChartResidual_le_wkpNormChart (I := I) (M := M) g α
  have hε_C_pos : 0 < ε / (2 * C) := by positivity
  obtain ⟨N0, hN0_real⟩ := exists_nat_gt (1 / (ε / (2 * C)) - 1)
  have hN1_pos : (0 : ℝ) < (N0 : ℝ) + 1 := by
    have h_pos : 0 < 1 / (ε / (2 * C)) := by positivity
    linarith
  have hN0_inv_real : (1 : ℝ) / ((N0 : ℝ) + 1) ≤ ε / (2 * C) := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : (1 : ℝ) = (ε / (2 * C)) * (1 / (ε / (2 * C))) := by
      rw [mul_one_div, div_self hε_C_pos.ne']
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ hε_C_pos.le
    linarith
  refine ⟨N0, ?_⟩
  intro m n hm hn
  set vm : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h m with hvm_def
  set vn : SmoothScalar g := smoothApproxSeq (I := I) (M := M) g hu_h n with hvn_def
  set vdiff : SmoothScalar g := smoothScalarSub vm vn with hvdiff_def
  have hvdiff_toFun :
      vdiff.toFun = fun x => vm.toFun x - vn.toFun x :=
    smoothScalarSub_toFun vm vn
  have h_ae_sub :=
    smoothFChartResidual_ae_sub (I := I) (M := M) g α vm vn vdiff hvdiff_toFun
  have h_wkp_eq :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (fun y =>
          smoothFChartResidual
            (I := I) (M := M) g α vm y -
          smoothFChartResidual
            (I := I) (M := M) g α vn y)
        (chartTargetEuclid (I := I) (M := M) α) =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (smoothFChartResidual
          (I := I) (M := M) g α vdiff)
        (chartTargetEuclid (I := I) (M := M) α) := by
    refine DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) (M := M) α) ?_
    exact h_ae_sub.symm
  rw [h_wkp_eq]
  have h_bilinear := hC_bound vdiff
  have h_chartW22_cauchy :
      wkpNormChart (I := I) (M := M) 2 2 vdiff.toFun ≤
        ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) +
          ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) := by
    rw [hvdiff_toFun]
    exact smoothApproxSeq_wkpNormChart_diff_le (I := I) (M := M) g hu_h m n
  have h_step :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 1 2
        (smoothFChartResidual
          (I := I) (M := M) g α vdiff)
        (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal C *
        (ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) +
          ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) := by
    refine h_bilinear.trans ?_
    exact mul_le_mul_of_nonneg_left h_chartW22_cauchy (zero_le)
  refine h_step.trans ?_
  have hN0m : (N0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN0n : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm_inv_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 : ℝ) / ((N0 : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hN1_pos
    linarith
  have hn_inv_le : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N0 : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left zero_le_one hN1_pos
    linarith
  have hm_ofReal_le :
      ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) :=
    ENNReal.ofReal_le_ofReal hm_inv_le
  have hn_ofReal_le :
      ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) ≤
        ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) :=
    ENNReal.ofReal_le_ofReal hn_inv_le
  have hsum_le :
      ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) +
        ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) ≤
      ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) +
        ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) :=
    add_le_add hm_ofReal_le hn_ofReal_le
  have hC_step :
      ENNReal.ofReal C *
        (ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) +
          ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1))) ≤
      ENNReal.ofReal C *
        (ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) +
          ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hsum_le (zero_le)
  refine hC_step.trans ?_
  have hN0_inv_pos : (0 : ℝ) ≤ (1 : ℝ) / ((N0 : ℝ) + 1) := by positivity
  have h_add :
      ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) +
        ENNReal.ofReal ((1 : ℝ) / ((N0 : ℝ) + 1)) =
      ENNReal.ofReal (2 * ((1 : ℝ) / ((N0 : ℝ) + 1))) := by
    rw [show (2 : ℝ) * ((1 : ℝ) / ((N0 : ℝ) + 1)) =
        ((1 : ℝ) / ((N0 : ℝ) + 1)) + ((1 : ℝ) / ((N0 : ℝ) + 1)) by ring,
      ENNReal.ofReal_add hN0_inv_pos hN0_inv_pos]
  rw [h_add]
  have hprod_eq :
      ENNReal.ofReal C * ENNReal.ofReal (2 * ((1 : ℝ) / ((N0 : ℝ) + 1))) =
      ENNReal.ofReal (C * (2 * ((1 : ℝ) / ((N0 : ℝ) + 1)))) := by
    rw [← ENNReal.ofReal_mul hC_pos.le]
  rw [hprod_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_step_real :
      C * (2 * ((1 : ℝ) / ((N0 : ℝ) + 1))) ≤
      C * (2 * (ε / (2 * C))) := by
    apply mul_le_mul_of_nonneg_left _ hC_pos.le
    apply mul_le_mul_of_nonneg_left hN0_inv_real (by norm_num : (0 : ℝ) ≤ 2)
  refine h_step_real.trans ?_
  have h_simp : C * (2 * (ε / (2 * C))) = ε := by
    field_simp
  rw [h_simp]

end SmoothApproxSeqCauchy
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/SmoothApproxSeq/Cauchy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/ResidualMemW1p.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace FChartResidualMemW1p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.FChartResidualDensityIdentification
open DifferentialGeometry.Analysis.Laplacian.SmoothApproxSeqCauchy
open DifferentialGeometry.Analysis.Laplacian.SmoothApproxSeqIdentification

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem fChartResidual_memW1p
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (fChartResidual (I := I) (M := M) g α u_h)
      (chartTargetEuclid (I := I) (M := M) α) :=
  fChartResidual_memW1p_of_cauchy_identification (I := I) (M := M) g α hu_h
    (smoothApproxSeq_smoothFChartResidual_wkpNorm_cauchy
      (I := I) (M := M) g α hu_h)
    (fun F_lim _ h_tendsto =>
      smoothApproxSeq_smoothFChartResidual_limit_eq_fChartResidual
        (I := I) (M := M) g α hu_h F_lim h_tendsto)

end FChartResidualMemW1p
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/FChartResidual/ResidualMemW1p.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/VariationalIdentity.lean ======
section


open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace DifferentiatedVariationalIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Laplacian.FChartResidualMemW1p
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiff_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := by
  have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => fderiv ℝ ψ y) :=
    (contDiff_infty_iff_fderiv.1 hψ).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single l 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).contDiff
  exact h_eval.comp h_fderiv

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasCompactSupport_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ_cs : HasCompactSupport ψ)
    (l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) :=
  hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma tsupport_fderiv_apply_single_subset
    (ψ : EuclN → ℝ) (l : Fin (Module.finrank ℝ E)) :
    tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) ⊆
      tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_apply_single_swap
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (y : EuclN)
    (j l : Fin (Module.finrank ℝ E)) :
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
        (EuclideanSpace.single j 1) =
    (fderiv ℝ
      (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
        (EuclideanSpace.single l 1) := by
  classical
  have h_diff_fderiv : Differentiable ℝ (fderiv ℝ ψ) :=
    ((contDiff_infty_iff_fderiv.1 hψ).2).differentiable (by simp)
  have h_flip_eq : ∀ k : Fin (Module.finrank ℝ E),
      fderiv ℝ
        (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single k 1)) y =
        (fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single k 1) := by
    intro k
    have h_const_diff :
        DifferentiableAt ℝ
          (fun _ : EuclN => (EuclideanSpace.single k (1 : ℝ))) y :=
      differentiableAt_const _
    have h_step :=
      fderiv_clm_apply (𝕜 := ℝ)
        (c := fderiv ℝ ψ) (u := fun _ : EuclN => EuclideanSpace.single k (1 : ℝ))
        (x := y) (h_diff_fderiv y) h_const_diff
    have h_const_fderiv :
        fderiv ℝ (fun _ : EuclN => EuclideanSpace.single k (1 : ℝ)) y = 0 :=
      fderiv_const_apply (EuclideanSpace.single k (1 : ℝ))
    rw [h_step, h_const_fderiv]; simp
  rw [h_flip_eq l, h_flip_eq j]
  have h_symm : IsSymmSndFDerivAt ℝ ψ y := by
    have h_ge : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]; decide
    exact hψ.contDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) h_ge
  change ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single l 1))
        (EuclideanSpace.single j 1) =
      ((fderiv ℝ (fderiv ℝ ψ) y).flip (EuclideanSpace.single j 1))
        (EuclideanSpace.single l 1)
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact h_symm (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)

omit [SigmaCompactSpace M] in
private lemma base_weak_partial_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).weakPartial i) 2
      ((volume : Measure EuclN).restrict K) :=
  (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
    hu_h).weak_partial_locally_memLp i K hK_compact hK_in

omit [SigmaCompactSpace M] in
private lemma base_u_chart_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).uChart) 2
      ((volume : Measure EuclN).restrict K) := by
  set D :=
    chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h
    with hD_def
  have h_weighted := D.u_chart_memLp_weighted
  obtain ⟨c, hc_pos, h_le⟩ :=
    volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
      (g := g) (α := α) hK_compact hK_meas hK_in
  have hc_ne_top : (ENNReal.ofReal c) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h_smul : MemLp D.uChart 2
      (ENNReal.ofReal c •
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) :=
    h_weighted.smul_measure hc_ne_top
  exact h_smul.mono_measure h_le

omit [SigmaCompactSpace M] in
private lemma base_f_chart_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_meas : MeasurableSet K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).fChart) 2
      ((volume : Measure EuclN).restrict K) := by
  set D :=
    chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h
    with hD_def
  have h_weighted := D.f_chart_memLp_weighted
  obtain ⟨c, hc_pos, h_le⟩ :=
    volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
      (g := g) (α := α) hK_compact hK_meas hK_in
  have hc_ne_top : (ENNReal.ofReal c) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h_smul : MemLp D.fChart 2
      (ENNReal.ofReal c •
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) :=
    h_weighted.smul_measure hc_ne_top
  exact h_smul.mono_measure h_le

private lemma weightedInvGram_ibp_per_pair
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E))
    (i j : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      weightedInvGramOnEuclid (I := I) g α i j y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).weakPartial i y *
        (fderiv ℝ
          (fun z => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
          (EuclideanSpace.single j 1)
      ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)).weakPartial i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) with hD_def
  set φ : EuclN → ℝ := weightedInvGramOnEuclid (I := I) g α i j with hφ_def
  have hφ_chart : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω :=
    weightedInvGramOnEuclid_contDiffOn (I := I) g α i j
  set v : EuclN → ℝ := D_base.weakPartial i with hv_def
  have hv_eq : v = ((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) := rfl
  set w : Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun l' => chosenSecondPartialChartPushedU
      (I := I) (M := M) g α u_h i l' with hw_def
  have hw_isWeakPartial : ∀ l' : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) l' (w l') v Ω := by
    intro l'
    rw [hv_eq]
    exact chosenSecondPartialChartPushedU_isWeakPartial_of_chartPushedWeakPartialLp
      (I := I) (M := M) g α hu_h i l'
  have hv_localMemLp : ∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
      MemLp v 2 ((volume : Measure EuclN).restrict K') := fun K' hK' hK'_in =>
    base_weak_partial_locally_memLp (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) i hK' hK'_in
  have hw_localMemLp : ∀ (l' : Fin (Module.finrank ℝ E)) (K' : Set EuclN),
      IsCompact K' → K' ⊆ Ω →
      MemLp (w l') 2 ((volume : Measure EuclN).restrict K') :=
    fun l' K' hK' hK'_in =>
      chosenSecondPartialChartPushedU_locally_memLp
        (I := I) (M := M) g α hu_h i l' hK' hK'_in
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, φExt, hδ_pos, hδ_subset, hφExt_smooth, hφExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M) (φ := φ) α
      hφ_chart hK_compact hK_in
  set ψ_test : EuclN → ℝ := fun y => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
    with hψ_test_def
  have hψ_test_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_test :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth j
  have hψ_test_cs : HasCompactSupport ψ_test :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs j
  have hψ_test_support : tsupport ψ_test ⊆ Ω :=
    (tsupport_fderiv_apply_single_subset ψ j).trans hψ_support
  have h_ibp_ext :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_smul_weak_partial_eq
      (d := Module.finrank ℝ E) (Ω := Ω) hΩ_open
      (φ := φExt) hφExt_smooth (v := v) (w := w)
      hv_localMemLp hw_localMemLp hw_isWeakPartial l
      (ψ := ψ_test) hψ_test_smooth hψ_test_cs hψ_test_support
  have h_fderiv_zero_outside_K_ψ : ∀ x ∉ K, fderiv ℝ ψ x = 0 :=
    fun x hx => by
      have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
      have h_fderiv_eq : fderiv ℝ ψ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [h_compl_open.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [h_fderiv_eq]; simp
  have hK_in_thickening : K ⊆ Metric.cthickening δ K :=
    Metric.self_subset_cthickening _
  have h_fderiv_zero_outside_K_ψ_test : ∀ x ∉ K, fderiv ℝ ψ_test x = 0 :=
    fun x hx => by
      have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
      have h_fderiv_eq : fderiv ℝ ψ_test x =
          fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [h_compl_open.mem_nhds hx] with y hy
        change (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0
        rw [h_fderiv_zero_outside_K_ψ y hy]; simp
      rw [h_fderiv_eq]; simp
  have hLHS_eq :
      ∫ y in Ω, φExt y * v y *
          (fderiv ℝ ψ_test y) (EuclideanSpace.single l 1)
          ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * v y *
          (fderiv ℝ
            (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
      have h_swap :
          (fderiv ℝ ψ_test y) (EuclideanSpace.single l 1) =
          (fderiv ℝ
            (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single j 1) := by
        change (fderiv ℝ (fun z : EuclN =>
            (fderiv ℝ ψ z) (EuclideanSpace.single j 1)) y)
            (EuclideanSpace.single l 1) = _
        exact (fderiv_apply_single_swap (ψ := ψ) hψ_smooth y j l).symm
      rw [h_swap]
    · have h1 : (fderiv ℝ ψ_test y) (EuclideanSpace.single l 1) = 0 := by
        rw [h_fderiv_zero_outside_K_ψ_test y hy_K]; simp
      have h2 :
          (fderiv ℝ
            (fun z : EuclN => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single j 1) = 0 := by
        rw [← fderiv_apply_single_swap (ψ := ψ) hψ_smooth y l j]
        change (fderiv ℝ ψ_test y) (EuclideanSpace.single l 1) = 0
        exact h1
      rw [h1, h2]; ring
  have h_fderiv_φExt_eq_φ_on_K : ∀ y ∈ K, ∀ l' : Fin (Module.finrank ℝ E),
      (fderiv ℝ φExt y) (EuclideanSpace.single l' 1) =
      (fderiv ℝ φ y) (EuclideanSpace.single l' 1) := fun y hy_K _ => by
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]; exact ⟨y, hy_K, by simp [hδ_pos]⟩
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y :=
      Metric.isOpen_thickening.mem_nhds hy_thick_open
    have h_eq_neighborhood : φExt =ᶠ[𝓝 y] φ := by
      filter_upwards [h_neighborhood] with z hz
      exact hφExt_eq z (Metric.thickening_subset_cthickening _ _ hz)
    rw [Filter.EventuallyEq.fderiv_eq h_eq_neighborhood]
  have h_fderiv_φ_eq_φ_deriv : ∀ y : EuclN,
      (fderiv ℝ φ y) (EuclideanSpace.single l 1) =
      weightedInvGramDerivOnEuclid (I := I) g α i j l y := fun _ => rfl
  have hψ_j_zero_outside_K : ∀ y, y ∉ K →
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0 :=
    fun y hy => by rw [h_fderiv_zero_outside_K_ψ y hy]; simp
  have hψ_test_zero_outside_K : ∀ y, y ∉ K → ψ_test y = 0 := fun y hy => by
    change (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0
    exact hψ_j_zero_outside_K y hy
  have hLeibniz1_eq :
      ∫ y in Ω, (fderiv ℝ φExt y) (EuclideanSpace.single l 1) * v y * ψ_test y
        ∂(volume : Measure EuclN) =
      ∫ y in Ω,
        weightedInvGramDerivOnEuclid (I := I) g α i j l y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_φExt_eq_φ_on_K y hy_K l, h_fderiv_φ_eq_φ_deriv y]
    · rw [hψ_test_zero_outside_K y hy_K, hψ_j_zero_outside_K y hy_K]; ring
  have hLeibniz2_eq :
      ∫ y in Ω, φExt y * w l y * ψ_test y ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * w l y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
    · rw [hψ_test_zero_outside_K y hy_K, hψ_j_zero_outside_K y hy_K]; ring
  rw [hLHS_eq] at h_ibp_ext
  rw [hLeibniz1_eq, hLeibniz2_eq] at h_ibp_ext
  exact h_ibp_ext

private lemma weightedInvGram_ibp_double_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).weakPartial i y *
            (fderiv ℝ
              (fun z => (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
              (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramDerivOnEuclid (I := I) g α i j l y *
                (chartBilinearH1ComplDataOfLaplacianDomain
                  (I := I) (M := M) g α
                  (laplacianDomainPow_succ_subset_laplacianDomain
                    (I := I) (M := M) g 1 hu_h)).weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                chosenSecondPartialChartPushedU
                  (I := I) (M := M) g α u_h i l y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) with hD_def
  set A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j => weightedInvGramOnEuclid (I := I) g α i j with hA_def
  set dA : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ :=
    fun i j => weightedInvGramDerivOnEuclid (I := I) g α i j l with hdA_def
  set v : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i =>
    D_base.weakPartial i with hv_def
  set w : Fin (Module.finrank ℝ E) → EuclN → ℝ := fun i =>
    chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l with hw_def
  set ψl : EuclN → ℝ := fun y =>
    (fderiv ℝ ψ y) (EuclideanSpace.single l 1) with hψl_def
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hvolK_finite : (volume : Measure EuclN) K < (⊤ : ℝ≥0∞) :=
    hK_compact.measure_lt_top
  have hvolK_finite' : (volume.restrict K : Measure EuclN) Set.univ < (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hvolK_finite
  have : IsFiniteMeasure ((volume : Measure EuclN).restrict K) := ⟨hvolK_finite'⟩
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hψl_smooth : ContDiff ℝ (⊤ : ℕ∞) ψl :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
  have hψl_cs : HasCompactSupport ψl :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs l
  have hψl_support : tsupport ψl ⊆ Ω :=
    (tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
  have hψ_fderiv_j_cont : ∀ j : Fin (Module.finrank ℝ E),
      Continuous (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    fun j => (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψl_fderiv_j_cont : ∀ j : Fin (Module.finrank ℝ E),
      Continuous (fun y : EuclN => (fderiv ℝ ψl y) (EuclideanSpace.single j 1)) :=
    fun j => (hψl_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have h_fderiv_zero_outside_K_ψ : ∀ z ∉ K, fderiv ℝ ψ z = 0 :=
    fun z hz => by
      have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
      have h_fderiv_eq : fderiv ℝ ψ z = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) z := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [h_compl_open.mem_nhds hz] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      rw [h_fderiv_eq]; simp
  have h_fderiv_zero_outside_K_ψl : ∀ x ∉ K, fderiv ℝ ψl x = 0 :=
    fun x hx => by
      have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
      have h_fderiv_eq : fderiv ℝ ψl x =
          fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [h_compl_open.mem_nhds hx] with y hy
        change (fderiv ℝ ψ y) (EuclideanSpace.single l 1) = 0
        rw [h_fderiv_zero_outside_K_ψ y hy]; simp
      rw [h_fderiv_eq]; simp
  have h_A_cont_on : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (A i j) Ω := fun i j =>
    (weightedInvGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have h_dA_cont_on : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (dA i j) Ω := fun i j =>
    weightedInvGramDerivOnEuclid_continuousOn (I := I) g α i j l
  have hv_localMemLp : ∀ i : Fin (Module.finrank ℝ E),
      MemLp (v i) 2 ((volume : Measure EuclN).restrict K) := fun i =>
    base_weak_partial_locally_memLp (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) i hK_compact hK_in
  have hw_localMemLp : ∀ i : Fin (Module.finrank ℝ E),
      MemLp (w i) 2 ((volume : Measure EuclN).restrict K) := fun i =>
    chosenSecondPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α hu_h i l hK_compact hK_in
  have hv_int_K : ∀ i, IntegrableOn (v i) K (volume : Measure EuclN) :=
    fun i => (hv_localMemLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hw_int_K : ∀ i, IntegrableOn (w i) K (volume : Measure EuclN) :=
    fun i => (hw_localMemLp i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have integrable_mul_compact :
      ∀ {u h₁ : EuclN → ℝ}, IntegrableOn u K (volume : Measure EuclN) →
        Continuous h₁ → tsupport h₁ ⊆ K →
        Integrable (fun y => u y * h₁ y)
          ((volume : Measure EuclN).restrict Ω) := by
    intro u h₁ hu_int hh₁_cont hh₁_support
    have hh₁_contOn : ContinuousOn h₁ K := hh₁_cont.continuousOn
    have step_K : IntegrableOn (fun y => u y * h₁ y) K (volume : Measure EuclN) :=
      hu_int.mul_continuousOn hh₁_contOn hK_compact
    have h_vanish : ∀ y, y ∉ K → u y * h₁ y = 0 := by
      intro y hy
      have : h₁ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy_support => hy (hh₁_support hy_support))
      simp [this]
    have h_eq_ind :
        (fun y => u y * h₁ y) = K.indicator (fun y => u y * h₁ y) := by
      funext y
      by_cases hy : y ∈ K
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy, h_vanish y hy]
    have ind_int : Integrable (K.indicator (fun y => u y * h₁ y))
        (volume : Measure EuclN) :=
      (integrable_indicator_iff hK_meas).mpr step_K
    have full_int : Integrable (fun y => u y * h₁ y) (volume : Measure EuclN) := by
      rw [h_eq_ind]; exact ind_int
    exact full_int.restrict
  have integrable_triple :
      ∀ {a : EuclN → ℝ} (ha_cont_on : ContinuousOn a Ω)
        {u : EuclN → ℝ} (hu_int : IntegrableOn u K (volume : Measure EuclN))
        {ζ : EuclN → ℝ}
        (hζ_fderiv_zero : ∀ x ∉ K, fderiv ℝ ζ x = 0)
        (hζ_fderiv_cont : ∀ j' : Fin (Module.finrank ℝ E),
          Continuous (fun y : EuclN => (fderiv ℝ ζ y) (EuclideanSpace.single j' 1)))
        (j : Fin (Module.finrank ℝ E)),
        Integrable (fun y => a y * u y *
          (fderiv ℝ ζ y) (EuclideanSpace.single j 1))
          ((volume : Measure EuclN).restrict Ω) := by
    intro a ha_cont_on u hu_int ζ hζ_fderiv_zero hζ_fderiv_cont j
    set h₁ : EuclN → ℝ := fun y => a y * (fderiv ℝ ζ y) (EuclideanSpace.single j 1)
    have hh₁_support : tsupport h₁ ⊆ K := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport ψ)
      by_contra hy_notin
      have hζy : (fderiv ℝ ζ y) (EuclideanSpace.single j 1) = 0 := by
        rw [hζ_fderiv_zero y hy_notin]; simp
      exact hy (by change a y * _ = 0; rw [hζy, mul_zero])
    have h_h₁_cont : Continuous h₁ := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ K
      · have h_a_cont_at : ContinuousAt a y :=
          (ha_cont_on.continuousAt (hΩ_open.mem_nhds (hK_in hy)))
        exact h_a_cont_at.mul (hζ_fderiv_cont j).continuousAt
      · have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
        have h_eq_zero : ∀ᶠ z in 𝓝 y, h₁ z = 0 := by
          filter_upwards [h_compl_open.mem_nhds hy] with z hz
          have hζz : (fderiv ℝ ζ z) (EuclideanSpace.single j 1) = 0 := by
            rw [hζ_fderiv_zero z hz]; simp
          change a z * (fderiv ℝ ζ z) (EuclideanSpace.single j 1) = 0
          rw [hζz, mul_zero]
        rw [continuousAt_congr h_eq_zero]; exact continuousAt_const
    have h_int := integrable_mul_compact (u := u) (h₁ := h₁) hu_int h_h₁_cont hh₁_support
    have h_eq : (fun y => u y * h₁ y) =
        (fun y => a y * u y * (fderiv ℝ ζ y) (EuclideanSpace.single j 1)) := by
      funext y
      change u y * (a y * (fderiv ℝ ζ y) (EuclideanSpace.single j 1)) =
        a y * u y * (fderiv ℝ ζ y) (EuclideanSpace.single j 1)
      ring
    rw [← h_eq]; exact h_int
  have h_int_LHS_pair : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y => A i j y * v i y *
        (fderiv ℝ ψl y) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple (h_A_cont_on i j) (hv_int_K i)
      h_fderiv_zero_outside_K_ψl hψl_fderiv_j_cont j
  have h_int_RHS1_pair : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y => dA i j y * v i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple (h_dA_cont_on i j) (hv_int_K i)
      h_fderiv_zero_outside_K_ψ hψ_fderiv_j_cont j
  have h_int_RHS2_pair : ∀ i j : Fin (Module.finrank ℝ E),
      Integrable (fun y => A i j y * w i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ((volume : Measure EuclN).restrict Ω) := fun i j =>
    integrable_triple (h_A_cont_on i j) (hw_int_K i)
      h_fderiv_zero_outside_K_ψ hψ_fderiv_j_cont j
  have sum_swap :
      ∀ {F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → EuclN → ℝ},
        (∀ i j, Integrable (F i j) ((volume : Measure EuclN).restrict Ω)) →
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E), F i j y)
          ∂(volume : Measure EuclN)
        = ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ∫ y in Ω, F i j y ∂(volume : Measure EuclN) := by
    intro F hF_int
    rw [integral_finsetSum _ (fun i _ =>
      (integrable_finsetSum _ (fun j _ => hF_int i j)))]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [integral_finsetSum _ (fun j _ => hF_int i j)]
  have hLHS_sum_swap := sum_swap (F := fun i j y => A i j y * v i y *
    (fderiv ℝ ψl y) (EuclideanSpace.single j 1)) h_int_LHS_pair
  have hRHS1_sum_swap := sum_swap (F := fun i j y => dA i j y * v i y *
    (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) h_int_RHS1_pair
  have hRHS2_sum_swap := sum_swap (F := fun i j y => A i j y * w i y *
    (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) h_int_RHS2_pair
  have h_pair : ∀ (i j : Fin (Module.finrank ℝ E)),
      ∫ y in Ω, A i j y * v i y *
        (fderiv ℝ ψl y) (EuclideanSpace.single j 1)
        ∂(volume : Measure EuclN) =
      -((∫ y in Ω, dA i j y * v i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
          ∂(volume : Measure EuclN))
        + (∫ y in Ω, A i j y * w i y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN))) := by
    intro i j
    exact weightedInvGram_ibp_per_pair (I := I) (M := M) g α hu_h l i j
      hψ_smooth hψ_cs hψ_support
  rw [hLHS_sum_swap, hRHS1_sum_swap, hRHS2_sum_swap]
  have hLHS_neg :
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∫ y in Ω, A i j y * v i y *
            (fderiv ℝ ψl y) (EuclideanSpace.single j 1)
            ∂(volume : Measure EuclN) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (-((∫ y in Ω, dA i j y * v i y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
              ∂(volume : Measure EuclN))
            + (∫ y in Ω, A i j y * w i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1)
                ∂(volume : Measure EuclN)))) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    exact h_pair i j
  set X : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => ∫ y in Ω, dA i j y * v i y *
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1) ∂(volume : Measure EuclN)
  set Y : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => ∫ y in Ω, A i j y * w i y *
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1) ∂(volume : Measure EuclN)
  have h_distribute :
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (-((X i j) + (Y i j))) =
      -((∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), X i j)
        + (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), Y i j)) := by
    have h_inner : ∀ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), (-((X i j) + (Y i j))) =
        -((∑ j : Fin (Module.finrank ℝ E), X i j)
          + (∑ j : Fin (Module.finrank ℝ E), Y i j)) := by
      intro i
      simp_rw [neg_add]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl (fun i _ => h_inner i)]
    have h_outer : ∀ i : Fin (Module.finrank ℝ E),
        -((∑ j : Fin (Module.finrank ℝ E), X i j)
          + (∑ j : Fin (Module.finrank ℝ E), Y i j)) =
        (-(∑ j : Fin (Module.finrank ℝ E), X i j))
          + (-(∑ j : Fin (Module.finrank ℝ E), Y i j)) := by
      intro i; rw [neg_add]
    rw [Finset.sum_congr rfl (fun i _ => h_outer i)]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_neg_distrib (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
      (f := fun i => ∑ j, X i j)]
    rw [Finset.sum_neg_distrib (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
      (f := fun i => ∑ j, Y i j)]
    rw [← neg_add]
  rw [hLHS_neg]
  exact h_distribute

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma density_coef_ibp
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {v : EuclN → ℝ}
    {w : Fin (Module.finrank ℝ E) → EuclN → ℝ}
    (hw_isWeakPartial : ∀ l' : Fin (Module.finrank ℝ E),
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) l' (w l') v
        (chartTargetEuclid (I := I) (M := M) α))
    (hv_localMemLp : ∀ K' : Set EuclN, IsCompact K' →
      K' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemLp v 2 ((volume : Measure EuclN).restrict K'))
    (hw_localMemLp : ∀ (l' : Fin (Module.finrank ℝ E)) (K' : Set EuclN),
      IsCompact K' → K' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemLp (w l') 2 ((volume : Measure EuclN).restrict K'))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y * v y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α l y * v y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y * w l y * ψ y
          ∂(volume : Measure EuclN))) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  set φ : EuclN → ℝ := densityOnEuclid (I := I) g α with hφ_def
  have hφ_chart : ContDiffOn ℝ (⊤ : ℕ∞) φ Ω :=
    densityOnEuclid_contDiffOn (I := I) g α
  set K : Set EuclN := tsupport ψ with hK_def
  have hK_compact : IsCompact K := hψ_cs
  have hK_in : K ⊆ Ω := hψ_support
  obtain ⟨δ, φExt, hδ_pos, hδ_subset, hφExt_smooth, hφExt_eq⟩ :=
    exists_smooth_global_extension (I := I) (M := M) (φ := φ) α
      hφ_chart hK_compact hK_in
  have h_ibp_ext :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_smul_weak_partial_eq
      (d := Module.finrank ℝ E) (Ω := Ω) hΩ_open
      (φ := φExt) hφExt_smooth (v := v) (w := w)
      hv_localMemLp hw_localMemLp hw_isWeakPartial l
      (ψ := ψ) hψ_smooth hψ_cs hψ_support
  have hK_in_thickening : K ⊆ Metric.cthickening δ K :=
    Metric.self_subset_cthickening _
  have h_fderiv_zero_outside_K : ∀ x ∉ K, fderiv ℝ ψ x = 0 :=
    fun x hx => by
      have h_compl_open : IsOpen (Kᶜ) := (isClosed_tsupport _).isOpen_compl
      have h_fderiv_eq : fderiv ℝ ψ x = fderiv ℝ (fun _ : EuclN => (0 : ℝ)) x := by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [h_compl_open.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      rw [h_fderiv_eq]; simp
  have hLHS_eq :
      ∫ y in Ω, φExt y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * v y *
          (fderiv ℝ ψ y) (EuclideanSpace.single l 1) ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
    · have : (fderiv ℝ ψ y) (EuclideanSpace.single l 1) = 0 := by
        rw [h_fderiv_zero_outside_K y hy_K]; simp
      rw [this]; simp
  have h_fderiv_φExt_eq_φ_on_K : ∀ y ∈ K,
      (fderiv ℝ φExt y) (EuclideanSpace.single l 1) =
      (fderiv ℝ φ y) (EuclideanSpace.single l 1) := fun y hy_K => by
    have hy_thick_open : y ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]; exact ⟨y, hy_K, by simp [hδ_pos]⟩
    have h_neighborhood : Metric.thickening δ K ∈ 𝓝 y :=
      Metric.isOpen_thickening.mem_nhds hy_thick_open
    have h_eq_neighborhood : φExt =ᶠ[𝓝 y] φ := by
      filter_upwards [h_neighborhood] with z hz
      exact hφExt_eq z (Metric.thickening_subset_cthickening _ _ hz)
    rw [Filter.EventuallyEq.fderiv_eq h_eq_neighborhood]
  have h_fderiv_φ_eq_φ_deriv : ∀ y : EuclN,
      (fderiv ℝ φ y) (EuclideanSpace.single l 1) =
      densityDerivOnEuclid (I := I) g α l y := fun _ => rfl
  have hLeibniz1_eq :
      ∫ y in Ω, (fderiv ℝ φExt y) (EuclideanSpace.single l 1) * v y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, densityDerivOnEuclid (I := I) g α l y * v y * ψ y
        ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [h_fderiv_φExt_eq_φ_on_K y hy_K, h_fderiv_φ_eq_φ_deriv y]
    · rw [image_eq_zero_of_notMem_tsupport hy_K]; ring
  have hLeibniz2_eq :
      ∫ y in Ω, φExt y * w l y * ψ y ∂(volume : Measure EuclN) =
      ∫ y in Ω, φ y * w l y * ψ y ∂(volume : Measure EuclN) := by
    refine setIntegral_congr_fun hΩ_meas (fun y _ => ?_)
    by_cases hy_K : y ∈ K
    · rw [hφExt_eq y (hK_in_thickening hy_K)]
    · rw [image_eq_zero_of_notMem_tsupport hy_K]; ring
  rw [hLHS_eq] at h_ibp_ext
  rw [hLeibniz1_eq, hLeibniz2_eq] at h_ibp_ext
  exact h_ibp_ext

omit [SigmaCompactSpace M] in
private lemma density_u_chart_ibp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).uChart y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α l y *
          (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)).uChart y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
          (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)).weakPartial l y * ψ y
          ∂(volume : Measure EuclN))) := by
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) with hD_def
  refine density_coef_ibp (I := I) (M := M) g α l (v := D_base.uChart)
    (w := fun l' => D_base.weakPartial l')
    (fun l' => D_base.weak_partial_isWeakPartial l') ?_ ?_
    hψ_smooth hψ_cs hψ_support
  · intro K' hK'_compact hK'_in
    exact base_u_chart_locally_memLp (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) hK'_compact hK'_compact.isClosed.measurableSet hK'_in
  · intro l' K' hK'_compact hK'_in
    exact base_weak_partial_locally_memLp (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) l' hK'_compact hK'_in

private lemma density_f_chart_ibp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart y *
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
      ∂(volume : Measure EuclN))
    = -((∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityDerivOnEuclid (I := I) g α l y *
          (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h)).fChart y * ψ y
          ∂(volume : Measure EuclN))
      + (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y
          ∂(volume : Measure EuclN))) := by
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) with hD_def
  have h_base_f_chart_memW1p :=
    base_f_chart_memW1p_from_residual_memW1p (I := I) (M := M) g α hu_h
      (fChartResidual_memW1p (I := I) (M := M) g α hu_h)
  refine density_coef_ibp (I := I) (M := M) g α l (v := D_base.fChart)
    (w := fun l' => chosenFChartDeriv (I := I) (M := M) g α hu_h l')
    (fun l' => chosenFChartDeriv_isWeakPartial (I := I) (M := M) g α hu_h l'
      h_base_f_chart_memW1p) ?_ ?_ hψ_smooth hψ_cs hψ_support
  · intro K' hK'_compact hK'_in
    exact base_f_chart_locally_memLp (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) hK'_compact hK'_compact.isClosed.measurableSet hK'_in
  · intro l' K' hK'_compact hK'_in
    have h_global :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_base_f_chart_memW1p l'
    change MemLp
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l' D_base.fChart Ω) 2 (volume.restrict K')
    have h_K'_meas : MeasurableSet K' := hK'_compact.isClosed.measurableSet
    have h_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
        (volume : Measure EuclN).restrict K' := by
      rw [Measure.restrict_restrict h_K'_meas]
      congr 1
      exact Set.inter_eq_self_of_subset_left hK'_in
    rw [← h_eq]
    exact h_global.restrict K'

theorem differentiated_variational_identity_holds
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (direction : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenSecondPartialChartPushedU
              (I := I) (M := M) g α u_h i direction y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).weakPartial direction y * ψ y
      ∂(volume : Measure EuclN)) =
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        chosenFChartDeriv (I := I) (M := M) g α hu_h direction y * ψ y
      ∂(volume : Measure EuclN)) -
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j direction y *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (laplacianDomainPow_succ_subset_laplacianDomain
                (I := I) (M := M) g 1 hu_h)).weakPartial i y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) -
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityDerivOnEuclid (I := I) g α direction y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).uChart y * ψ y
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityDerivOnEuclid (I := I) g α direction y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).fChart y * ψ y
      ∂(volume : Measure EuclN)) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set l : Fin (Module.finrank ℝ E) := direction with hl_def
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) with hD_def
  set ψl : EuclN → ℝ := fun y =>
    (fderiv ℝ ψ y) (EuclideanSpace.single l 1) with hψl_def
  have hψl_smooth : ContDiff ℝ (⊤ : ℕ∞) ψl :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
  have hψl_cs : HasCompactSupport ψl :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs l
  have hψl_support : tsupport ψl ⊆ Ω :=
    (tsupport_fderiv_apply_single_subset ψ l).trans hψ_support
  have h_base_id := D_base.variational_identity ψl hψl_smooth hψl_cs hψl_support
  have hT1 := weightedInvGram_ibp_double_sum (I := I) (M := M) g α hu_h l
    hψ_smooth hψ_cs hψ_support
  have hT2 := density_u_chart_ibp (I := I) (M := M) g α hu_h l
    hψ_smooth hψ_cs hψ_support
  have hT3 := density_f_chart_ibp (I := I) (M := M) g α hu_h l
    hψ_smooth hψ_cs hψ_support
  set T1 : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          D_base.weakPartial i y *
          (fderiv ℝ ψl y) (EuclideanSpace.single j 1))
    ∂(volume : Measure EuclN) with hT1_def
  set T2 : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y * D_base.uChart y * ψl y
    ∂(volume : Measure EuclN) with hT2_def
  set T3 : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y * D_base.fChart y * ψl y
    ∂(volume : Measure EuclN) with hT3_def
  have h_base_TS : T1 + T2 = T3 := h_base_id
  set A1_principal : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          chosenSecondPartialChartPushedU
            (I := I) (M := M) g α u_h i l y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
    ∂(volume : Measure EuclN) with hA1_principal_def
  set A1_cross : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          D_base.weakPartial i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
    ∂(volume : Measure EuclN) with hA1_cross_def
  set A2_principal : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y * D_base.weakPartial l y * ψ y
    ∂(volume : Measure EuclN) with hA2_principal_def
  set A2_cross : ℝ := ∫ y in Ω,
    densityDerivOnEuclid (I := I) g α l y * D_base.uChart y * ψ y
    ∂(volume : Measure EuclN) with hA2_cross_def
  set B_principal : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y *
      chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y
    ∂(volume : Measure EuclN) with hB_principal_def
  set B_cross : ℝ := ∫ y in Ω,
    densityDerivOnEuclid (I := I) g α l y * D_base.fChart y * ψ y
    ∂(volume : Measure EuclN) with hB_cross_def
  have hT1' : T1 = -(A1_cross + A1_principal) := hT1
  have hT2' : T2 = -(A2_cross + A2_principal) := hT2
  have hT3' : T3 = -(B_cross + B_principal) := hT3
  have h_combined : A1_principal + A2_principal =
      B_principal - A1_cross - A2_cross + B_cross := by
    have : T1 + T2 = T3 := h_base_TS
    rw [hT1', hT2', hT3'] at this
    linarith
  exact h_combined

end DifferentiatedVariationalIdentity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/VariationalIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedData.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace DerivedChartBilinearH1ComplData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.DiffChartEffectiveSource
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiff_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) := by
  have h_fderiv : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => fderiv ℝ ψ y) :=
    (contDiff_infty_iff_fderiv.1 hψ).2
  have h_eval : ContDiff ℝ (⊤ : ℕ∞)
      (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single l 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).contDiff
  exact h_eval.comp h_fderiv

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasCompactSupport_fderiv_apply_single
    {ψ : EuclN → ℝ} (hψ_cs : HasCompactSupport ψ)
    (l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) :=
  hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma tsupport_fderiv_apply_single_subset_ψ
    (ψ : EuclN → ℝ) (l : Fin (Module.finrank ℝ E)) :
    tsupport (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) ⊆
      tsupport ψ :=
  tsupport_fderiv_apply_subset (𝕜 := ℝ) (EuclideanSpace.single l 1)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma mixed_smooth_classical_partial_swap
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (i l : Fin (Module.finrank ℝ E)) (x : EuclN) :
    (fderiv ℝ (fun y : EuclN =>
        (fderiv ℝ ψ y) (EuclideanSpace.single l 1)) x)
        (EuclideanSpace.single i 1) =
      (fderiv ℝ (fun y : EuclN =>
        (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) x)
        (EuclideanSpace.single l 1) := by
  classical
  set f' : EuclN → (EuclN →L[ℝ] ℝ) := fderiv ℝ ψ with hf'_def
  set f'' : EuclN →L[ℝ] (EuclN →L[ℝ] ℝ) := fderiv ℝ f' x with hf''_def
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hf'_diff : Differentiable ℝ f' :=
    (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have h_hasFDerivAt_ψ : ∀ y : EuclN, HasFDerivAt ψ (f' y) y :=
    fun y => (hψ_diff y).hasFDerivAt
  have h_hasFDerivAt_f' : HasFDerivAt f' f'' x := (hf'_diff x).hasFDerivAt
  have h_symm := second_derivative_symmetric (𝕜 := ℝ) (f' := f')
    h_hasFDerivAt_ψ h_hasFDerivAt_f' (EuclideanSpace.single i 1)
    (EuclideanSpace.single l 1)
  have h_apply_e_l : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt
  have h_apply_e_i : HasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      (f' x) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
  have h_lhs_HasFDerivAt :
      HasFDerivAt (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single l 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single l (1 : ℝ))).comp f'') x :=
    h_apply_e_l.comp x h_hasFDerivAt_f'
  have h_rhs_HasFDerivAt :
      HasFDerivAt (fun y : EuclN => (fderiv ℝ ψ y) (EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i (1 : ℝ))).comp f'') x :=
    h_apply_e_i.comp x h_hasFDerivAt_f'
  rw [h_lhs_HasFDerivAt.fderiv, h_rhs_HasFDerivAt.fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ)))
        (f'' (EuclideanSpace.single i 1)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
        (f'' (EuclideanSpace.single l 1))
  simp only [ContinuousLinearMap.apply_apply]
  exact h_symm

private lemma integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * ψ y
        ∂(volume : Measure EuclN) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single i 1)
        ∂(volume : Measure EuclN) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set ψl : EuclN → ℝ := fun y =>
    (fderiv ℝ ψ y) (EuclideanSpace.single l 1) with hψl_def
  have hψl_smooth : ContDiff ℝ (⊤ : ℕ∞) ψl :=
    contDiff_fderiv_apply_single (ψ := ψ) hψ_smooth l
  have hψl_cs : HasCompactSupport ψl :=
    hasCompactSupport_fderiv_apply_single (ψ := ψ) hψ_cs l
  have hψl_support : tsupport ψl ⊆ Ω :=
    (tsupport_fderiv_apply_single_subset_ψ ψ l).trans hψ_support
  set uChart : EuclN → ℝ := chartPushed (I := I) (M := M)
    (chartAtlasPOU I M) α
    ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) with hu_chart_def
  have h_u_chart_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 uChart Ω :=
    (laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h).memW1p
  set g_i : EuclN → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
      (d := Module.finrank ℝ E) 2 i uChart Ω with hg_i_def
  have h_g_i_isWeakPartial :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i g_i uChart Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_u_chart_memW1p i
  have h_second_eq :
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 l g_i Ω := by
    unfold chosenSecondPartialChartPushedU; rfl
  have h_g_i_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 g_i Ω := by
    have h_step := (laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h).chosenWeakPartial_mem i
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h_step
    exact h_step
  have h_second_isWeakPartial :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) l
        (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l) g_i Ω := by
    rw [h_second_eq]
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_g_i_memW1p l
  have h_ibp_outer := h_second_isWeakPartial ψ hψ_smooth hψ_cs hψ_support
  have h_ibp_inner := h_g_i_isWeakPartial ψl hψl_smooth hψl_cs hψl_support
  have hA_eq : ∫ y in Ω, g_i y * (fderiv ℝ ψ y) (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN) =
      ∫ y in Ω, g_i y * ψl y ∂(volume : Measure EuclN) := rfl
  linarith [h_ibp_outer, h_ibp_inner, hA_eq]

omit [NeZero (Module.finrank ℝ E)] in
private lemma integral_chartPushed_mixed_partial_swap
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single l 1)) y)
            (EuclideanSpace.single i 1)
        ∂(volume : Measure EuclN) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        (chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) y *
          (fderiv ℝ (fun z : EuclN =>
              (fderiv ℝ ψ z) (EuclideanSpace.single i 1)) y)
            (EuclideanSpace.single l 1)
        ∂(volume : Measure EuclN) := by
  classical
  refine setIntegral_congr_fun
    ((chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet)
    (fun y _hy => ?_)
  rw [mixed_smooth_classical_partial_swap (ψ := ψ) hψ_smooth i l y]

private lemma integral_chosenSecondPartial_mul_swap
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E))
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * ψ y
        ∂(volume : Measure EuclN) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * ψ y
        ∂(volume : Measure EuclN) := by
  classical
  rw [integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
      (I := I) (M := M) g α hu_h i l hψ_smooth hψ_cs hψ_support]
  rw [integral_chartPushed_mixed_partial_swap (I := I) (M := M) g α u_h i l hψ_smooth]
  rw [← integral_chosenSecondPartial_mul_eq_integral_chartPushed_mixed
      (I := I) (M := M) g α hu_h l i hψ_smooth hψ_cs hψ_support]

private lemma chosenSecondPartialChartPushedU_locallyIntegrableOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E)) :
    LocallyIntegrableOn
      (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      (chartTargetEuclid (I := I) (M := M) α)
      (volume : Measure EuclN) := by
  classical
  intro x hx_in
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hΩ_open x hx_in
  set B : Set EuclN := Metric.closedBall x (r / 2) with hB_def
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_subset : B ⊆ chartTargetEuclid (I := I) (M := M) α := by
    intro y hy
    apply hr_subset
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith [hy, hr_pos]
  have h_memLp : MemLp (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      2 ((volume : Measure EuclN).restrict B) :=
    chosenSecondPartialChartPushedU_locally_memLp
      (I := I) (M := M) g α hu_h i l hB_compact hB_subset
  have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
  have hB_isFin : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hB_finite
  have h_int : IntegrableOn (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
      B (volume : Measure EuclN) :=
    h_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨B, ?_, h_int⟩
  refine Filter.mem_inf_of_left ?_
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < r / 2))
  exact Metric.ball_subset_closedBall

theorem chosenSecondPartialChartPushedU_swap_ae
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i l : Fin (Module.finrank ℝ E)) :
    chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set d : EuclN → ℝ := fun y =>
    chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y -
    chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y with hd_def
  have h_first_li : LocallyIntegrableOn
      (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l) Ω
      (volume : Measure EuclN) :=
    chosenSecondPartialChartPushedU_locallyIntegrableOn (I := I) (M := M) g α hu_h i l
  have h_second_li : LocallyIntegrableOn
      (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i) Ω
      (volume : Measure EuclN) :=
    chosenSecondPartialChartPushedU_locallyIntegrableOn (I := I) (M := M) g α hu_h l i
  have h_d_li : LocallyIntegrableOn d Ω (volume : Measure EuclN) := by
    intro x hx
    obtain ⟨t₁, ht₁_nhd, ht₁_int⟩ := h_first_li x hx
    obtain ⟨t₂, ht₂_nhd, ht₂_int⟩ := h_second_li x hx
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁_nhd ht₂_nhd, ?_⟩
    have h_sub₁ : t₁ ∩ t₂ ⊆ t₁ := Set.inter_subset_left
    have h_sub₂ : t₁ ∩ t₂ ⊆ t₂ := Set.inter_subset_right
    have h1 : IntegrableOn (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l)
        (t₁ ∩ t₂) (volume : Measure EuclN) :=
      ht₁_int.mono_set h_sub₁
    have h2 : IntegrableOn (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i)
        (t₁ ∩ t₂) (volume : Measure EuclN) :=
      ht₂_int.mono_set h_sub₂
    exact h1.sub h2
  have h_zero : ∀ (ψ : EuclN → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → ∫ y, ψ y • d y ∂(volume : Measure EuclN) = 0 := by
    intro ψ hψ_smooth hψ_cs hψ_support
    have h_vanish_off_Ω : ∀ y, y ∉ Ω → ψ y • d y = 0 := by
      intro y hy
      have : ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy_t => hy (hψ_support hy_t))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_vanish_off_Ω]
    have h_smul_eq : ∀ y : EuclN, ψ y • d y = d y * ψ y := by
      intro y; simp [smul_eq_mul, mul_comm]
    simp_rw [h_smul_eq]
    have h_d_mul : ∀ y : EuclN, d y * ψ y =
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * ψ y -
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * ψ y := by
      intro y; simp [hd_def]; ring
    simp_rw [h_d_mul]
    have h_K : tsupport ψ ⊆ Ω := hψ_support
    have hK_compact : IsCompact (tsupport ψ) := hψ_cs
    have hK_meas : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
    have hK_finite : (volume : Measure EuclN) (tsupport ψ) < ⊤ := hK_compact.measure_lt_top
    have hK_isFin : IsFiniteMeasure ((volume : Measure EuclN).restrict (tsupport ψ)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hK_finite
    have int_factor : ∀ (j : Fin (Module.finrank ℝ E)),
        IntegrableOn (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
          Ω (volume : Measure EuclN) := by
      intro j
      have h_memLp_K : MemLp (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j)
          2 ((volume : Measure EuclN).restrict (tsupport ψ)) :=
        chosenSecondPartialChartPushedU_locally_memLp (I := I) (M := M) g α hu_h i j
          hK_compact h_K
      have h_int_K : IntegrableOn (chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h i j) (tsupport ψ) (volume : Measure EuclN) :=
        h_memLp_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_mul_K : IntegrableOn (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
          (tsupport ψ) (volume : Measure EuclN) :=
        h_int_K.mul_continuousOn hψ_smooth.continuous.continuousOn hK_compact
      have h_vanish_off_K : ∀ y, y ∉ tsupport ψ →
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y = 0 := by
        intro y hy
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [this]
      have h_eq_ind : (fun y => chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h i j y * ψ y) =
          (tsupport ψ).indicator (fun y => chosenSecondPartialChartPushedU
            (I := I) (M := M) g α u_h i j y * ψ y) := by
        funext y
        by_cases hy : y ∈ tsupport ψ
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, h_vanish_off_K y hy]
      have h_ind_int : Integrable ((tsupport ψ).indicator (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y))
          (volume : Measure EuclN) :=
        (integrable_indicator_iff hK_meas).mpr h_mul_K
      have h_full_int : Integrable (fun y => chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h i j y * ψ y) (volume : Measure EuclN) := by
        rw [h_eq_ind]; exact h_ind_int
      exact h_full_int.restrict
    have int_factor' : ∀ (j : Fin (Module.finrank ℝ E)),
        IntegrableOn (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h j i y * ψ y)
          Ω (volume : Measure EuclN) := by
      intro j
      have h_memLp_K : MemLp (chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h j i)
          2 ((volume : Measure EuclN).restrict (tsupport ψ)) :=
        chosenSecondPartialChartPushedU_locally_memLp (I := I) (M := M) g α hu_h j i
          hK_compact h_K
      have h_int_K : IntegrableOn (chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h j i) (tsupport ψ) (volume : Measure EuclN) :=
        h_memLp_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h_mul_K : IntegrableOn (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h j i y * ψ y)
          (tsupport ψ) (volume : Measure EuclN) :=
        h_int_K.mul_continuousOn hψ_smooth.continuous.continuousOn hK_compact
      have h_vanish_off_K : ∀ y, y ∉ tsupport ψ →
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h j i y * ψ y = 0 := by
        intro y hy
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [this]
      have h_eq_ind : (fun y => chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h j i y * ψ y) =
          (tsupport ψ).indicator (fun y => chosenSecondPartialChartPushedU
            (I := I) (M := M) g α u_h j i y * ψ y) := by
        funext y
        by_cases hy : y ∈ tsupport ψ
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, h_vanish_off_K y hy]
      have h_ind_int : Integrable ((tsupport ψ).indicator (fun y =>
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h j i y * ψ y))
          (volume : Measure EuclN) :=
        (integrable_indicator_iff hK_meas).mpr h_mul_K
      have h_full_int : Integrable (fun y => chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h j i y * ψ y) (volume : Measure EuclN) := by
        rw [h_eq_ind]; exact h_ind_int
      exact h_full_int.restrict
    rw [integral_sub (int_factor l) (int_factor' l)]
    rw [integral_chosenSecondPartial_mul_swap (I := I) (M := M) g α hu_h i l
      hψ_smooth hψ_cs hψ_support]
    ring
  have h_ae_d_zero : ∀ᵐ x ∂(volume : Measure EuclN), x ∈ Ω → d x = 0 :=
    hΩ_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero h_d_li h_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ_open.measurableSet]
  filter_upwards [h_ae_d_zero] with x hx hx_in
  have : d x = 0 := hx hx_in
  simp [hd_def] at this
  linarith

private noncomputable def derived_u_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) : EuclN → ℝ :=
  (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h)).weakPartial l

private noncomputable def derived_f_chart
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) : EuclN → ℝ :=
  diffChartForcing (I := I) (M := M) g α l hu_h

private noncomputable def derived_weak_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (_hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l

private lemma derived_weak_partial_isWeakPartial
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
      (derived_weak_partial (I := I) (M := M) g α l hu_h i)
      (derived_u_chart (I := I) (M := M) g α l hu_h)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold derived_weak_partial derived_u_chart
  have h_swap_ae := chosenSecondPartialChartPushedU_swap_ae
    (I := I) (M := M) g α hu_h i l
  have h_base_eq := chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h) l
  rw [h_base_eq]
  have h_bridge :=
    chosenSecondPartialChartPushedU_isWeakPartial_of_chartPushedWeakPartialLp
      (I := I) (M := M) g α hu_h l i
  intro φ hφ_smooth hφ_cs hφ_support
  have h_id_bridge := h_bridge φ hφ_smooth hφ_cs hφ_support
  have h_ae_integrand : (fun y : EuclN =>
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * φ y) =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      (fun y : EuclN =>
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * φ y) := by
    filter_upwards [h_swap_ae.symm] with y hy
    rw [hy]
  have h_integral_eq :
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h l i y * φ y
        ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y * φ y
        ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_congr_ae h_ae_integrand
  rw [h_integral_eq] at h_id_bridge
  exact h_id_bridge

omit [SigmaCompactSpace M] in
private lemma derived_u_chart_memLp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    MemLp (derived_u_chart (I := I) (M := M) g α l hu_h) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  unfold derived_u_chart
  rw [chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
    (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h) l]
  exact Lp.memLp _

private lemma derived_f_chart_memLp_weighted
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    MemLp (derived_f_chart (I := I) (M := M) g α l hu_h) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  unfold derived_f_chart
  exact diffChartForcing_memLp_two_weighted (I := I) (M := M)
    (g := g) (α := α) (l := l) (u_h := u_h) (hu_h := hu_h)

private lemma derived_weak_partial_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E))
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (derived_weak_partial (I := I) (M := M) g α l hu_h i) 2
      ((volume : Measure EuclN).restrict K) := by
  unfold derived_weak_partial
  exact chosenSecondPartialChartPushedU_locally_memLp
    (I := I) (M := M) g α hu_h i l hK_compact hK_in

noncomputable def derivedChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_var_id :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α →
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                derived_weak_partial (I := I) (M := M) g α l hu_h i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN)) +
        (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            derived_u_chart (I := I) (M := M) g α l hu_h y * ψ y
          ∂(volume : Measure EuclN)) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            derived_f_chart (I := I) (M := M) g α l hu_h y * ψ y
          ∂(volume : Measure EuclN)) :
    ChartBilinearH1ComplData (I := I) (M := M) g α where
  uChart := derived_u_chart (I := I) (M := M) g α l hu_h
  fChart := derived_f_chart (I := I) (M := M) g α l hu_h
  weakPartial := derived_weak_partial (I := I) (M := M) g α l hu_h
  u_chart_memLp_weighted :=
    derived_u_chart_memLp_weighted (I := I) (M := M) g α l hu_h
  f_chart_memLp_weighted :=
    derived_f_chart_memLp_weighted (I := I) (M := M) g α l hu_h
  weak_partial_locally_memLp := fun i _K hK_compact hK_in =>
    derived_weak_partial_locally_memLp (I := I) (M := M) g α l hu_h i
      hK_compact hK_in
  weak_partial_isWeakPartial := fun i =>
    derived_weak_partial_isWeakPartial (I := I) (M := M) g α l hu_h i
  variational_identity := h_var_id

end DerivedChartBilinearH1ComplData
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedData.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThree.lean ======
section



noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedMemWkpThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.DiffChartChosenFirstPartial
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem chartPushed_memW1p_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  have h_memWkp22 :=
    laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h
  exact h_memWkp22.memW1p

theorem chosenFirstPartial_memWkp_one_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 1 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
  exact chartPushedChosenFirstPartial_memW1p_two (I := I) (M := M) g α hu_h i

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memWkp_three_two_iff
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) ↔
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) ∧
    ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 i
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
            (I := I) (M := M) (chartAtlasPOU I M) α
            ((H1ComplToLp (I := I) (M := M) g u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α) := by
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ
    (d := Module.finrank ℝ E) 2 2 _ _

theorem chartPushed_memWkp_three_two_of_chosen_partials_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_chosen_partials_memWkp_two_two :
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 i
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
              (I := I) (M := M) (chartAtlasPOU I M) α
              ((H1ComplToLp (I := I) (M := M) g u_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
            (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
              (I := I) (M := M) α))
          (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
            (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  rw [chartPushed_memWkp_three_two_iff (I := I) (M := M) g α u_h]
  exact ⟨chartPushed_memW1p_two_of_laplacianDomainPow_two
    (I := I) (M := M) g α hu_h, h_chosen_partials_memWkp_two_two⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem chosen_partials_memWkp_two_two_of_chartPushed_memWkp_three_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (u_h : H1Compl (I := I) (M := M) g)
    (h_chartPushed_memWkp_three_two :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) :=
  h_chartPushed_memWkp_three_two.chosenWeakPartial_mem i

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_memWkp_three_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_chartPushed_memWkp_three_two :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 3 2
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  let _ := hu_h
  exact h_chartPushed_memWkp_three_two

end ChartPushedMemWkpThree
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThree.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/CanonicalDerivedData.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace CanonicalDerivedChartBilinearH1ComplData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentityIntegralForm
open DifferentialGeometry.Analysis.Laplacian.DiffChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedCrossTermIBP
open DifferentialGeometry.Analysis.Laplacian.DifferentiatedVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.DiffChartEffectiveSource
open DifferentialGeometry.Analysis.Laplacian.DerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Laplacian.FChartResidualMemW1p
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpThree
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private abbrev K_α (α : M) : Set EuclN :=
  chartImagePOUTsupport (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma K_α_compact (α : M) : IsCompact (K_α (I := I) (M := M) α) :=
  chartImagePOUTsupport_isCompact (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma K_α_meas (α : M) : MeasurableSet (K_α (I := I) (M := M) α) :=
  (K_α_compact (I := I) (M := M) α).isClosed.measurableSet

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma K_α_subset_target (α : M) :
    K_α (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α :=
  chartImagePOUTsupport_subset_target (I := I) (M := M) α

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartTarget_diff_K_α_isOpen (α : M) :
    IsOpen (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α) :=
  (chartTargetEuclid_isOpen (I := I) (M := M) α).sdiff
    (K_α_compact (I := I) (M := M) α).isClosed

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartTarget_diff_K_α_subset_target (α : M) :
    chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α ⊆
      chartTargetEuclid (I := I) (M := M) α := fun _ hy => hy.1

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma weakPartial_ae_zero_on_open_of_ae_zero_on_open
    {Ω U : Set EuclN} (hΩ_open : IsOpen Ω) (hU_open : IsOpen U)
    (hU_sub : U ⊆ Ω)
    {f w : EuclN → ℝ}
    (i : Fin (Module.finrank ℝ E))
    (hw_isWeak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i w f Ω)
    (hw_li : LocallyIntegrableOn w U (volume : Measure EuclN))
    (hf_ae_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict U), f y = 0) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict U), w y = 0 := by
  classical
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hf_ae_zero_vol : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ U → f y = 0 := by
    rw [← ae_restrict_iff' hU_meas]; exact hf_ae_zero
  have h_target : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ U → w y = 0 := by
    apply hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_li
    intro ψ hψ_smooth hψ_cs hψ_support
    have hψ_support_Ω : tsupport ψ ⊆ Ω := hψ_support.trans hU_sub
    have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
    have h_weak := hw_isWeak ψ hψ_smooth hψ_cs hψ_support_Ω
    have h_f_support_ae : ∀ᵐ y ∂((volume : Measure EuclN).restrict Ω),
        f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1) = 0 := by
      refine (ae_restrict_iff' hΩ_meas).mpr ?_
      filter_upwards [hf_ae_zero_vol] with y hy _hyΩ
      by_cases hy_U : y ∈ U
      · rw [hy hy_U]; ring
      · have h_compl_open : IsOpen ((tsupport ψ)ᶜ) :=
          (isClosed_tsupport _).isOpen_compl
        have h_y_not_support : y ∉ tsupport ψ := fun h => hy_U (hψ_support h)
        have h_zero_neighborhood : ∀ᶠ z in 𝓝 y, ψ z = 0 := by
          filter_upwards [h_compl_open.mem_nhds h_y_not_support] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have h_fderiv_zero : fderiv ℝ ψ y = 0 := by
          have h_ev_const : ψ =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := h_zero_neighborhood
          rw [Filter.EventuallyEq.fderiv_eq h_ev_const]; simp
        rw [h_fderiv_zero]; simp
    have h_zero_lhs :
        ∫ y in Ω, f y * (fderiv ℝ ψ y) (EuclideanSpace.single i 1)
          ∂(volume : Measure EuclN) = 0 := by
      rw [MeasureTheory.integral_congr_ae h_f_support_ae]; simp
    rw [h_zero_lhs] at h_weak
    have h_rhs_zero :
        ∫ y in Ω, w y * ψ y ∂(volume : Measure EuclN) = 0 := by linarith
    have h_vanish_off_Ω : ∀ x ∉ Ω, ψ x • w x = 0 := fun x hx => by
      have hx_support : x ∉ tsupport ψ := fun h => hx (hψ_support_Ω h)
      have hψ_x : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_support
      rw [hψ_x]; simp
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      h_vanish_off_Ω]
    refine (MeasureTheory.setIntegral_congr_fun hΩ_meas ?_).trans h_rhs_zero
    intro x _hxΩ; simp [smul_eq_mul, mul_comm]
  refine (ae_restrict_iff' hU_meas).mpr ?_
  filter_upwards [h_target] with y hy hy_U
  exact hy hy_U

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma vol_restrict_complement_absCont_chartTarget (α : M) :
    (volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α) ≪
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) :=
  MeasureTheory.Measure.absolutelyContinuous_of_le
    (MeasureTheory.Measure.restrict_mono
      (chartTarget_diff_K_α_subset_target (I := I) (M := M) α) le_rfl)

private lemma base_u_chart_aeEq_chartPushed
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).uChart =ᵐ[
        (volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) := by
  classical
  have h_chartTarget_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) α) :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_v_abs_w :
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α) ≪
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α) := by
    intro A hA
    unfold chartPulledWeightedMeasure at hA
    rw [show ((volume : Measure EuclN).withDensity
        (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))).restrict
        (chartTargetEuclid (I := I) (M := M) α) =
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)).withDensity
          (fun y => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      from MeasureTheory.restrict_withDensity h_chartTarget_meas _] at hA
    rw [MeasureTheory.withDensity_apply_eq_zero'
      (μ := (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α))
      (f := fun y : EuclN => ENNReal.ofReal (densityOnEuclid (I := I) g α y))
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((densityOnEuclid_continuousOn (I := I) g α).aemeasurable
          h_chartTarget_meas))] at hA
    rw [Measure.restrict_apply' h_chartTarget_meas]
    rw [Measure.restrict_apply' h_chartTarget_meas] at hA
    refine MeasureTheory.measure_mono_null ?_ hA
    intro y ⟨hy_A, hy_chart⟩
    refine ⟨⟨?_, hy_A⟩, hy_chart⟩
    have h_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α hy_chart
    exact (ENNReal.ofReal_pos.mpr h_pos).ne'
  have h_coeFn := chartPushedLpFromLp_coeFn (I := I) (M := M) g α
    (H1ComplToLp (I := I) (M := M) g u_h)
  exact h_v_abs_w.ae_le h_coeFn

private lemma base_u_chart_ae_zero_off_K_α
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).uChart y = 0 := by
  classical
  have h_aeEq := base_u_chart_aeEq_chartPushed (I := I) (M := M) g α hu_h
  have h_abs := vol_restrict_complement_absCont_chartTarget
    (I := I) (M := M) (α := α)
  have h_aeEq_restrict := h_abs.ae_le h_aeEq
  have h_diff_meas : MeasurableSet
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α) :=
    (chartTarget_diff_K_α_isOpen (I := I) (M := M) α).measurableSet
  refine (ae_restrict_iff' h_diff_meas).mpr ?_
  filter_upwards [(ae_restrict_iff' h_diff_meas).mp h_aeEq_restrict] with y hy hy_diff
  rw [hy hy_diff]
  exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M) α _
    hy_diff.1 hy_diff.2


omit [NeZero (Module.finrank ℝ E)] in
private lemma locallyIntegrableOn_of_memLp_two_global
    (α : M) {f : EuclN → ℝ}
    (hf : MemLp f 2 ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α))) :
    LocallyIntegrableOn f
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)
      (volume : Measure EuclN) := by
  classical
  intro x hx
  have hΩ_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  set B : Set EuclN := Metric.closedBall x (r / 2)
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_subset : B ⊆ chartTargetEuclid (I := I) (M := M) α \
      K_α (I := I) (M := M) α := by
    intro y hy; apply hr_subset
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith [hr_pos]
  have hB_subset_chart : B ⊆ chartTargetEuclid (I := I) (M := M) α :=
    fun y hy => (hB_subset hy).1
  have hB_meas : MeasurableSet B := hB_compact.isClosed.measurableSet
  have h_restrict_eq : ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)).restrict B =
      (volume : Measure EuclN).restrict B := by
    rw [Measure.restrict_restrict hB_meas]
    congr 1
    exact Set.inter_eq_self_of_subset_left hB_subset_chart
  have h_memLp_B : MemLp f 2 ((volume : Measure EuclN).restrict B) := by
    rw [← h_restrict_eq]; exact hf.restrict B
  have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hB_finite
  have h_int : IntegrableOn f B (volume : Measure EuclN) :=
    h_memLp_B.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨B, ?_, h_int⟩
  refine Filter.mem_inf_of_left ?_
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x
    (by linarith : 0 < r / 2))
  exact Metric.ball_subset_closedBall


omit [NeZero (Module.finrank ℝ E)] in
private lemma locallyIntegrableOn_of_locally_memLp_two
    (α : M) {f : EuclN → ℝ}
    (hf : ∀ K' : Set EuclN, IsCompact K' →
      K' ⊆ chartTargetEuclid (I := I) (M := M) α →
      MemLp f 2 ((volume : Measure EuclN).restrict K')) :
    LocallyIntegrableOn f
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)
      (volume : Measure EuclN) := by
  classical
  intro x hx
  have hΩ_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  set B : Set EuclN := Metric.closedBall x (r / 2)
  have hB_compact : IsCompact B := isCompact_closedBall _ _
  have hB_subset : B ⊆ chartTargetEuclid (I := I) (M := M) α \
      K_α (I := I) (M := M) α := by
    intro y hy; apply hr_subset
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith [hr_pos]
  have hB_subset_chart : B ⊆ chartTargetEuclid (I := I) (M := M) α :=
    fun y hy => (hB_subset hy).1
  have h_memLp := hf B hB_compact hB_subset_chart
  have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
  have : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hB_finite
  have h_int : IntegrableOn f B (volume : Measure EuclN) :=
    h_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨B, ?_, h_int⟩
  refine Filter.mem_inf_of_left ?_
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x
    (by linarith : 0 < r / 2))
  exact Metric.ball_subset_closedBall



lemma base_weak_partial_ae_zero_off_chart_image_pou_tsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).weakPartial i y = 0 := by
  classical
  set D := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hU_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  have hU_sub : chartTargetEuclid (I := I) (M := M) α \
      K_α (I := I) (M := M) α ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartTarget_diff_K_α_subset_target (I := I) (M := M) α
  have h_isWeak := D.weak_partial_isWeakPartial i
  have hw_li : LocallyIntegrableOn (D.weakPartial i)
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)
      (volume : Measure EuclN) :=
    locallyIntegrableOn_of_locally_memLp_two (α := α) (f := D.weakPartial i)
      (fun K' hK' hK'_in => D.weak_partial_locally_memLp i K' hK' hK'_in)
  have hf_ae := base_u_chart_ae_zero_off_K_α (I := I) (M := M) g α hu_h
  exact weakPartial_ae_zero_on_open_of_ae_zero_on_open
    hΩ_open hU_open hU_sub (i := i) h_isWeak hw_li hf_ae

private lemma chartPushed_first_weak_partial_ae_zero_off_K_α
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α) y = 0 := by
  classical
  have h_w1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushed_memW1p_two_of_laplacianDomainPow_two
      (I := I) (M := M) g α hu_h
  have h_isWeak :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_w1p i
  have h_pushed_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ) y = 0 := by
    have h_diff_meas : MeasurableSet
        (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α) :=
      (chartTarget_diff_K_α_isOpen (I := I) (M := M) α).measurableSet
    refine (ae_restrict_iff' h_diff_meas).mpr ?_
    refine Filter.Eventually.of_forall ?_
    intro y hy
    exact chartPushed_eq_zero_off_chartImagePOUTsupport (I := I) (M := M) α _
      hy.1 hy.2
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hU_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  have hU_sub := chartTarget_diff_K_α_subset_target (I := I) (M := M) α
  have h_chosen_memLp :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      h_w1p i
  have hw_li := locallyIntegrableOn_of_memLp_two_global (α := α)
    h_chosen_memLp
  exact weakPartial_ae_zero_on_open_of_ae_zero_on_open
    hΩ_open hU_open hU_sub (i := i) h_isWeak hw_li h_pushed_zero

private lemma chosenSecondPartialChartPushedU_ae_zero_on_chart_target_complement_support
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y = 0 := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hU_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  have hU_sub := chartTarget_diff_K_α_subset_target (I := I) (M := M) α
  set g_i : EuclN → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
      (d := Module.finrank ℝ E) 2 i
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α)
  have h_g_i_ae_zero :=
    chartPushed_first_weak_partial_ae_zero_off_K_α (I := I) (M := M)
      g α hu_h i
  have h_unfold : chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 j g_i
        (chartTargetEuclid (I := I) (M := M) α) := rfl
  rw [h_unfold]
  have h_g_i_memW1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 g_i
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_step := (laplacianDomainPow_two_chartPushed_memWkp_two_two
      (I := I) (M := M) g α hu_h).chosenWeakPartial_mem i
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
      at h_step
    exact h_step
  have h_isWeak :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
      h_g_i_memW1p j
  have h_chosen_second_memLp :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      h_g_i_memW1p j
  have hw_li := locallyIntegrableOn_of_memLp_two_global (α := α)
    h_chosen_second_memLp
  exact weakPartial_ae_zero_on_open_of_ae_zero_on_open
    hΩ_open hU_open hU_sub (i := j) h_isWeak hw_li h_g_i_ae_zero

omit [SigmaCompactSpace M] in
private lemma base_f_chart_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp ((chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).fChart) 2
      ((volume : Measure EuclN).restrict K) := by
  set D := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h
  have h_weighted := D.f_chart_memLp_weighted
  obtain ⟨c, _hc_pos, h_le⟩ :=
    volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
      (g := g) (α := α) hK_compact hK_compact.isClosed.measurableSet hK_in
  have hc_ne_top : (ENNReal.ofReal c) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h_smul : MemLp D.fChart 2
      (ENNReal.ofReal c • ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) :=
    h_weighted.smul_measure hc_ne_top
  exact h_smul.mono_measure h_le

lemma base_f_chart_ae_zero_off_chart_image_pou_tsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        hu_h).fChart y = 0 := by
  classical
  set D := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α hu_h
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  set U : Set EuclN := Ω \ K_α (I := I) (M := M) α
  have hU_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  have hU_sub := chartTarget_diff_K_α_subset_target (I := I) (M := M) α
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hK_meas : MeasurableSet (K_α (I := I) (M := M) α) :=
    K_α_meas (I := I) (M := M) α
  have h_fc_li : LocallyIntegrableOn D.fChart U
      (volume : Measure EuclN) :=
    locallyIntegrableOn_of_locally_memLp_two (α := α) (f := D.fChart)
      (fun K' hK' hK'_in => base_f_chart_locally_memLp (I := I) (M := M) g α
        hu_h hK' hK'_in)
  have h_density_contOn : ContinuousOn (densityOnEuclid (I := I) g α) Ω :=
    densityOnEuclid_continuousOn (I := I) g α
  have h_prod_localInt : LocallyIntegrableOn
      (fun y => densityOnEuclid (I := I) g α y * D.fChart y) U
      (volume : Measure EuclN) := by
    intro x hx
    obtain ⟨r, hr_pos, hr_subset⟩ := Metric.isOpen_iff.mp hU_open x hx
    set B : Set EuclN := Metric.closedBall x (r / 2)
    have hB_compact : IsCompact B := isCompact_closedBall _ _
    have hB_subset_U : B ⊆ U := by
      intro y hy; apply hr_subset
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith [hr_pos]
    have hB_subset_Ω : B ⊆ Ω := fun y hy => hU_sub (hB_subset_U hy)
    have h_fchart_K_memLp := base_f_chart_locally_memLp (I := I) (M := M) g α
      hu_h hB_compact hB_subset_Ω
    have hB_meas : MeasurableSet B := hB_compact.isClosed.measurableSet
    have h_density_memLp_top := (h_density_contOn.mono hB_subset_Ω).memLp_top_of_isCompact (μ := volume)
      hB_compact hB_compact.measurableSet
    have h_prod_memLp : MemLp (fun y => densityOnEuclid (I := I) g α y *
        D.fChart y) 2 ((volume : Measure EuclN).restrict B) :=
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_density_memLp_top h_fchart_K_memLp
    have hB_finite : (volume : Measure EuclN) B < ⊤ := hB_compact.measure_lt_top
    have : IsFiniteMeasure ((volume : Measure EuclN).restrict B) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hB_finite
    have h_int : IntegrableOn (fun y => densityOnEuclid (I := I) g α y *
        D.fChart y) B (volume : Measure EuclN) :=
      h_prod_memLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine ⟨B, ?_, h_int⟩
    refine Filter.mem_inf_of_left ?_
    apply Filter.mem_of_superset (Metric.ball_mem_nhds x
      (by linarith : 0 < r / 2))
    exact Metric.ball_subset_closedBall
  have h_zero_for_test : ∀ ψ : EuclN → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ y, ψ y • (densityOnEuclid (I := I) g α y * D.fChart y)
        ∂(volume : Measure EuclN) = 0 := by
    intro ψ hψ_smooth hψ_cs hψ_support_U
    have hψ_support_chart : tsupport ψ ⊆ Ω := hψ_support_U.trans hU_sub
    have h_var := D.variational_identity ψ hψ_smooth hψ_cs hψ_support_chart
    change (∫ y in Ω,
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            weightedInvGramOnEuclid (I := I) g α i j y *
              D.weakPartial i y *
              (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
        ∂(volume : Measure EuclN)) +
      (∫ y in Ω,
        densityOnEuclid (I := I) g α y * D.uChart y * ψ y
        ∂(volume : Measure EuclN)) =
      ∫ y in Ω,
        densityOnEuclid (I := I) g α y * D.fChart y * ψ y
        ∂(volume : Measure EuclN) at h_var
    have h_principal_zero :
        ∫ y in Ω,
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
          ∂(volume : Measure EuclN) = 0 := by
      have h_integrand_ae_zero :
          (fun y : EuclN => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              weightedInvGramOnEuclid (I := I) g α i j y *
                D.weakPartial i y *
                (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =ᵐ[
            (volume : Measure EuclN).restrict Ω]
            (fun _ : EuclN => (0 : ℝ)) := by
        refine (ae_restrict_iff' hΩ_meas).mpr ?_
        have h_wp_each : ∀ i : Fin (Module.finrank ℝ E),
            ∀ᵐ y ∂((volume : Measure EuclN).restrict U),
              D.weakPartial i y = 0 := fun i =>
          base_weak_partial_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α hu_h i
        have h_wp_all_vol : ∀ᵐ y ∂(volume : Measure EuclN),
            ∀ i : Fin (Module.finrank ℝ E),
              y ∈ U → D.weakPartial i y = 0 := by
          rw [ae_all_iff]; intro i
          rw [← ae_restrict_iff' hU_meas]
          exact h_wp_each i
        filter_upwards [h_wp_all_vol] with y hy _hyΩ
        by_cases hy_U : y ∈ U
        · refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro j _
          rw [hy i hy_U]; ring
        · have h_y_not_in_support : y ∉ tsupport ψ := fun h => hy_U (hψ_support_U h)
          have h_compl_open : IsOpen (tsupport ψ)ᶜ :=
            (isClosed_tsupport _).isOpen_compl
          have h_zero_neighborhood : ∀ᶠ z in 𝓝 y, ψ z = 0 := by
            filter_upwards [h_compl_open.mem_nhds h_y_not_in_support] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          have h_fderiv_zero : fderiv ℝ ψ y = 0 := by
            have h_ev_const : ψ =ᶠ[𝓝 y] (fun _ : EuclN => (0 : ℝ)) := h_zero_neighborhood
            rw [Filter.EventuallyEq.fderiv_eq h_ev_const]; simp
          refine Finset.sum_eq_zero ?_; intro i _
          refine Finset.sum_eq_zero ?_; intro j _
          rw [h_fderiv_zero]; simp
      rw [MeasureTheory.integral_congr_ae h_integrand_ae_zero]; simp
    have h_mass_zero :
        ∫ y in Ω, densityOnEuclid (I := I) g α y * D.uChart y * ψ y
          ∂(volume : Measure EuclN) = 0 := by
      have h_integrand_ae_zero :
          (fun y : EuclN => densityOnEuclid (I := I) g α y * D.uChart y * ψ y) =ᵐ[
            (volume : Measure EuclN).restrict Ω]
            (fun _ : EuclN => (0 : ℝ)) := by
        refine (ae_restrict_iff' hΩ_meas).mpr ?_
        have h_uc_ae : ∀ᵐ y ∂((volume : Measure EuclN).restrict U),
            D.uChart y = 0 :=
          base_u_chart_ae_zero_off_K_α (I := I) (M := M) g α hu_h
        have h_uc_vol : ∀ᵐ y ∂(volume : Measure EuclN),
            y ∈ U → D.uChart y = 0 := by
          rw [← ae_restrict_iff' hU_meas]; exact h_uc_ae
        filter_upwards [h_uc_vol] with y hy _hyΩ
        by_cases hy_U : y ∈ U
        · rw [hy hy_U]; ring
        · have h_y_not_in_support : y ∉ tsupport ψ := fun h => hy_U (hψ_support_U h)
          have hψ_zero : ψ y = 0 := image_eq_zero_of_notMem_tsupport h_y_not_in_support
          rw [hψ_zero]; ring
      rw [MeasureTheory.integral_congr_ae h_integrand_ae_zero]; simp
    rw [h_principal_zero, h_mass_zero, zero_add] at h_var
    have h_vanish_off_chart : ∀ x ∉ Ω,
        ψ x • (densityOnEuclid (I := I) g α x * D.fChart x) = 0 := fun x hx => by
      have hx_not_support : x ∉ tsupport ψ := fun h => hx (hψ_support_chart h)
      have hψ_x : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_not_support
      rw [hψ_x]; simp
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      h_vanish_off_chart]
    rw [show (fun x : EuclN => ψ x • (densityOnEuclid (I := I) g α x *
        D.fChart x)) = (fun y : EuclN =>
        densityOnEuclid (I := I) g α y * D.fChart y * ψ y) by
      funext y; simp [smul_eq_mul, mul_comm]]
    exact h_var.symm
  have h_cf_ae_zero : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ U →
      densityOnEuclid (I := I) g α y * D.fChart y = 0 :=
    hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero h_prod_localInt
      h_zero_for_test
  have h_target_ae : ∀ᵐ y ∂(volume : Measure EuclN),
      y ∈ U → D.fChart y = 0 := by
    filter_upwards [h_cf_ae_zero] with y hy hy_U
    have h_cf := hy hy_U
    have h_density_pos : 0 < densityOnEuclid (I := I) g α y :=
      densityOnEuclid_pos (I := I) g α (hU_sub hy_U)
    exact (mul_eq_zero.mp h_cf).resolve_left h_density_pos.ne'
  refine (ae_restrict_iff' hU_meas).mpr ?_
  filter_upwards [h_target_ae] with y hy hy_U
  exact hy hy_U

private lemma chosenFChartDeriv_ae_zero_off_K_α
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      chosenFChartDeriv (I := I) (M := M) g α hu_h l y = 0 := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hU_open := chartTarget_diff_K_α_isOpen (I := I) (M := M) α
  have hU_sub := chartTarget_diff_K_α_subset_target (I := I) (M := M) α
  have h_memW1p :=
    base_f_chart_memW1p_from_residual_memW1p (I := I) (M := M) g α hu_h
      (fChartResidual_memW1p (I := I) (M := M) g α hu_h)
  have h_isWeak := chosenFChartDeriv_isWeakPartial (I := I) (M := M)
    g α hu_h l h_memW1p
  have h_global : MemLp (chosenFChartDeriv (I := I) (M := M) g α hu_h l) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
    unfold chosenFChartDeriv
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
      h_memW1p l
  have hw_li := locallyIntegrableOn_of_memLp_two_global (α := α) h_global
  have h_base_fc_ae := base_f_chart_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h)
  exact weakPartial_ae_zero_on_open_of_ae_zero_on_open
    hΩ_open hU_open hU_sub (i := l) h_isWeak hw_li h_base_fc_ae

private lemma fChartEffectiveNumerator_ae_zero_off_K_α
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      diffChartForcingNumerator (I := I) (M := M) g α l hu_h y = 0 := by
  classical
  have h_fc_deriv := chosenFChartDeriv_ae_zero_off_K_α (I := I) (M := M) g α hu_h l
  have h_uc := base_u_chart_ae_zero_off_K_α (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h)
  have h_fc := base_f_chart_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
    (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h)
  have h_wp_each : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)
          ).weakPartial i y = 0 := fun i =>
    base_weak_partial_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) i
  have h_cspu_each : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
        chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h i j y = 0 := fun i j =>
    chosenSecondPartialChartPushedU_ae_zero_on_chart_target_complement_support
      (I := I) (M := M)
      g α hu_h i j
  have h_wp_combine : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      ∀ i : Fin (Module.finrank ℝ E),
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)
          ).weakPartial i y = 0 := by
    rw [ae_all_iff]; exact h_wp_each
  have h_cspu_combine : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \ K_α (I := I) (M := M) α)),
      ∀ i j : Fin (Module.finrank ℝ E),
        chosenSecondPartialChartPushedU
          (I := I) (M := M) g α u_h i j y = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact h_cspu_each i j
  filter_upwards [h_fc_deriv, h_uc, h_fc, h_wp_combine, h_cspu_combine]
    with y hy_fcd hy_uc hy_fc hy_wp hy_cspu
  unfold diffChartForcingNumerator
  have h_sum_wp_zero :
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
              (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M)
                g 1 hu_h)).weakPartial i y) = 0 := by
    refine Finset.sum_eq_zero ?_; intro i _
    refine Finset.sum_eq_zero ?_; intro j _
    rw [hy_wp i]; ring
  have h_sum_cspu_zero :
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenSecondPartialChartPushedU
              (I := I) (M := M) g α u_h i j y) = 0 := by
    refine Finset.sum_eq_zero ?_; intro i _
    refine Finset.sum_eq_zero ?_; intro j _
    rw [hy_cspu i j]; ring
  rw [hy_fcd, hy_uc, hy_fc, h_sum_wp_zero, h_sum_cspu_zero]; ring

private lemma integral_fChartEffectiveNumerator_eq_integral_density_fChartEffective
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (ψ : EuclN → ℝ) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        diffChartForcingNumerator (I := I) (M := M) g α l hu_h y * ψ y
        ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          diffChartForcing (I := I) (M := M) g α l hu_h y * ψ y
        ∂(volume : Measure EuclN) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  have hΩ_meas : MeasurableSet Ω :=
    (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have hU_meas : MeasurableSet (Ω \ K_α (I := I) (M := M) α) :=
    hΩ_meas.diff (K_α_meas (I := I) (M := M) α)
  have h_ae_eq : (fun y : EuclN =>
      diffChartForcingNumerator (I := I) (M := M) g α l hu_h y * ψ y) =ᵐ[
      (volume : Measure EuclN).restrict Ω]
      (fun y : EuclN => densityOnEuclid (I := I) g α y *
        diffChartForcing (I := I) (M := M) g α l hu_h y * ψ y) := by
    have h_numer_off := fChartEffectiveNumerator_ae_zero_off_K_α
      (I := I) (M := M) g α l hu_h
    refine (ae_restrict_iff' hΩ_meas).mpr ?_
    have h_off_vol : ∀ᵐ y ∂(volume : Measure EuclN),
        y ∈ Ω \ K_α (I := I) (M := M) α →
        diffChartForcingNumerator (I := I) (M := M) g α l hu_h y = 0 := by
      rw [← ae_restrict_iff' hU_meas]; exact h_numer_off
    filter_upwards [h_off_vol] with y hy hy_Ω
    by_cases hy_K : y ∈ K_α (I := I) (M := M) α
    · have h_pt := density_mul_diffChartForcing_eq_indicator_numerator
        (I := I) (M := M) g α l hu_h y hy_Ω
      rw [Set.indicator_of_mem hy_K] at h_pt
      rw [h_pt]
    · have hy_diff : y ∈ Ω \ K_α (I := I) (M := M) α := ⟨hy_Ω, hy_K⟩
      rw [hy hy_diff]
      have h_pt := density_mul_diffChartForcing_eq_indicator_numerator
        (I := I) (M := M) g α l hu_h y hy_Ω
      rw [Set.indicator_of_notMem hy_K] at h_pt
      rw [h_pt]
  exact MeasureTheory.integral_congr_ae h_ae_eq

theorem derived_chart_variational_identity
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    {ψ : EuclN → ℝ} (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          weightedInvGramOnEuclid (I := I) g α i j y *
            chosenSecondPartialChartPushedU
              (I := I) (M := M) g α u_h i l y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)).weakPartial l y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        diffChartForcing (I := I) (M := M) g α l hu_h y * ψ y
      ∂(volume : Measure EuclN) := by
  classical
  have h_diff := differentiated_variational_identity_holds
    (I := I) (M := M) g α hu_h l hψ_smooth hψ_cs hψ_support
  have h_cross := cross_derivative_term_ibp (I := I) (M := M) g α hu_h l
    hψ_smooth hψ_cs hψ_support
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  set D_base := chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M)
    g α (laplacianDomainPow_succ_subset_laplacianDomain
      (I := I) (M := M) g 1 hu_h)
  set LHS_p : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i l y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
    ∂(volume : Measure EuclN)
  set LHS_m : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y * D_base.weakPartial l y * ψ y
    ∂(volume : Measure EuclN)
  set T3 : ℝ := ∫ y in Ω,
    densityOnEuclid (I := I) g α y *
      chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y
    ∂(volume : Measure EuclN)
  set A1_cross : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          D_base.weakPartial i y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
    ∂(volume : Measure EuclN)
  set A2_cross : ℝ := ∫ y in Ω,
    densityDerivOnEuclid (I := I) g α l y * D_base.uChart y * ψ y
    ∂(volume : Measure EuclN)
  set B_cross : ℝ := ∫ y in Ω,
    densityDerivOnEuclid (I := I) g α l y * D_base.fChart y * ψ y
    ∂(volume : Measure EuclN)
  set I_partials : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
          D_base.weakPartial i y * ψ y)
    ∂(volume : Measure EuclN)
  set I_cspu : ℝ := ∫ y in Ω,
    (∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
    ∂(volume : Measure EuclN)
  have h_diff' : LHS_p + LHS_m = T3 - A1_cross - A2_cross + B_cross := h_diff
  have h_cross' : A1_cross = -(I_partials + I_cspu) := h_cross
  have h_combined : LHS_p + LHS_m = T3 + I_partials + I_cspu - A2_cross + B_cross := by
    rw [h_diff', h_cross']; ring
  have h_RHS_eq_num : T3 + I_partials + I_cspu - A2_cross + B_cross =
      ∫ y in Ω,
        diffChartForcingNumerator (I := I) (M := M) g α l hu_h y * ψ y
        ∂(volume : Measure EuclN) := by
    set K : Set EuclN := tsupport ψ
    have hψ_cont : Continuous ψ := hψ_smooth.continuous
    have hK_compact : IsCompact K := hψ_cs
    have hK_in : K ⊆ Ω := hψ_support
    have hK_meas : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
    have hΩ_meas : MeasurableSet Ω :=
      (chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
    have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
    have h_sum_distrib_ψ : ∀ (F : Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → ℝ) (z : ℝ),
        (∑ i, ∑ j, F i j) * z = ∑ i, ∑ j, F i j * z := by
      intro F z
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    have h_integrand_eq : (fun y : EuclN =>
        diffChartForcingNumerator (I := I) (M := M) g α l hu_h y * ψ y) =
        (fun y => densityOnEuclid (I := I) g α y *
            chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y) +
        (fun y => (∑ i, ∑ j,
              (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
                (EuclideanSpace.single j 1) *
              D_base.weakPartial i y * ψ y)) +
        (fun y => (∑ i, ∑ j,
              weightedInvGramDerivOnEuclid (I := I) g α i j l y *
              chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y *
              ψ y)) -
        (fun y => densityDerivOnEuclid (I := I) g α l y *
            D_base.uChart y * ψ y) +
        (fun y => densityDerivOnEuclid (I := I) g α l y *
            D_base.fChart y * ψ y) := by
      funext y
      unfold diffChartForcingNumerator
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [← h_sum_distrib_ψ (fun i j =>
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) * D_base.weakPartial i y) (ψ y),
        ← h_sum_distrib_ψ (fun i j =>
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenSecondPartialChartPushedU
            (I := I) (M := M) g α u_h i j y) (ψ y)]
      ring
    rw [h_integrand_eq]
    have hK_finite : (volume : Measure EuclN) K < ⊤ := hK_compact.measure_lt_top
    have : IsFiniteMeasure ((volume : Measure EuclN).restrict K) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hK_finite
    have integrable_mul_compact_local :
        ∀ {f : EuclN → ℝ}, (∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
            MemLp f 2 ((volume : Measure EuclN).restrict K')) →
          Integrable (fun y => f y * ψ y)
            ((volume : Measure EuclN).restrict Ω) := by
      intro f hf
      have h_f_K : MemLp f 2 ((volume : Measure EuclN).restrict K) :=
        hf K hK_compact hK_in
      have h_f_K_int : IntegrableOn f K (volume : Measure EuclN) :=
        h_f_K.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hψ_K_cont : ContinuousOn ψ K := hψ_cont.continuousOn
      have h_mul_K : IntegrableOn (fun y => f y * ψ y) K (volume : Measure EuclN) :=
        h_f_K_int.mul_continuousOn hψ_K_cont hK_compact
      have h_vanish_off_K : ∀ y, y ∉ K → f y * ψ y = 0 := by
        intro y hy
        have : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [this]
      have h_eq_ind : (fun y => f y * ψ y) =
          K.indicator (fun y => f y * ψ y) := by
        funext y
        by_cases hy : y ∈ K
        · simp [Set.indicator_of_mem hy]
        · simp [Set.indicator_of_notMem hy, h_vanish_off_K y hy]
      have h_ind_int : Integrable (K.indicator (fun y => f y * ψ y))
          (volume : Measure EuclN) :=
        (integrable_indicator_iff hK_meas).mpr h_mul_K
      have h_full : Integrable (fun y => f y * ψ y) (volume : Measure EuclN) := by
        rw [h_eq_ind]; exact h_ind_int
      exact h_full.restrict
    have h_memW1p :=
      base_f_chart_memW1p_from_residual_memW1p (I := I) (M := M) g α hu_h
        (fChartResidual_memW1p (I := I) (M := M) g α hu_h)
    have h_chosenFC_memLp : ∀ K' : Set EuclN, IsCompact K' → K' ⊆ Ω →
        MemLp (chosenFChartDeriv (I := I) (M := M) g α hu_h l) 2
          ((volume : Measure EuclN).restrict K') := by
      intro K' hK' hK'_in
      have h_global : MemLp (chosenFChartDeriv (I := I) (M := M) g α hu_h l) 2
          ((volume : Measure EuclN).restrict Ω) := by
        unfold chosenFChartDeriv
        exact DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
          h_memW1p l
      have hK'_meas : MeasurableSet K' := hK'.isClosed.measurableSet
      have h_restrict_eq : ((volume : Measure EuclN).restrict Ω).restrict K' =
          (volume : Measure EuclN).restrict K' := by
        rw [Measure.restrict_restrict hK'_meas]
        congr 1
        exact Set.inter_eq_self_of_subset_left hK'_in
      rw [← h_restrict_eq]; exact h_global.restrict K'
    have h_T3_int : Integrable (fun y => densityOnEuclid (I := I) g α y *
        chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y)
        ((volume : Measure EuclN).restrict Ω) := by
      apply integrable_mul_compact_local
      intro K' hK' hK'_in
      have h_fc_K := h_chosenFC_memLp K' hK' hK'_in
      have h_density_memLp_top := ((densityOnEuclid_continuousOn (I := I) g α).mono hK'_in).memLp_top_of_isCompact (μ := volume)
        hK' hK'.measurableSet
      exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_density_memLp_top h_fc_K
    have h_partials_int : Integrable (fun y => (∑ i, ∑ j,
          (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
          D_base.weakPartial i y * ψ y))
        ((volume : Measure EuclN).restrict Ω) := by
      have h_pair_int : ∀ i j : Fin (Module.finrank ℝ E),
          Integrable (fun y => (fderiv ℝ (weightedInvGramDerivOnEuclid
            (I := I) g α i j l) y) (EuclideanSpace.single j 1) *
            D_base.weakPartial i y * ψ y)
          ((volume : Measure EuclN).restrict Ω) := by
        intro i j
        apply integrable_mul_compact_local
        intro K' hK' hK'_in
        have h_wp_K := D_base.weak_partial_locally_memLp i K' hK' hK'_in
        have h_coef_contOn : ContinuousOn (fun y =>
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1)) Ω := by
          have h_diffOn := weightedInvGramDerivOnEuclid_contDiffOn
            (I := I) g α i j l
          have h_fderiv_diff :
              ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => fderiv ℝ
                  (weightedInvGramDerivOnEuclid (I := I) g α i j l) y) Ω :=
            ((contDiffOn_infty_iff_fderiv_of_isOpen hΩ_open).1 h_diffOn).2
          have h_eval : ContDiff ℝ (⊤ : ℕ∞)
              (fun (L : EuclN →L[ℝ] ℝ) => L (EuclideanSpace.single j 1)) :=
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff
          exact (h_eval.contDiffOn.comp h_fderiv_diff (mapsTo_univ _ _)).continuousOn
        have h_coef_memLp_top := (h_coef_contOn.mono hK'_in).memLp_top_of_isCompact (μ := volume)
          hK' hK'.measurableSet
        exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_coef_memLp_top h_wp_K
      have h_inner : ∀ i, Integrable (fun y => ∑ j, (fderiv ℝ
            (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            D_base.weakPartial i y * ψ y)
            ((volume : Measure EuclN).restrict Ω) :=
        fun i => integrable_finsetSum _ (fun j _ => h_pair_int i j)
      exact integrable_finsetSum _ (fun i _ => h_inner i)
    have h_cspu_int : Integrable (fun y => (∑ i, ∑ j,
          weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y))
        ((volume : Measure EuclN).restrict Ω) := by
      have h_pair_int : ∀ i j : Fin (Module.finrank ℝ E),
          Integrable (fun y => weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
          ((volume : Measure EuclN).restrict Ω) := by
        intro i j
        apply integrable_mul_compact_local
        intro K' hK' hK'_in
        have h_cspu_K := chosenSecondPartialChartPushedU_locally_memLp
          (I := I) (M := M) g α hu_h i j hK' hK'_in
        have h_coef_memLp_top := ((weightedInvGramDerivOnEuclid_continuousOn (I := I) g α i j l).mono
          hK'_in).memLp_top_of_isCompact (μ := volume) hK' hK'.measurableSet
        exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_coef_memLp_top h_cspu_K
      have h_inner : ∀ i, Integrable (fun y => ∑ j,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
            ((volume : Measure EuclN).restrict Ω) :=
        fun i => integrable_finsetSum _ (fun j _ => h_pair_int i j)
      exact integrable_finsetSum _ (fun i _ => h_inner i)
    have h_A2_int : Integrable (fun y => densityDerivOnEuclid (I := I) g α l y *
        D_base.uChart y * ψ y) ((volume : Measure EuclN).restrict Ω) := by
      apply integrable_mul_compact_local
      intro K' hK' hK'_in
      have h_uc_K : MemLp D_base.uChart 2
          ((volume : Measure EuclN).restrict K') := by
        have h_weighted := D_base.u_chart_memLp_weighted
        obtain ⟨c, _hc_pos, h_le⟩ :=
          volume_restrict_compact_le_chartPulledWeightedMeasure (I := I) (M := M)
            (g := g) (α := α) hK' hK'.isClosed.measurableSet hK'_in
        have hc_ne_top : (ENNReal.ofReal c) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
        have h_smul : MemLp D_base.uChart 2
            (ENNReal.ofReal c • ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) :=
          h_weighted.smul_measure hc_ne_top
        exact h_smul.mono_measure h_le
      have h_coef_memLp_top := ((densityDerivOnEuclid_continuousOn (I := I) g α l).mono
        hK'_in).memLp_top_of_isCompact (μ := volume) hK' hK'.measurableSet
      exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_coef_memLp_top h_uc_K
    have h_B_int : Integrable (fun y => densityDerivOnEuclid (I := I) g α l y *
        D_base.fChart y * ψ y) ((volume : Measure EuclN).restrict Ω) := by
      apply integrable_mul_compact_local
      intro K' hK' hK'_in
      have h_fc_K := base_f_chart_locally_memLp (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h)
        hK' hK'_in
      have h_coef_memLp_top := ((densityDerivOnEuclid_continuousOn (I := I) g α l).mono
        hK'_in).memLp_top_of_isCompact (μ := volume) hK' hK'.measurableSet
      exact MemLp.fun_mul (p := ∞) (q := 2) (r := 2) h_coef_memLp_top h_fc_K
    have h_step1 : Integrable (fun y =>
        densityOnEuclid (I := I) g α y *
          chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y +
        ((∑ i, ∑ j,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            D_base.weakPartial i y * ψ y)))
        ((volume : Measure EuclN).restrict Ω) := h_T3_int.add h_partials_int
    have h_step2 : Integrable (fun y =>
        (densityOnEuclid (I := I) g α y *
          chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y +
        ∑ i, ∑ j,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            D_base.weakPartial i y * ψ y) +
        ((∑ i, ∑ j,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y *
            ψ y)))
        ((volume : Measure EuclN).restrict Ω) := h_step1.add h_cspu_int
    have h_step3 : Integrable (fun y =>
        ((densityOnEuclid (I := I) g α y *
          chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y +
        ∑ i, ∑ j,
            (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
              (EuclideanSpace.single j 1) *
            D_base.weakPartial i y * ψ y) +
        ∑ i, ∑ j,
            weightedInvGramDerivOnEuclid (I := I) g α i j l y *
            chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y *
            ψ y) -
        (densityDerivOnEuclid (I := I) g α l y *
          D_base.uChart y * ψ y))
        ((volume : Measure EuclN).restrict Ω) := h_step2.sub h_A2_int
    have h_T3_pi : Integrable (fun y => densityOnEuclid (I := I) g α y *
        chosenFChartDeriv (I := I) (M := M) g α hu_h l y * ψ y)
        ((volume : Measure EuclN).restrict Ω) := h_T3_int
    have h_partials_pi : Integrable (fun y => ∑ i, ∑ j,
        (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α i j l) y)
            (EuclideanSpace.single j 1) *
          D_base.weakPartial i y * ψ y)
        ((volume : Measure EuclN).restrict Ω) := h_partials_int
    have h_cspu_pi : Integrable (fun y => ∑ i, ∑ j,
        weightedInvGramDerivOnEuclid (I := I) g α i j l y *
          chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y * ψ y)
        ((volume : Measure EuclN).restrict Ω) := h_cspu_int
    have h_A2_pi : Integrable (fun y => densityDerivOnEuclid (I := I) g α l y *
        D_base.uChart y * ψ y) ((volume : Measure EuclN).restrict Ω) := h_A2_int
    have h_B_pi : Integrable (fun y => densityDerivOnEuclid (I := I) g α l y *
        D_base.fChart y * ψ y) ((volume : Measure EuclN).restrict Ω) := h_B_int
    rw [MeasureTheory.integral_add' (h_T3_pi.add h_partials_pi |>.add h_cspu_pi |>.sub h_A2_pi)
      h_B_pi]
    rw [MeasureTheory.integral_sub' (h_T3_pi.add h_partials_pi |>.add h_cspu_pi) h_A2_pi]
    rw [MeasureTheory.integral_add' (h_T3_pi.add h_partials_pi) h_cspu_pi]
    rw [MeasureTheory.integral_add' h_T3_pi h_partials_pi]
  rw [h_RHS_eq_num] at h_combined
  rw [h_combined]
  exact integral_fChartEffectiveNumerator_eq_integral_density_fChartEffective
    (I := I) (M := M) g α l hu_h ψ


noncomputable def canonicalDerivedChartBilinearH1ComplData
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ChartBilinearH1ComplData (I := I) (M := M) g α :=
  derivedChartBilinearH1ComplData (I := I) (M := M) g α l hu_h
    (fun _ψ hψ hψ_cs hψ_support =>
      derived_chart_variational_identity (I := I) (M := M) g α l hu_h
        hψ hψ_cs hψ_support)

lemma chosenSecondPartialChartPushedU_ae_zero_off_chartImagePOUTsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i j : Fin (Module.finrank ℝ E)) :
    ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α \
        chartImagePOUTsupport (I := I) (M := M) α)),
      chosenSecondPartialChartPushedU (I := I) (M := M) g α u_h i j y = 0 :=
  chosenSecondPartialChartPushedU_ae_zero_on_chart_target_complement_support
    (I := I) (M := M) g α hu_h i j

end CanonicalDerivedChartBilinearH1ComplData
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/CanonicalDerivedData.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedH2Interior.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace DerivedChartBilinearH2Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartH2NonSmooth
open DifferentialGeometry.Analysis.Laplacian.CanonicalDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma thickening_mono_of_lt
    {α : Type*} [PseudoEMetricSpace α]
    {r r' : ℝ} (hr_lt : r < r') (K : Set α) :
    Metric.thickening r K ⊆ Metric.thickening r' K := by
  intro y hy
  refine Metric.mem_thickening_iff_infEDist_lt.mpr ?_
  have h := Metric.mem_thickening_iff_infEDist_lt.mp hy
  exact lt_of_lt_of_le h
    (ENNReal.ofReal_le_ofReal hr_lt.le)

private lemma self_subset_thickening_of_pos
    {α : Type*} [PseudoEMetricSpace α]
    {r : ℝ} (hr_pos : 0 < r) (K : Set α) :
    K ⊆ Metric.thickening r K :=
  Metric.self_subset_thickening hr_pos K


theorem derivedChartBilinear_memWkp_two_two_interior
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (l : Fin (Module.finrank ℝ E))
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ∃ Ω'' : Set EuclN,
      IsOpen Ω'' ∧
      IsCompact (closure Ω'') ∧
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α ∧
      chartImagePOUTsupport (I := I) (M := M) α ⊆ Ω'' ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        ((canonicalDerivedChartBilinearH1ComplData
          (I := I) (M := M) g α l hu_h).uChart) Ω'' := by
  classical
  set D : ChartBilinearH1ComplData (I := I) (M := M) g α :=
    canonicalDerivedChartBilinearH1ComplData (I := I) (M := M) g α l hu_h
    with hD_def
  set K_α : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  obtain ⟨R_α, hR_α_pos, hR_α_subset⟩ :=
    hK_α_compact.exists_cthickening_subset_open h_chart_open hK_α_in_chart
  set ε : ℝ := R_α / 16 with hε_def
  have hε_pos : 0 < ε := by positivity
  set R₀ : ℝ := ε with hR₀_def
  have hR₀_pos : 0 < R₀ := hε_pos
  set Ω'' : Set EuclN := Metric.thickening (2 * ε) K_α with hΩ''_def
  have hΩ''_open : IsOpen Ω'' := Metric.isOpen_thickening
  have h_two_ε_pos : 0 < 2 * ε := by positivity
  have hK_α_in_Ω'' : K_α ⊆ Ω'' :=
    self_subset_thickening_of_pos h_two_ε_pos K_α
  have h_closureΩ''_sub : closure Ω'' ⊆ Metric.cthickening (2 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_two_ε_in_chart : Metric.cthickening (2 * ε) K_α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (2 * ε) ≤ R_α := by change 2 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ''_in_chart :
      closure Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ''_sub.trans h_cthick_two_ε_in_chart
  have hΩ''_compact_closure : IsCompact (closure Ω'') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ''_sub
  have h_room : Metric.cthickening R₀ (closure Ω'') ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have h1 : Metric.cthickening R₀ (closure Ω'') ⊆
        Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) :=
      Metric.cthickening_subset_of_subset _ h_closureΩ''_sub
    have h2 : Metric.cthickening R₀ (Metric.cthickening (2 * ε) K_α) ⊆
        Metric.cthickening (R₀ + 2 * ε) K_α := by
      apply Metric.cthickening_cthickening_subset
      · positivity
      · positivity
    have h3 : Metric.cthickening (R₀ + 2 * ε) K_α ⊆
        Metric.cthickening R_α K_α := by
      have hle : R₀ + 2 * ε ≤ R_α := by
        change R_α / 16 + 2 * (R_α / 16) ≤ R_α; linarith
      exact Metric.cthickening_mono hle K_α
    exact ((h1.trans h2).trans h3).trans hR_α_subset
  set Ω' : Set EuclN := Metric.thickening (8 * ε) K_α with hΩ'_def
  have hΩ'_open : IsOpen Ω' := Metric.isOpen_thickening
  have h_eight_ε_pos : 0 < 8 * ε := by positivity
  have h_closureΩ'_sub : closure Ω' ⊆ Metric.cthickening (8 * ε) K_α := by
    refine closure_minimal (Metric.thickening_subset_cthickening _ _)
      Metric.isClosed_cthickening
  have h_cthick_eight_ε_in_chart : Metric.cthickening (8 * ε) K_α ⊆
      chartTargetEuclid (I := I) (M := M) α := by
    have hle : (8 * ε) ≤ R_α := by change 8 * (R_α / 16) ≤ R_α; linarith
    have h := Metric.cthickening_mono hle K_α
    exact h.trans hR_α_subset
  have h_closureΩ'_in_chart :
      closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    h_closureΩ'_sub.trans h_cthick_eight_ε_in_chart
  have hΩ'_compact_closure : IsCompact (closure Ω') :=
    hK_α_compact.cthickening.of_isClosed_subset isClosed_closure h_closureΩ'_sub
  set K_η : Set EuclN := Metric.cthickening (3 * ε) K_α with hK_η_def
  have hK_η_compact : IsCompact K_η := hK_α_compact.cthickening
  set Ω_η : Set EuclN := Metric.thickening (5 * ε) K_α with hΩ_η_def
  have hΩ_η_open : IsOpen Ω_η := Metric.isOpen_thickening
  have hK_η_in_Ω_η : K_η ⊆ Ω_η := by
    refine Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_α
  obtain ⟨δ_η, η, hδ_η_pos, hδ_η_sub_Ωη, hη_smooth, hη_support, hη_range,
      hη_one_on_cthick_K_η, hη_tsupp_in_Ω_η⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_η_compact hΩ_η_open hK_η_in_Ω_η
  obtain ⟨N, hN_pos, h_fderiv_eta⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_grad_bound_of_compactSupport_smooth
      hη_smooth hη_support
  have hN_nn : 0 ≤ N := hN_pos.le
  have hη_one_on_K_η : ∀ x ∈ K_η, η x = 1 := by
    intro x hx
    apply hη_one_on_cthick_K_η
    exact Metric.self_subset_cthickening _ hx
  have hΩ''_sub_K_η : Ω'' ⊆ K_η := by
    intro y hy
    have h1 : y ∈ Metric.cthickening (2 * ε) K_α :=
      Metric.thickening_subset_cthickening _ _ hy
    refine Metric.cthickening_mono (by linarith : (2 * ε) ≤ 3 * ε) K_α h1
  have hη_one_on_Ω'' : ∀ x ∈ Ω'', η x = 1 :=
    fun x hx => hη_one_on_K_η x (hΩ''_sub_K_η hx)
  have hη_in_Ω' : tsupport η ⊆ Ω' := by
    refine hη_tsupp_in_Ω_η.trans ?_
    rw [hΩ_η_def, hΩ'_def]
    exact thickening_mono_of_lt (by linarith) K_α
  have hh_support_in_Ω' : ∀ {h : ℝ}, |h| ≤ R₀ →
      Metric.cthickening |h| (tsupport η) ⊆ Ω' := by
    intro h hh
    have h_tsupp_in_cthick_5ε : tsupport η ⊆ Metric.cthickening (5 * ε) K_α := by
      refine hη_tsupp_in_Ω_η.trans ?_
      rw [hΩ_η_def]
      exact Metric.thickening_subset_cthickening _ _
    by_cases h_abs : |h| ≤ 0
    · have hh_zero : |h| = 0 := le_antisymm h_abs (abs_nonneg _)
      have hcth_zero : Metric.cthickening |h| (tsupport η) = tsupport η := by
        rw [hh_zero, Metric.cthickening_zero]
        exact (isClosed_tsupport η).closure_eq
      rw [hcth_zero]
      exact hη_in_Ω'
    · have h_abs_pos : 0 < |h| := not_le.mp h_abs
      have h1 : Metric.cthickening |h| (tsupport η) ⊆
          Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) :=
        Metric.cthickening_subset_of_subset _ h_tsupp_in_cthick_5ε
      have h2 : Metric.cthickening |h| (Metric.cthickening (5 * ε) K_α) ⊆
          Metric.cthickening (|h| + 5 * ε) K_α := by
        apply Metric.cthickening_cthickening_subset
        · exact h_abs_pos.le
        · positivity
      have h_le : |h| + 5 * ε < 8 * ε := by
        calc |h| + 5 * ε ≤ R₀ + 5 * ε := by linarith
          _ = ε + 5 * ε := by rw [hR₀_def]
          _ = 6 * ε := by ring
          _ < 8 * ε := by linarith
      have h3 : Metric.cthickening (|h| + 5 * ε) K_α ⊆ Ω' := by
        rw [hΩ'_def]
        exact Metric.cthickening_subset_thickening' (by linarith) h_le K_α
      exact (h1.trans h2).trans h3
  obtain ⟨MBound, hM_nn, h_uniform_bd⟩ :=
    uniform_diffQuot_weakPartial_bound
      (I := I) (M := M) (g := g) (α := α) D
      hη_smooth hη_support hη_range hN_nn h_fderiv_eta
      hΩ'_open h_closureΩ'_in_chart hΩ'_compact_closure
      hη_in_Ω' hR₀_pos hh_support_in_Ω' hη_one_on_Ω'' hΩ''_open.measurableSet
  have h_h2 :=
    exists_weak_second_partial_of_uniform_diffQuot_bound
      (I := I) (M := M) (g := g) (α := α) D
      hΩ''_open hΩ''_compact_closure hR₀_pos h_room
      hM_nn h_uniform_bd
  have h_uChart_memLp_vol_closureΩ'' :
      MemLp D.uChart 2 (volume.restrict (closure Ω'')) :=
    memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (I := I) (M := M)
      D.u_chart_memLp_weighted hΩ''_compact_closure
      hΩ''_compact_closure.isClosed.measurableSet h_closureΩ''_in_chart
  have h_uChart_memLp_vol_Ω'' :
      MemLp D.uChart 2 (volume.restrict Ω'') :=
    h_uChart_memLp_vol_closureΩ''.mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_memLp_Ω'' :
      ∀ i, MemLp (D.weakPartial i) 2 (volume.restrict Ω'') := by
    intro i
    have h := D.weak_partial_locally_memLp i (closure Ω'') hΩ''_compact_closure
      h_closureΩ''_in_chart
    exact h.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have h_dwp_weak_uChart_Ω'' :
      ∀ i, DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (D.weakPartial i) D.uChart Ω'' := by
    intro i
    have h_full : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) i
        (D.weakPartial i) D.uChart
        (chartTargetEuclid (I := I) (M := M) α) :=
      D.weak_partial_isWeakPartial i
    have hΩ''_in_chart : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
      fun y hy => h_closureΩ''_in_chart (subset_closure hy)
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ''_open hΩ''_in_chart h_full
  have h_uChart_memW1p_Ω'' :
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memLp_vol_Ω'', ?_⟩
    intro i
    exact ⟨D.weakPartial i, h_dwp_memLp_Ω'' i, h_dwp_weak_uChart_Ω'' i⟩
  have h_wp_i_memW1p_Ω'' : ∀ i,
      DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2 (D.weakPartial i) Ω'' := by
    intro i
    refine ⟨h_dwp_memLp_Ω'' i, ?_⟩
    intro k
    obtain ⟨g_ik, hg_ik_memLp, hg_ik_partial, _hg_ik_norm⟩ := h_h2 i k
    exact ⟨g_ik, hg_ik_memLp, hg_ik_partial⟩
  have h_uChart_memWkp_two_Ω'' :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart Ω'' := by
    refine ⟨h_uChart_memW1p_Ω'', ?_⟩
    intro i
    have h_chosen_partial : DeGiorgi.HasWeakPartialDeriv
        (d := Module.finrank ℝ E) i
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'') D.uChart Ω'' :=
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_isWeakPartial_of_mem
        h_uChart_memW1p_Ω'' i
    have h_chosen_local : MeasureTheory.LocallyIntegrable
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'') (volume.restrict Ω'') :=
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero_memLp_of_mem
        h_uChart_memW1p_Ω'' i).locallyIntegrable
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_dwp_local : MeasureTheory.LocallyIntegrable (D.weakPartial i)
        (volume.restrict Ω'') :=
      (h_dwp_memLp_Ω'' i).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_ae :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          2 i D.uChart Ω'' =ᵐ[volume.restrict Ω''] D.weakPartial i :=
      DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ''_open h_chosen_partial
        (h_dwp_weak_uChart_Ω'' i) h_chosen_local h_dwp_local
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p]
    exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemW1p_congr_ae
      hΩ''_open h_ae.symm).mp (h_wp_i_memW1p_Ω'' i)
  refine ⟨Ω'', hΩ''_open, hΩ''_compact_closure, h_closureΩ''_in_chart,
    hK_α_in_Ω'', ?_⟩
  exact h_uChart_memWkp_two_Ω''

end DerivedChartBilinearH2Interior
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/DiffChart/Differentiated/DerivedH2Interior.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThreeSmooth.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedMemWkpThreeSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.CanonicalDerivedChartBilinearH1ComplData
open DifferentialGeometry.Analysis.Laplacian.DerivedChartBilinearH2Interior
open DifferentialGeometry.Analysis.Laplacian.ChartPushedMemWkpThree
open DifferentialGeometry.Analysis.Laplacian.DiffChartChosenFirstPartial
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private theorem MemWkp_two_extend_via_cutoff
    (k : ℕ)
    {Ω Ω' K : Set EuclN}
    (hΩ_open : IsOpen Ω) (hΩ'_open : IsOpen Ω')
    (hΩ'_in_Ω : Ω' ⊆ Ω)
    (hK_compact : IsCompact K) (hK_in_Ω' : K ⊆ Ω')
    {u : EuclN → ℝ}
    (hu_local : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω')
    (hu_ae_zero : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ K)),
      u y = 0) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 u Ω := by
  classical
  obtain ⟨δ, η, hδ_pos, hδ_in_Ω', hη_smooth, hη_compact_support, hη_range,
    hη_one_on_cthick, hη_tsupp_in_Ω'⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
      (d := Module.finrank ℝ E) hK_compact hΩ'_open hK_in_Ω'
  obtain ⟨C, hC_nn, hη_bound⟩ :=
    Analysis.Sobolev.Euclidean.exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
      (d := Module.finrank ℝ E) hη_smooth hη_compact_support k
  have h_eta_u_in_Ω' : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 (fun x => η x * u x) Ω' :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.smul_smooth_bounded
      (d := Module.finrank ℝ E) k (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ'_open hη_smooth
      (fun j _hj x _hx => hη_bound x j _hj) hu_local
  have h_tsupp_prod_in_tsupp_eta : tsupport (fun x => η x * u x) ⊆ tsupport η := by
    refine closure_mono ?_
    intro x hx
    have hx_ne : η x * u x ≠ 0 := hx
    intro hx_eta_zero
    apply hx_ne
    rw [hx_eta_zero]
    ring
  have h_tsupp_prod_in_Ω' : tsupport (fun x => η x * u x) ⊆ Ω' :=
    h_tsupp_prod_in_tsupp_eta.trans hη_tsupp_in_Ω'
  have h_compactSupport_prod : HasCompactSupport (fun x => η x * u x) :=
    hη_compact_support.of_isClosed_subset (isClosed_tsupport _)
      h_tsupp_prod_in_tsupp_eta
  have h_eta_u_in_Ω : DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) k 2 (fun x => η x * u x) Ω :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.extend_zero
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      hΩ'_open hΩ_open hΩ'_in_Ω h_eta_u_in_Ω' h_tsupp_prod_in_Ω'
      h_compactSupport_prod
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hK_meas : MeasurableSet K := hK_compact.isClosed.measurableSet
  set U_K : Set EuclN := Metric.cthickening δ K with hU_K_def
  have hU_K_compact : IsCompact U_K := hK_compact.cthickening
  have hU_K_closed : IsClosed U_K := Metric.isClosed_cthickening
  have hU_K_meas : MeasurableSet U_K := hU_K_closed.measurableSet
  have hK_in_U_K : K ⊆ U_K := Metric.self_subset_cthickening _
  have hU_K_in_Ω' : U_K ⊆ Ω' := hδ_in_Ω'
  have hU_K_in_Ω : U_K ⊆ Ω := hU_K_in_Ω'.trans hΩ'_in_Ω
  have h_eta_u_ae_eq_u : (fun x => η x * u x) =ᵐ[(volume : Measure EuclN).restrict Ω] u := by
    have h_eq_on_U_K : (fun x => η x * u x) =ᵐ[(volume : Measure EuclN).restrict U_K] u := by
      refine (ae_restrict_iff' hU_K_meas).mpr ?_
      refine Filter.Eventually.of_forall fun x hx => ?_
      have hx_eta : η x = 1 := hη_one_on_cthick x hx
      change η x * u x = u x
      rw [hx_eta]; ring
    have h_diff_meas : MeasurableSet (Ω \ U_K) := hΩ_meas.diff hU_K_meas
    have h_K_in_U_K : Ω \ U_K ⊆ Ω \ K := by
      intro x hx
      exact ⟨hx.1, fun hxK => hx.2 (hK_in_U_K hxK)⟩
    have hu_ae_zero_diff : ∀ᵐ y ∂((volume : Measure EuclN).restrict (Ω \ U_K)),
        u y = 0 := by
      have h_abs : (volume : Measure EuclN).restrict (Ω \ U_K) ≪
          (volume : Measure EuclN).restrict (Ω \ K) :=
        MeasureTheory.Measure.absolutelyContinuous_of_le
          (MeasureTheory.Measure.restrict_mono h_K_in_U_K le_rfl)
      exact h_abs.ae_le hu_ae_zero
    have h_eq_on_diff : (fun x => η x * u x) =ᵐ[(volume : Measure EuclN).restrict (Ω \ U_K)] u := by
      filter_upwards [hu_ae_zero_diff] with x hx
      rw [hx]; ring
    have h_cover : Ω = U_K ∪ (Ω \ U_K) := by
      ext x; constructor
      · intro hx
        by_cases h : x ∈ U_K
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (hx | hx)
        · exact hU_K_in_Ω hx
        · exact hx.1
    have h_U_K_in_Ω : U_K ⊆ Ω := hU_K_in_Ω
    have hΩ_restrict_eq : (volume : Measure EuclN).restrict Ω =
        (volume : Measure EuclN).restrict (U_K ∪ (Ω \ U_K)) := by
      rw [← h_cover]
    rw [hΩ_restrict_eq]
    rw [MeasureTheory.Measure.restrict_union (Set.disjoint_sdiff_right) h_diff_meas]
    exact (MeasureTheory.ae_add_measure_iff).mpr ⟨h_eq_on_U_K, h_eq_on_diff⟩
  exact (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open
    h_eta_u_ae_eq_u).mp h_eta_u_in_Ω

theorem chartPushed_chosenFirstPartial_memWkp_two_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (i : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 2 2
      (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
          (I := I) (M := M) (chartAtlasPOU I M) α
          ((H1ComplToLp (I := I) (M := M) g u_h :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
        (chartTargetEuclid (I := I) (M := M) α))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set D : ChartBilinearH1ComplData (I := I) (M := M) g α :=
    canonicalDerivedChartBilinearH1ComplData (I := I) (M := M) g α i hu_h
    with hD_def
  obtain ⟨Ω'', hΩ''_open, hΩ''_compact_closure, hΩ''_in_chart, hK_in_Ω'',
    h_D_uChart_memWkp22_Ω''⟩ :=
    derivedChartBilinear_memWkp_two_two_interior (I := I) (M := M) g α i hu_h
  set K_α : Set EuclN := chartImagePOUTsupport (I := I) (M := M) α with hK_α_def
  have hK_α_compact : IsCompact K_α :=
    chartImagePOUTsupport_isCompact (I := I) (M := M) α
  have hK_α_in_chart : K_α ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImagePOUTsupport_subset_target (I := I) (M := M) α
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hΩ''_in_chart' : Ω'' ⊆ chartTargetEuclid (I := I) (M := M) α :=
    subset_trans subset_closure hΩ''_in_chart
  have h_D_uChart_eq_base : D.uChart =
      (chartBilinearH1ComplDataOfLaplacianDomain (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1
          hu_h)).weakPartial i := by
    rfl
  have h_D_uChart_ae_zero_off_K_α :
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \ K_α)),
        D.uChart y = 0 := by
    rw [h_D_uChart_eq_base]
    exact base_weak_partial_ae_zero_off_chart_image_pou_tsupport (I := I) (M := M) g α
      (laplacianDomainPow_succ_subset_laplacianDomain
        (I := I) (M := M) g 1 hu_h) i
  have h_D_uChart_memWkp22_chart :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2 D.uChart
        (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp_two_extend_via_cutoff (E := E) 2
      h_chart_open hΩ''_open hΩ''_in_chart' hK_α_compact hK_in_Ω''
      h_D_uChart_memWkp22_Ω'' h_D_uChart_ae_zero_off_K_α
  have h_D_uChart_ae_eq_chosen :
      D.uChart =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i := by
    have h_eq : D.uChart = (((chartPushedWeakPartialLp (I := I) (M := M) g α i
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h
       ) : EuclN → ℝ)) := by
      rw [h_D_uChart_eq_base]
      exact
        chartBilinearH1ComplData_of_laplacianDomain_weak_partial_def
        (I := I) (M := M) g α
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h) i
    rw [h_eq]
    exact chartPushedWeakPartialLp_ae_eq_chosenFirstPartial_on_chartTarget
      (I := I) (M := M) g α hu_h i
  have h_chosenFirst_memWkp22 :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) 2 2
        (chartPushedChosenFirstPartial (I := I) (M := M) g α u_h i)
        (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_chart_open
      h_D_uChart_ae_eq_chosen).mp h_D_uChart_memWkp22_chart
  exact h_chosenFirst_memWkp22

theorem chartPushed_memWkp_three_two_of_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) 3 2
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed
        (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ))
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := by
  refine chartPushed_memWkp_three_two_of_chosen_partials_memWkp_two_two
    (I := I) (M := M) g α hu_h ?_
  intro i
  exact chartPushed_chosenFirstPartial_memWkp_two_two
    (I := I) (M := M) g α hu_h i

end ChartPushedMemWkpThreeSmooth
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/ChartPushed/MemWkpThreeSmooth.lean ======
