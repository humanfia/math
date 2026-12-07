-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/GradientFormula.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Identities.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Geometry.Operator.DirectionalDerivative
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Analysis.Integration.Measure.Family.Decomposition
import Submission.DG.Analysis.Integration.Measure.Family.VolumeVariation
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Operator.Laplacian.Basic
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.Support
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/GradientFormula.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private instance tangentSpace_finiteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma metricFlatLinear_finrank_eq (x : M) :
    Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (TangentSpace I x →ₗ[ℝ] ℝ) :=
  Subspace.dual_finrank_eq.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma hasMFDerivAt_rexp
    {f : M → ℝ} {x : M} {f' : TangentSpace I x →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℝ) f x f') :
    HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (f y)) x
      (Real.exp (f x) • f') := by
  have hexp := (Real.hasDerivAt_exp (f x)).hasFDerivAt.hasMFDerivAt
  refine (hexp.comp x hf).congr_mfderiv ?_
  ext v
  change f' v * Real.exp (f x) = Real.exp (f x) * f' v
  exact mul_comm _ _


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma mfderiv_exp_neg_toLinearMap
    {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    (mfderiv I 𝓘(ℝ, ℝ) (fun y : M => Real.exp (-(f y))) x).toLinearMap =
      (-Real.exp (-(f x))) •
        (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap := by
  ext v
  have hv := congrArg (fun L => L v)
    (hasMFDerivAt_rexp (I := I) hf.hasMFDerivAt.neg).mfderiv
  apply hv.trans
  change Real.exp (-(f x)) *
      (-(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)) =
    -Real.exp (-(f x)) *
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)
  ring


lemma gradFun_exp_neg
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradFun (I := I) g (fun y : M => Real.exp (-(f y))) x =
      (-Real.exp (-(f x))) • gradFun (I := I) g f x := by
  unfold gradFun metricSharp
  rw [mfderiv_exp_neg_toLinearMap (I := I) hf]
  exact LinearEquiv.map_smul
    (metricFlatMap (I := I) g x).symm
    (-Real.exp (-(f x)))
    (mfderiv I 𝓘(ℝ, ℝ) f x).toLinearMap

private lemma chartGramMatrixOnE_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : E =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) i j)
      (extChartAt I α).target := by
  have hbase : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α i j
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hsubset : (extChartAt I α).target ⊆
      (extChartAt I α).symm ⁻¹'
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro y hy
    have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((fun x : M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target := hbase.comp hsymm hsubset
  exact hcomp.contDiffOn

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_line_of_differentiableAt
    {F : E → ℝ} {y₀ : E} (v : E)
    (hF : DifferentiableAt ℝ F y₀) :
    HasDerivAt (fun t : ℝ => F (y₀ + t • v))
      (fderiv ℝ F y₀ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
    have hscale : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (x := (0 : ℝ))).smul_const v
    have hsum : HasDerivAt (fun t : ℝ => y₀ + t • v) (0 + v) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (c := y₀)).add hscale
    simpa using hsum
  have hcomp :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by rfl)

lemma chartInvGramMatrix_symm
    (g : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    chartInvGramMatrix (I := I) g α x j i =
      chartInvGramMatrix (I := I) g α x i j := by
  have hherm :
      (chartInvGramMatrix (I := I) g α x).IsHermitian := by
    unfold chartInvGramMatrix
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α x).inv
  simpa using hherm.apply i j

private lemma chartGramMatrixOnE_partial_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (p i j : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (fun z : E =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) j i) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (fun z : E =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) i j) y := by
  congr 2
  funext z
  have h := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α ((extChartAt I α).symm z)
  simpa using h.apply i j

private lemma trace_invGram_mul_partialGram
    (g : SmoothRiemannianMetric I M) (α x : M)
    (p : Fin (Module.finrank ℝ E)) (y : E) :
    Matrix.trace
        (chartInvGramMatrix (I := I) g α x *
          Matrix.of (fun i j : Fin (Module.finrank ℝ E) =>
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
              (fun z : E =>
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) i j) y))
      =
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x i j *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
            (fun z : E =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) i j) y := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  calc
    (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i j *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
              (fun z : E =>
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) j i) y)
        =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i j *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
              (fun z : E =>
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm z) i j) y := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [chartGramMatrixOnE_partial_symm (I := I) g α p i j y]
    _ = _ := rfl

theorem chartDensityOnE_partial_div_eq_half_trace_invGram_partialGram
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (p : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartDensityOnE (I := I) g x) (extChartAt I x x) /
        chartDensityOnE (I := I) g x (extChartAt I x x)
      =
    (1 / 2 : ℝ) *
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x i j *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
              (fun y : E =>
                DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
              (extChartAt I x x) := by
  classical
  let y₀ : E := extChartAt I x x
  let v : E := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p
  let Gline : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm (y₀ + t • v))
  let Gprime : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (fun y : E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j) y₀
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target := by
    simp [y₀]
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target (I := I) x).mem_nhds hy₀_target
  have hsymm_y₀ : (extChartAt I x).symm y₀ = x := by
    simp [y₀]
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hρ_pos : 0 < chartDensityOnE (I := I) g x y₀ := by
    simpa [chartDensityOnE, y₀, hsymm_y₀] using
      chartDensity_pos (I := I) g x hxbase
  have hρ_ne : chartDensityOnE (I := I) g x y₀ ≠ 0 := ne_of_gt hρ_pos
  have hρ_diff : DifferentiableAt ℝ (chartDensityOnE (I := I) g x) y₀ := by
    have hsmooth : ContDiffOn ℝ ∞ (chartDensityOnE (I := I) g x)
        (extChartAt I x).target :=
      chartDensityOnE_contDiffOn (I := I) g x
    exact ((hsmooth y₀ hy₀_target).contDiffAt htarget_nhd).differentiableAt
      (by simp)
  have hρ_line : HasDerivAt
      (fun t : ℝ => chartDensityOnE (I := I) g x (y₀ + t • v))
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartDensityOnE (I := I) g x) y₀) 0 := by
    simpa [DifferentialGeometry.Tensor.Coordinates.partialDeriv, v] using
      hasDerivAt_line_of_differentiableAt (E := E)
        (F := chartDensityOnE (I := I) g x) (y₀ := y₀) v hρ_diff
  have hEntries : ∀ i j : Fin (Module.finrank ℝ E),
      HasDerivAt (fun t : ℝ => Gline t i j) (Gprime i j) 0 := by
    intro i j
    have hentry_diff : DifferentiableAt ℝ
        (fun y : E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
        y₀ := by
      have hsmooth : ContDiffOn ℝ ∞
          (fun y : E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
          (extChartAt I x).target :=
        chartGramMatrixOnE_entry_contDiffOn (I := I) g x i j
      exact ((hsmooth y₀ hy₀_target).contDiffAt htarget_nhd).differentiableAt
        (by simp)
    simpa [Gline, Gprime, DifferentialGeometry.Tensor.Coordinates.partialDeriv, v] using
      hasDerivAt_line_of_differentiableAt (E := E)
        (F := fun y : E =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
        (y₀ := y₀) v hentry_diff
  have hpos_det : 0 < (Gline 0).det := by
    simpa [Gline, y₀, v, hsymm_y₀] using
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) g x hxbase
  have hjac := hasDerivAt_sqrt_det_eq_half_trace_inv_mul
    (G := Gline) (G' := Gprime) (t := (0 : ℝ)) hEntries hpos_det
  have hjacρ : HasDerivAt
      (fun t : ℝ => chartDensityOnE (I := I) g x (y₀ + t • v))
      ((1 / 2 : ℝ) *
        Matrix.trace ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ * Gprime) *
          chartDensityOnE (I := I) g x y₀) 0 := by
    simpa [Gline, Gprime, chartDensityOnE, chartDensity, y₀, v, hsymm_y₀] using hjac
  have hderiv :
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartDensityOnE (I := I) g x) y₀ =
        ((1 / 2 : ℝ) *
          Matrix.trace ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ * Gprime) *
            chartDensityOnE (I := I) g x y₀) :=
    hρ_line.unique hjacρ
  have htrace :
      Matrix.trace ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ * Gprime) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x i j *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
                (fun y : E =>
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
                y₀ := by
    simpa [Gprime, chartInvGramMatrix] using
      trace_invGram_mul_partialGram (I := I) (M := M) g x x p y₀
  calc
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartDensityOnE (I := I) g x) (extChartAt I x x) /
        chartDensityOnE (I := I) g x (extChartAt I x x)
        = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartDensityOnE (I := I) g x) y₀ /
            chartDensityOnE (I := I) g x y₀ := by rfl
    _ = ((1 / 2 : ℝ) *
          Matrix.trace ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ * Gprime) *
            chartDensityOnE (I := I) g x y₀) /
          chartDensityOnE (I := I) g x y₀ := by rw [hderiv]
    _ = (1 / 2 : ℝ) *
          Matrix.trace ((DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ * Gprime) := by
      field_simp [hρ_ne]
    _ = (1 / 2 : ℝ) *
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x i j *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
                (fun y : E =>
                  DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x ((extChartAt I x).symm y) i j)
                (extChartAt I x x) := by
      rw [htrace]

private lemma gradChartCoeff_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (gradChartCoeff (I := I) g α f i)
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) := by
  classical
  refine contMDiffOn_finsetSum (fun j _ => ?_)
  refine ContMDiffOn.mul ?_ ?_
  · have h1 : ContMDiffOn I 𝓘(ℝ) ∞
        (fun x => chartInvGramMatrix (I := I) g α x i j)
        (trivializationAt E (TangentSpace I) α).baseSet :=
      chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j
    refine h1.mono ?_
    intro x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have := hx.1
    rw [extChartAt_source_eq_chartAt_source (I := I)] at this
    exact this
  · have hpartial : ContDiffOn ℝ ∞
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α f))
        (interior (extChartAt I α).target) := by
      have hbase : ContDiffOn ℝ ∞
          (scalarOnE (I := I) α f) (extChartAt I α).target :=
        scalarOnE_contDiffOn (I := I) α hf
      have hbase_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
          (interior (extChartAt I α).target) := hbase.mono interior_subset
      have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (scalarOnE (I := I) α f))
          (interior (extChartAt I α).target) :=
        hbase_int.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
      have hconst : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          (interior (extChartAt I α).target) := contDiffOn_const
      exact hfderiv.clm_apply hconst
    have hpartialM : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (scalarOnE (I := I) α f))
        (interior (extChartAt I α).target) := hpartial.contMDiffOn
    have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
        (chartAt H α).source := contMDiffOn_extChartAt
    have hchart' : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
        ((extChartAt I α).source ∩
          (extChartAt I α) ⁻¹' interior (extChartAt I α).target) := by
      refine hchart.mono ?_
      intro x hx
      have h1 : x ∈ (extChartAt I α).source := hx.1
      rw [extChartAt_source_eq_chartAt_source (I := I)] at h1
      exact h1
    have hsubset : (extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target ⊆
          (extChartAt I α : M → E) ⁻¹' interior (extChartAt I α).target :=
      fun _ hx => hx.2
    exact hpartialM.comp hchart' hsubset

private lemma gradChartLocal_contMDiffOn_total
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (gradChartLocal (I := I) g α f x))
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) := by
  classical
  have hcoeff : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (gradChartCoeff (I := I) g α f i)
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) :=
    fun i => gradChartCoeff_contMDiffOn (I := I) g α hf i
  have hbasis : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) := by
    intro i
    refine (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α i).mono ?_
    intro x hx
    rw [trivializationAt_baseSet_eq_chartAt_source]
    have := hx.1
    rw [extChartAt_source_eq_chartAt_source (I := I)] at this
    exact this
  have hsmul : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (gradChartCoeff (I := I) g α f i x • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) := by
    intro i
    exact (hcoeff i).smul_section (hbasis i)
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (∑ i, gradChartCoeff (I := I) g α f i x •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) :=
    ContMDiffOn.sum_section (fun i _ => hsmul i)
  exact hsum

private lemma gradChartLocal_contMDiffOn_total_baseSet [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (gradChartLocal (I := I) g α f x))
      (chartAt H α).source := by
  refine (gradChartLocal_contMDiffOn_total (I := I) g α hf).mono ?_
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  · rw [show (extChartAt I α : M → E) ⁻¹' interior (extChartAt I α).target =
          (extChartAt I α : M → E) ⁻¹' (extChartAt I α).target from ?_]
    · exact (extChartAt I α).map_source
        (by rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx)
    · congr 1
      exact (isOpen_extChartAt_target (I := I) α).interior_eq


theorem tangentSectionAction_grad_g_eq_inner [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tangentSectionAction (I := I) X f x =
      g.inner x (X x)
        ((gradG (I := I) g ⟨_, hf⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
  exact tangentSectionAction_eq_inner_grad_g (I := I) g
    (⟨f, hf⟩ : C^∞⟮I, M; ℝ⟯) X x

end DifferentialGeometry.Integral.DivergenceTheorem
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/GradientFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Identities.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private theorem contMDiff_exp_neg {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (-f x)) := by
  simpa only [Function.comp_def] using Real.contDiff_exp.contMDiff.comp hf.neg

theorem green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hh_support : HasCompactSupport h) :
    ∫ x, g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hh⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * ΔG (I := I) g ⟨_, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG (I := I) g ⟨_, hh⟩ with hX_def
  have hX_cs : HasCompactSupport X := hasCompactSupport_grad_g (I := I) g ⟨_, hh⟩ hh_support
  have h_ibp := integral_tangentSectionAction_eq_neg_integral_smul_divergence
    (I := I) g hf X hX_cs
  have hLHS_eq : ∀ x : M,
      tangentSectionAction (I := I) X f x =
        g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hh⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    intro x
    let fb : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
    change tangentSectionAction (I := I) X (⇑fb) x =
      g.inner x ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨_, hh⟩ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
    rw [tangentSectionAction_eq_inner_grad_g (I := I) g fb X x]
    change g.inner x (X x) ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      g.inner x ((gradG (I := I) g fb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) (X x)
    exact g.symm x _ _
  have hRHS_eq : ∀ x : M,
      f x * divergenceG (I := I) g X x = f x * ΔG (I := I) g ⟨_, hh⟩ x := by
    intro x
    rfl
  have hLHS_int : ∫ x, tangentSectionAction (I := I) X f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hh⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hLHS_eq)
  have hRHS_int : ∫ x, f x * divergenceG (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f x * ΔG (I := I) g ⟨_, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hRHS_eq)
  rw [← hLHS_int, h_ibp, hRHS_int]

theorem green_second_identity_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport h) :
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  let gradF : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨f, hf⟩
  let gradH : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradG (I := I) g ⟨h, hh⟩
  let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothSmul (I := I) f hf gradH
  let Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothSmul (I := I) (-h) hh.neg gradF
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := X + Y
  have hXY_cs : HasCompactSupport X ∧ HasCompactSupport Y := by
    rcases hsupp with hf_cs | hh_cs
    · have hgradF_cs : HasCompactSupport gradF := by
        simpa [gradF] using hasCompactSupport_grad_g (I := I) g ⟨f, hf⟩ hf_cs
      constructor
      · change HasCompactSupport
          (f • (gradH : (x : M) → TangentSpace I x))
        exact hf_cs.smul_right
      · change HasCompactSupport
          ((-h) • (gradF : (x : M) → TangentSpace I x))
        exact hgradF_cs.smul_left
    · have hgradH_cs : HasCompactSupport gradH := by
        simpa [gradH] using hasCompactSupport_grad_g (I := I) g ⟨h, hh⟩ hh_cs
      constructor
      · change HasCompactSupport
          (f • (gradH : (x : M) → TangentSpace I x))
        exact hgradH_cs.smul_left
      · change HasCompactSupport
          ((-h) • (gradF : (x : M) → TangentSpace I x))
        exact hh_cs.neg.smul_right
  have hZ_cs : HasCompactSupport Z := by
    change HasCompactSupport
      ((X : (x : M) → TangentSpace I x) +
        (Y : (x : M) → TangentSpace I x))
    exact hXY_cs.1.add hXY_cs.2
  have hact_f (x : M) :
      tangentSectionAction (I := I) gradH f x =
        g.inner x (gradH x) (gradF x) := by
    simpa [gradF] using
      tangentSectionAction_eq_inner_grad_g (I := I) g ⟨f, hf⟩ gradH x
  have hact_neg_h (x : M) :
      tangentSectionAction (I := I) gradF (-h) x =
        -g.inner x (gradF x) (gradH x) := by
    have hhx : MDifferentiableAt I 𝓘(ℝ, ℝ) h x :=
      hh.mdifferentiable (by simp) x
    have hmf :
        mfderiv I 𝓘(ℝ, ℝ) (-h) x = -mfderiv I 𝓘(ℝ, ℝ) h x := by
      exact hhx.hasMFDerivAt.neg.mfderiv
    have hneg :
        tangentSectionAction (I := I) gradF (-h) x =
          -tangentSectionAction (I := I) gradF h x := by
      change mfderiv I 𝓘(ℝ, ℝ) (-h) x (gradF x) =
        -(mfderiv I 𝓘(ℝ, ℝ) h x (gradF x))
      rw [hmf]
      rfl
    rw [hneg]
    congr 1
    simpa [gradH] using
      tangentSectionAction_eq_inner_grad_g (I := I) g ⟨h, hh⟩ gradF x
  have hdiv (x : M) :
      divergenceG (I := I) g Z x =
        f x * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨f, hf⟩ x := by
    change divergenceG (I := I) g (X + Y) x = _
    rw [divergence_g_add (I := I) g X Y x]
    change
      divergenceG (I := I) g (smoothSmul (I := I) f hf gradH) x +
          divergenceG (I := I) g (smoothSmul (I := I) (-h) hh.neg gradF) x = _
    rw [divergence_g_smoothSmul (I := I) g f hf gradH x]
    rw [divergence_g_smoothSmul (I := I) g (-h) hh.neg gradF x]
    rw [hact_f x, hact_neg_h x]
    change
      f x * ΔG (I := I) g ⟨h, hh⟩ x + g.inner x (gradH x) (gradF x) +
          (-h x * ΔG (I := I) g ⟨f, hf⟩ x -
            g.inner x (gradF x) (gradH x)) =
        f x * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨f, hf⟩ x
    rw [g.symm x (gradH x) (gradF x)]
    ring
  calc
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, divergenceG (I := I) g Z x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      exact integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (hdiv x).symm))
    _ = 0 := integral_divergence_eq_zero_of_hasCompactSupport (I := I) g Z hZ_cs

theorem green_second_integral_smul_laplacian_sub_eq_zero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, (f x * ΔG (I := I) g ⟨_, hh⟩ x - h x * ΔG (I := I) g ⟨_, hf⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  exact green_second_identity_of_hasCompactSupport (I := I) g hf hh
    (Or.inl (HasCompactSupport.of_compactSpace f))

theorem expNegWeightedGreen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f q : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x *
        ΔG (I := I) g
          ⟨fun x : M => Real.exp (-(f x)),
            contMDiff_exp_neg hf⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let expNeg : M → ℝ := fun x => Real.exp (-(f x))
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    exact contMDiff_exp_neg hf
  have hgreen := green_second_integral_smul_laplacian_sub_eq_zero
    (I := I) g (f := expNeg) (h := q) hexp hq
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hΔq_cont : Continuous (ΔG (I := I) g ⟨_, hq⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨_, hq⟩).continuous
  have hΔexp_cont : Continuous (ΔG (I := I) g ⟨_, hexp⟩) :=
    (Δ_g_contMDiff (I := I) g ⟨_, hexp⟩).continuous
  have hexp_cont : Continuous expNeg := hexp.continuous
  have hq_cont : Continuous q := hq.continuous
  have h_int_expΔq :
      Integrable (fun x : M => expNeg x * ΔG (I := I) g ⟨_, hq⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => expNeg x * ΔG (I := I) g ⟨_, hq⟩ x) :=
      hexp_cont.mul hΔq_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_qΔexp :
      Integrable (fun x : M => q x * ΔG (I := I) g ⟨_, hexp⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => q x * ΔG (I := I) g ⟨_, hexp⟩ x) :=
      hq_cont.mul hΔexp_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzero :
      ∫ x, expNeg x * ΔG (I := I) g ⟨_, hq⟩ x -
          q x * ΔG (I := I) g ⟨_, hexp⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    simpa [expNeg] using hgreen
  rw [integral_sub h_int_expΔq h_int_qΔexp] at hzero
  have h_eq :
      ∫ x, expNeg x * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x * ΔG (I := I) g ⟨_, hexp⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    linarith
  simpa [expNeg] using h_eq

theorem expNegLap
    [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    ΔG (I := I) g
        ⟨fun x : M => Real.exp (-(f x)),
          contMDiff_exp_neg hf⟩ x =
      Real.exp (-(f x)) *
        (-ΔG (I := I) g ⟨_, hf⟩ x +
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)) := by
  classical
  let expNeg : M → ℝ := fun y => Real.exp (-(f y))
  let phi : M → ℝ := fun y => -expNeg y
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    exact contMDiff_exp_neg hf
  have hphi : ContMDiff I 𝓘(ℝ, ℝ) ∞ phi := by
    simpa [phi] using hexp.neg
  let expNegMap : C^∞⟮I, M; ℝ⟯ := ⟨expNeg, hexp⟩
  let fMap : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  have hsection :
      (gradG (I := I) g expNegMap :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
        smoothSmul (I := I) phi hphi (gradG (I := I) g fMap) := by
    ext y
    rw [grad_g_apply, smoothSmul_apply, grad_g_apply]
    change gradFun (I := I) g (fun y : M => Real.exp (-(f y))) y =
      phi y • gradFun (I := I) g f y
    dsimp [phi, expNeg]
    exact gradFun_exp_neg (I := I) g (hf.mdifferentiable (by simp) y)
  have hactExp := tangentSectionAction_grad_g_eq_inner
    (I := I) g hexp (gradG (I := I) g fMap) x
  rw [hsection] at hactExp
  have hactPhi :
      tangentSectionAction (I := I) (gradG (I := I) g fMap) phi x =
        Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g fMap :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    have hneg :
        tangentSectionAction (I := I) (gradG (I := I) g fMap) phi x =
          -tangentSectionAction (I := I) (gradG (I := I) g fMap) expNeg x := by
      have hmdiff_exp : MDifferentiableAt I 𝓘(ℝ, ℝ) expNeg x :=
        hexp.mdifferentiable (by simp) x
      have hmf :
          mfderiv I 𝓘(ℝ, ℝ) phi x =
            -mfderiv I 𝓘(ℝ, ℝ) expNeg x := by
        dsimp [phi]
        change mfderiv I 𝓘(ℝ, ℝ) (-expNeg) x = -mfderiv I 𝓘(ℝ, ℝ) expNeg x
        exact hmdiff_exp.hasMFDerivAt.neg.mfderiv
      change mfderiv I 𝓘(ℝ, ℝ) phi x
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        -(mfderiv I 𝓘(ℝ, ℝ) expNeg x
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      rw [hmf]
      rfl
    rw [hneg, hactExp]
    rw [smoothSmul_apply, grad_g_apply]
    dsimp [phi, expNeg]
    simp [smul_eq_mul]
  change divergenceG (I := I) g
      (gradG (I := I) g expNegMap) x =
    Real.exp (-(f x)) *
      (-divergenceG (I := I) g (gradG (I := I) g fMap) x +
        g.inner x ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g fMap :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
  rw [hsection]
  rw [divergence_g_smoothSmul (I := I) g phi hphi (gradG (I := I) g fMap) x]
  rw [hactPhi]
  simp [phi, expNeg]
  ring

theorem expNegGreen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f q : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hq⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, q x *
        (Real.exp (-(f x)) *
          (-ΔG (I := I) g ⟨_, hf⟩ x +
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [expNegWeightedGreen (I := I) g hf hq]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro x
  change q x *
      ΔG (I := I) g
        ⟨fun x : M => Real.exp (-(f x)),
          contMDiff_exp_neg hf⟩ x =
    q x *
      (Real.exp (-(f x)) *
        (-ΔG (I := I) g ⟨_, hf⟩ x +
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)))
  rw [expNegLap (I := I) g hf x]

theorem expNegLap_eq_gradSq
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, Real.exp (-(f x)) *
        g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g ⟨_, hf⟩ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let expNeg : M → ℝ := fun x => Real.exp (-(f x))
  have hexp : ContMDiff I 𝓘(ℝ, ℝ) ∞ expNeg := by
    exact contMDiff_exp_neg hf
  have hgreen :=
    green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := I) g (f := expNeg) (h := f) hexp hf
      (HasCompactSupport.of_compactSpace f)
  have hleft :
      ∫ x, g.inner x ((gradG (I := I) g ⟨_, hexp⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, -(Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro x
    have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
      hf.mdifferentiable (by simp) x
    change
      g.inner x ((gradG (I := I) g ⟨_, hexp⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) g ⟨_, hf⟩ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        -(Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
    rw [grad_g_apply (I := I) g ⟨_, hexp⟩ x, grad_g_apply (I := I) g ⟨_, hf⟩ x]
    dsimp [expNeg]
    change
      g.inner x (gradFun (I := I) g (fun y : M => Real.exp (-(f y))) x)
          (gradFun (I := I) g f x) =
        -(Real.exp (-(f x)) *
          g.inner x (gradFun (I := I) g f x)
            (gradFun (I := I) g f x))
    rw [gradFun_exp_neg (I := I) g hfx]
    rw [map_smul]
    rw [smul_apply]
    rw [smul_eq_mul]
    ring_nf
  have hneg :
      -∫ x, Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        -∫ x, Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa [integral_neg, expNeg] using hleft.symm.trans hgreen
  exact (neg_injective hneg).symm

theorem expNegIBP
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hlap :
      Integrable (fun x : M =>
        Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x)
        (riemannianVolumeMeasure (I := I) (M := M) g))
    (hgrad :
      Integrable (fun x : M =>
        Real.exp (-(f x)) *
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
        (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x, Real.exp (-(f x)) *
        (ΔG (I := I) g ⟨_, hf⟩ x -
          g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
            ((gradG (I := I) g ⟨_, hf⟩ :
              Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  have hbase := expNegLap_eq_gradSq (I := I) g hf
  have hpoint :
      (fun x : M =>
        Real.exp (-(f x)) *
          (ΔG (I := I) g ⟨_, hf⟩ x -
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x))) =
      fun x : M =>
        Real.exp (-(f x)) * ΔG (I := I) g ⟨_, hf⟩ x -
          Real.exp (-(f x)) *
            g.inner x ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
              ((gradG (I := I) g ⟨_, hf⟩ :
                Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) := by
    funext x
    ring
  rw [hpoint]
  rw [integral_sub hlap hgrad]
  rw [hbase, sub_self]

theorem laplacian_integral_eq_zero
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ∫ x, ΔG (I := I) g ⟨h, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 : ℝ)) := contMDiff_const
  have hgreen := green_second_integral_smul_laplacian_sub_eq_zero g hf hh
  have hΔf : ∀ x, ΔG (I := I) g ⟨fun _ : M => (1 : ℝ), hf⟩ x = 0 := by
    intro x
    exact Δ_g_const (I := I) g (c := 1) x
  have hpointwise : ∀ x : M,
      (1 : ℝ) * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨fun _ : M => (1 : ℝ), hf⟩ x =
        ΔG (I := I) g ⟨h, hh⟩ x := by
    intro x
    rw [hΔf x]
    ring
  calc
    (∫ x, ΔG (I := I) g ⟨h, hh⟩ x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, ((1 : ℝ) * ΔG (I := I) g ⟨h, hh⟩ x -
          h x * ΔG (I := I) g ⟨fun _ : M => (1 : ℝ), hf⟩ x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => (hpointwise x).symm)
    _ = 0 := hgreen

end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Green/Identities.lean ======
