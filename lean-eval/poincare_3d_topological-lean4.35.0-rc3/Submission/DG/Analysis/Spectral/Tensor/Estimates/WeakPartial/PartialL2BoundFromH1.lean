-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundFromH1.lean, DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/WeakPartial/PartialL2BoundFromH1.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.IntrinsicL2Bridge
import Submission.DG.Analysis.Spectral.Tensor.Variational.H1Compl
import Submission.DG.Analysis.Spectral.Tensor.Variational.PreHilbert
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
import Submission.DG.Analysis.Integration.L2.SmoothSections.PreHilbert
import Submission.DG.Analysis.Spectral.Tensor.Estimates.WeakPartial.ChosenWeakPartialFderivBridge
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.ComponentNormBound

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundFromH1.lean ======
section



noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma abs_pou_mul_le_abs_local
    (β : M) (u : M → ℝ) (x : M) :
    |((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x| ≤ |u x| := by
  rw [abs_mul]
  have hρ_nn : 0 ≤ ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).nonneg β x
  have hρ_le : ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≤ 1 :=
    (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M).le_one β x
  have hρ_abs_le_one : |((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) x| ≤ 1 := by
    rw [abs_of_nonneg hρ_nn]; exact hρ_le
  calc |((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x| * |u x|
      ≤ 1 * |u x| := by gcongr
    _ = |u x| := one_mul _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem eLpNorm_chartPushed_le_const_mul_eLpNorm_riemannianVolumeMeasure_uniform
    (g : SmoothRiemannianMetric I M) (β : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : M → ℝ) (_hu_meas : Measurable u),
        eLpNorm
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β u) 2
            ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) β)) ≤
          ENNReal.ofReal C *
            eLpNorm u 2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set ρ : C^∞⟮I, M; ℝ⟯ :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU I M β with hρ_def
  set Kβ : Set M := tsupport ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hKβ_def
  have hKβ_compact : IsCompact Kβ := (isClosed_tsupport _).isCompact
  have hKβ_sub : Kβ ⊆ (chartAt H β).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M β
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by decide
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    eLpNorm_chartPushedRaw_le_const_mul_eLpNorm_riemannianMeasure_uniform_of_subset
      (I := I) (M := M) g β hKβ_compact hKβ_sub hp_one hp_top
  refine ⟨C, hC_pos.le, ?_⟩
  intro u hu_meas
  set f : M → ℝ := fun x : M => ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x with hf_def
  have hρ_cont : Continuous ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (ρ.contMDiff).continuous
  have hf_meas : Measurable f := hρ_cont.measurable.mul hu_meas
  have hf_support : tsupport f ⊆ Kβ := by
    have h_eq : f = (fun x : M => ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x • u x) := by
      funext x; rfl
    rw [h_eq]
    exact tsupport_smul_subset_left
      (f := fun x : M => ((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) (g := u)
  have h_raw_bound := hC_bound (u := f) hf_meas hf_support
  rw [show DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
        = DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g from rfl]
    at h_raw_bound
  have h_ae :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed_eq_chartPushedRaw_pou_ae
      (I := I) (M := M)
      (ρ := DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)
      β u
  rw [eLpNorm_congr_ae h_ae]
  refine h_raw_bound.trans ?_
  gcongr
  refine eLpNorm_mono (f := f) (g := u) hf_meas.aestronglyMeasurable ?_
  intro x
  have h_norm_f : ‖f x‖ = |((ρ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * u x| := Real.norm_eq_abs _
  have h_norm_u : ‖u x‖ = |u x| := Real.norm_eq_abs _
  rw [h_norm_f, h_norm_u]
  exact abs_pou_mul_le_abs_local (I := I) (M := M) β u x

private lemma coe_nnnorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X]
    (x : X) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
  rw [show ((‖x‖₊ : ℝ≥0∞)) = ‖x‖ₑ from (enorm_eq_nnnorm x).symm,
    ← ofReal_norm x]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma ofReal_tensorL2Norm_toFun_eq_nnnorm_toCcTensor
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    ENNReal.ofReal (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun) =
      (‖S.toCcTensor‖₊ : ℝ≥0∞) := by
  have h_norm_eq :
      ‖S.toCcTensor‖ = tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun :=
    SmoothCcTensor.norm_def (I := I) (M := M) S.toCcTensor
  rw [← h_norm_eq, ← coe_nnnorm_eq_ofReal_norm]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma nnnorm_toCcTensor_le_nnnorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) :
    (‖S.toCcTensor‖₊ : ℝ≥0∞) ≤ (‖S‖₊ : ℝ≥0∞) := by
  have h_real : ‖S.toCcTensor‖ ≤ ‖S‖ :=
    SmoothCcTensorH1.l2Norm_le_h1Norm (I := I) (M := M) S
  rw [coe_nnnorm_eq_ofReal_norm, coe_nnnorm_eq_ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h_real

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α β : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx)) 2
            ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) β)) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C₁, hC₁_nn, hC₁_uniform⟩ :=
    eLpNorm_chartPushed_le_const_mul_eLpNorm_riemannianVolumeMeasure_uniform
      (I := I) (M := M) g β
  obtain ⟨C₂, hC₂_nn, h_man⟩ :=
    tensorChartComponentScalar_eLpNorm_le_uniform
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_nn, ?_⟩
  intro S Idx Jdx
  set u : M → ℝ :=
    tensorChartComponentScalar (I := I) (M := M) g r s S.toCcTensor α Idx Jdx
    with hu_def
  have hu_meas : Measurable u :=
    (tensorChartComponentScalar_contMDiff (I := I) (M := M)
      g r s S.toCcTensor α Idx Jdx).continuous.measurable
  have hA :
      eLpNorm
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β u) 2
          ((volume :
              Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartTargetEuclid (I := I) (M := M) β)) ≤
        ENNReal.ofReal C₁ *
          eLpNorm u 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hC₁_uniform u hu_meas
  have hB :
      eLpNorm u 2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal C₂ *
          ENNReal.ofReal
            (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun) := by
    rw [hu_def]
    exact h_man S.toCcTensor Idx Jdx
  have hAB :
      eLpNorm
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β u) 2
          ((volume :
              Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
            (chartTargetEuclid (I := I) (M := M) β)) ≤
        ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ *
            ENNReal.ofReal
              (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun)) := by
    calc eLpNorm
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β u) 2
            ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) β))
        ≤ ENNReal.ofReal C₁ *
            eLpNorm u 2 (riemannianVolumeMeasure (I := I) (M := M) g) := hA
      _ ≤ ENNReal.ofReal C₁ *
            (ENNReal.ofReal C₂ *
              ENNReal.ofReal
                (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun)) :=
          mul_le_mul_of_nonneg_left hB (by exact zero_le)
  have h_eq :
      ENNReal.ofReal
          (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun) =
        (‖S.toCcTensor‖₊ : ℝ≥0∞) :=
    ofReal_tensorL2Norm_toFun_eq_nnnorm_toCcTensor
      (I := I) (M := M) g r s S
  have h_le :
      (‖S.toCcTensor‖₊ : ℝ≥0∞) ≤ (‖S‖₊ : ℝ≥0∞) :=
    nnnorm_toCcTensor_le_nnnorm (I := I) (M := M) g r s S
  refine hAB.trans ?_
  rw [h_eq]
  calc ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ * (‖S.toCcTensor‖₊ : ℝ≥0∞))
      = (ENNReal.ofReal C₁ * ENNReal.ofReal C₂) *
            (‖S.toCcTensor‖₊ : ℝ≥0∞) := by
        rw [mul_assoc]
    _ = ENNReal.ofReal (C₁ * C₂) * (‖S.toCcTensor‖₊ : ℝ≥0∞) := by
        rw [(ENNReal.ofReal_mul hC₁_nn).symm]
    _ ≤ ENNReal.ofReal (C₁ * C₂) * (‖S‖₊ : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left h_le (by exact zero_le)

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm_forall
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α β : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensorH1 g r s,
        ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          eLpNorm
              (chartPushed (I := I) (M := M) (chartAtlasPOU I M) β
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx)) 2
              ((volume :
                  Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
                (chartTargetEuclid (I := I) (M := M) β)) ≤
            ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) :=
  eLpNorm_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm
    (I := I) (M := M) g r s α β

omit [NeZero (Module.finrank ℝ E)] in
theorem eLpNorm_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm_single_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx)) 2
            ((volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict
              (chartTargetEuclid (I := I) (M := M) α)) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) :=
  eLpNorm_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm
    (I := I) (M := M) g r s α α

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/ChartComponent/ComponentSobolevBoundFromH1.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/WeakPartial/PartialL2BoundFromH1.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev EuclN (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_eLpNorm_tensorChartComponentScalar_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (tensorChartComponentScalar (I := I) (M := M)
              g r s S.toCcTensor α Idx Jdx) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C₂, hC₂_nn, h_man⟩ :=
    tensorChartComponentScalar_eLpNorm_le_uniform
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C₂, hC₂_nn, ?_⟩
  intro S Idx Jdx
  have hB :
      eLpNorm (tensorChartComponentScalar (I := I) (M := M)
            g r s S.toCcTensor α Idx Jdx) 2
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal C₂ *
          ENNReal.ofReal
            (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun) :=
    h_man S.toCcTensor Idx Jdx
  have h_eq :
      ENNReal.ofReal
          (tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun) =
        (‖S.toCcTensor‖₊ : ℝ≥0∞) := by
    have h_norm_eq :
        ‖S.toCcTensor‖ = tensorL2Norm (I := I) (M := M) g r s S.toCcTensor.toFun :=
      rfl
    have h_nnnorm_ofReal :
        (‖S.toCcTensor‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖S.toCcTensor‖ := by
      rw [show ((‖S.toCcTensor‖₊ : ℝ≥0∞)) = ‖S.toCcTensor‖ₑ from
        (enorm_eq_nnnorm _).symm, ← ofReal_norm _]
    rw [h_nnnorm_ofReal, h_norm_eq]
  rw [h_eq] at hB
  have h_l2_le_h1 :
      (‖S.toCcTensor‖₊ : ℝ≥0∞) ≤ (‖S‖₊ : ℝ≥0∞) := by
    have h_real : ‖S.toCcTensor‖ ≤ ‖S‖ :=
      SmoothCcTensorH1.l2Norm_le_h1Norm (I := I) (M := M) S
    have h_nnreal : ‖S.toCcTensor‖₊ ≤ ‖S‖₊ := h_real
    exact_mod_cast h_nnreal
  have hB' :
      eLpNorm (tensorChartComponentScalar (I := I) (M := M)
            g r s S.toCcTensor α Idx Jdx) 2
          (riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal C₂ * (‖S‖₊ : ℝ≥0∞) :=
    hB.trans (mul_le_mul_of_nonneg_left h_l2_le_h1 (by exact zero_le))
  exact hB'

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_eLpNorm_chosenWeakPartialOrZero_chartPushed_tensorChartComponentScalar_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (k : Fin (Module.finrank ℝ E))
    {C_grad : ℝ} (hC_grad_nn : 0 ≤ C_grad)
    (hC_grad_bound : ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun x : M => Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) x)
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) x))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C_grad * (‖S‖₊ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 k
              (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx))
              (chartTargetEuclid (I := I) (M := M) α)) 2
            (volume.restrict (chartTargetEuclid (I := I) (M := M) α)) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  obtain ⟨C_env, hC_env_nn, h_env⟩ :=
    Analysis.Sobolev.EquivalenceReverse.eLpNorm_fderiv_chartSmoothExt_apply_le_const_mul
      (I := I) (M := M) g α (p := (2 : ℝ≥0∞)) hp_one hp_top
  obtain ⟨C_L2, hC_L2_nn, h_L2⟩ :=
    exists_eLpNorm_tensorChartComponentScalar_le_const_mul_h1Norm
      (I := I) (M := M) g r s α
  refine ⟨C_env * (C_L2 + C_grad),
    mul_nonneg hC_env_nn (add_nonneg hC_L2_nn hC_grad_nn), ?_⟩
  intro S Idx Jdx
  set u : M → ℝ :=
    tensorChartComponentScalar (I := I) (M := M)
      g r s S.toCcTensor α Idx Jdx with hu_def
  set μM : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμM_def
  set μE : Measure (EuclN E) :=
    (volume : Measure (EuclN E)).restrict
      (chartTargetEuclid (I := I) (M := M) α) with hμE_def
  set NS : ℝ≥0∞ := (‖S‖₊ : ℝ≥0∞) with hNS_def
  have hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    rw [hu_def]
    exact tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx
  have h_bridge :
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 k
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
            (chartTargetEuclid (I := I) (M := M) α)) 2 μE =
        eLpNorm
          (fun y : EuclN E => fderiv ℝ
            (chartSmoothExt (I := I) (M := M) α
              (fun z : M => ((chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
              (EuclideanSpace.single k (1 : ℝ))) 2 μE :=
    eLpNorm_chosenWeakPartialOrZero_chartPushed_eq_eLpNorm_fderiv_chartSmoothExt
      (I := I) (M := M) (α := α) (u := u) hu_smooth k
  have h_env_apply :
      eLpNorm
          (fun y : EuclN E => fderiv ℝ
            (chartSmoothExt (I := I) (M := M) α
              (fun z : M => ((chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
              (EuclideanSpace.single k (1 : ℝ))) 2 μE ≤
        ENNReal.ofReal C_env *
          (eLpNorm u 2 μM +
            eLpNorm (fun x : M => Real.sqrt
                (g.inner x
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
                  (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) 2
                    μM) :=
    h_env hu_smooth k
  have h_L2_apply :
      eLpNorm u 2 μM ≤ ENNReal.ofReal C_L2 * NS := by
    rw [hu_def, hμM_def, hNS_def]
    exact h_L2 S Idx Jdx
  have h_grad_apply :
      eLpNorm (fun x : M => Real.sqrt
          (g.inner x
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
            (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) 2 μM ≤
        ENNReal.ofReal C_grad * NS := by
    rw [hu_def, hμM_def, hNS_def]
    exact hC_grad_bound S Idx Jdx
  have h_inner_sum :
      eLpNorm u 2 μM +
        eLpNorm (fun x : M => Real.sqrt
            (g.inner x
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) 2 μM ≤
        ENNReal.ofReal C_L2 * NS + ENNReal.ofReal C_grad * NS :=
    add_le_add h_L2_apply h_grad_apply
  have h_factor_sum :
      ENNReal.ofReal C_L2 * NS + ENNReal.ofReal C_grad * NS =
        (ENNReal.ofReal C_L2 + ENNReal.ofReal C_grad) * NS := by
    rw [← add_mul]
  have h_ofReal_add :
      ENNReal.ofReal C_L2 + ENNReal.ofReal C_grad =
        ENNReal.ofReal (C_L2 + C_grad) :=
    (ENNReal.ofReal_add hC_L2_nn hC_grad_nn).symm
  have h_main :
      eLpNorm
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 k
            (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
            (chartTargetEuclid (I := I) (M := M) α)) 2 μE ≤
        ENNReal.ofReal C_env * (ENNReal.ofReal (C_L2 + C_grad) * NS) := by
    calc eLpNorm
            (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
              (d := Module.finrank ℝ E) 2 k
              (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α u)
              (chartTargetEuclid (I := I) (M := M) α)) 2 μE
        = eLpNorm
            (fun y : EuclN E => fderiv ℝ
              (chartSmoothExt (I := I) (M := M) α
                (fun z : M => ((chartAtlasPOU I M α
                  : C^∞⟮I, M; ℝ⟯) : M → ℝ) z * u z)) y
                (EuclideanSpace.single k (1 : ℝ))) 2 μE := h_bridge
      _ ≤ ENNReal.ofReal C_env *
            (eLpNorm u 2 μM +
              eLpNorm (fun x : M => Real.sqrt
                  (g.inner x
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
                    (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) 2
                      μM) :=
          h_env_apply
      _ ≤ ENNReal.ofReal C_env *
            (ENNReal.ofReal C_L2 * NS + ENNReal.ofReal C_grad * NS) :=
          mul_le_mul_of_nonneg_left h_inner_sum (by exact zero_le)
      _ = ENNReal.ofReal C_env *
            ((ENNReal.ofReal C_L2 + ENNReal.ofReal C_grad) * NS) := by
          rw [h_factor_sum]
      _ = ENNReal.ofReal C_env *
            (ENNReal.ofReal (C_L2 + C_grad) * NS) := by
          rw [h_ofReal_add]
  have h_C_sum_nn : 0 ≤ C_L2 + C_grad := add_nonneg hC_L2_nn hC_grad_nn
  have h_C_prod_eq :
      ENNReal.ofReal C_env * ENNReal.ofReal (C_L2 + C_grad) =
        ENNReal.ofReal (C_env * (C_L2 + C_grad)) :=
    (ENNReal.ofReal_mul hC_env_nn).symm
  rw [hu_def] at h_main
  have h_final_form :
      ENNReal.ofReal C_env * (ENNReal.ofReal (C_L2 + C_grad) * NS) =
        ENNReal.ofReal (C_env * (C_L2 + C_grad)) * NS := by
    rw [← mul_assoc, h_C_prod_eq]
  rw [h_final_form] at h_main
  exact h_main

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/Estimates/WeakPartial/PartialL2BoundFromH1.lean ======
