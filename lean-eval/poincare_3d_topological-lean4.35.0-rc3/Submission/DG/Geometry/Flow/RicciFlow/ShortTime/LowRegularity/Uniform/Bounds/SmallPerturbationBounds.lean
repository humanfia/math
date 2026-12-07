-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TameEstimates.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/DenseTameBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/ZeroOrderClass.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/MetricPerturbationRadius.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/UniformBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/SmallPerturbationBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.FirstOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.TameEstimates
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.Dense
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.ZeroOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Application.FixedConnectionSecondOrderBounds
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class
import Submission.DG.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Sobolev.GagliardoNirenberg
import Submission.DG.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.AllTimes
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TameEstimates.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open _root_.DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem smoothHs_eq_ccHs'
    (g : SmoothRiemannianMetric I M) (sigma : ℝ)
    (T : SmoothCcTensor g 0 2) :
    smoothCcToTensorHs (I := I) (M := M) g sigma T =
      ccTensorToHs (I := I) (M := M) g 2 sigma T := by
  ext i
  rw [smoothCcToTensorHs_coeff, ccTensorToHs_coeff]

theorem smoothN_h1_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
            ccTensorBilin (I := I) g T x v w = ccTensorBilin (I := I) g T x w v)
          (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
            ccTensorBilin (I := I) g T' x v w = ccTensorBilin (I := I) g T' x w v)
          (hδ : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ₀)
          (hδ' : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T') δ₀)
          (R : ℝ), 0 ≤ R → R ≤ ρ →
          ‖smoothCcToTensorHs (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
          ‖smoothCcToTensorHs (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 1) T'‖ ≤ R →
          ‖deTurckSmoothN (I := I) (M := M) g gBase 1 T hδ₀_lt hδ -
              deTurckSmoothN (I := I) (M := M) g gBase 1 T' hδ₀_lt hδ'‖ ≤
            Ctop * R *
                ‖smoothCcToTensorHs (I := I) (M := M) g
                  (((1 : ℕ) : ℝ) + 2) (T - T')‖ +
              B0 R *
                ‖smoothCcToTensorHs (I := I) (M := M) g
                  (((1 : ℕ) : ℝ) + 1) (T - T')‖ +
              B1 R *
                  (‖smoothCcToTensorHs (I := I) (M := M) g
                      (((1 : ℕ) : ℝ) + 2) T‖ +
                    ‖smoothCcToTensorHs (I := I) (M := M) g
                      (((1 : ℕ) : ℝ) + 2) T'‖) *
                ‖smoothCcToTensorHs (I := I) (M := M) g
                  (((1 : ℕ) : ℝ) + 1) (T - T')‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hrem⟩ :=
    rem_h1_uniform (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro g hEq hjet T T' hTsymm hT'symm hδ hδ' R hR hRρ hT2 hT2'
  have hT2c :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R := by
    rw [← smoothHs_eq_ccHs']
    convert hT2 using 1
    rw [Nat.cast_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
  have hT2c' :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R := by
    rw [← smoothHs_eq_ccHs']
    convert hT2' using 1
    rw [Nat.cast_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
  have hraw := hrem g hEq hjet T T' hTsymm hT'symm hδ hδ'
    R hR hRρ hT2c hT2c'
  rw [deTurckSmoothN_sub_eq_smoothCcToTensorHs_remainderSub
    (I := I) (M := M) g gBase 1 T T' hδ₀_lt hδ hδ₀_lt hδ']
  rw [deTurckSmoothRemainderDiff_eq_termDiff_sub_connLapDiff
    (I := I) g gBase T T' hδ₀_lt hδ hδ₀_lt hδ']
  simp only [smoothHs_eq_ccHs']
  convert hraw using 1
  rw [Nat.cast_one]
  rw [show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 : ℝ) + 2 = 3 by norm_num]

theorem deTurckRemainderOnSmoothCore_tame_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
          (hreal : ∀ T : SmoothCcTensor g 0 2,
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
              gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) δ₀)
          (x y : smoothCore (I := I) (M := M) g R),
          ‖deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hreal x -
              deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hreal y‖ ≤
            Ctop * R *
                ‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
                  (((1 : ℕ) : ℝ) + 2)) - y.1.1‖ +
              B0 R *
                ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                  ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ +
              B1 R *
                  (‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2))‖ +
                    ‖(y.1.1 : TensorHs (I := I) (M := M) g 0 2
                      (((1 : ℕ) : ℝ) + 2))‖) *
                ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                  ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hsmooth⟩ :=
    smoothN_h1_uniform (I := I) (M := M) hDim gBase hΛ hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro g hEq hjet R hR hRρ hreal x y
  let X : SmoothCcTensor g 0 2 := coreRep g x
  let Y : SmoothCcTensor g 0 2 := coreRep g y
  let S : SmoothCcTensor g 0 2 := ccTensor02Symm (I := I) (M := M) g X
  let S' : SmoothCcTensor g 0 2 := ccTensor02Symm (I := I) (M := M) g Y
  have hS2 :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) S‖ ≤ R := by
    simpa only [S, X] using coreSymm_h2 (I := I) (M := M) g x
  have hS2' :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) S'‖ ≤ R := by
    simpa only [S', Y] using coreSymm_h2 (I := I) (M := M) g y
  have hδS := hreal S hS2
  have hδS' := hreal S' hS2'
  have hbase := hsmooth g hEq hjet S S'
    (fun z v w => smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g X z v w)
    (fun z v w => smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g Y z v w)
    hδS hδS' R hR hRρ hS2 hS2'
  have hS3 :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) S‖ ≤
        ‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
          (((1 : ℕ) : ℝ) + 2))‖ := by
    calc
      _ ≤ ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) X‖ := by
        simpa only [S] using
          norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 2) X
      _ = _ := by
        simp only [X]
        rw [coreRep_spec]
  have hS3' :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) S'‖ ≤
        ‖(y.1.1 : TensorHs (I := I) (M := M) g 0 2
          (((1 : ℕ) : ℝ) + 2))‖ := by
    calc
      _ ≤ ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) Y‖ := by
        simpa only [S'] using
          norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 2) Y
      _ = _ := by
        simp only [Y]
        rw [coreRep_spec]
  have hdiff3 :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) (S - S')‖ ≤
        ‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
          (((1 : ℕ) : ℝ) + 2)) - y.1.1‖ := by
    calc
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2)
          (ccTensor02Symm (I := I) (M := M) g (X - Y))‖ := by
        simp only [S, S']
        rw [← ccTensor02Symm_sub]
      _ ≤ ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2)
          (X - Y)‖ :=
        norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 2) (X - Y)
      _ = _ := by
        rw [smoothCcToTensorHs_sub]
        simp only [X, Y]
        rw [coreRep_spec, coreRep_spec]
  have hdiff2 :
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) (S - S')‖ ≤
        ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
            (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
    calc
      _ = ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1)
          (ccTensor02Symm (I := I) (M := M) g (X - Y))‖ := by
        simp only [S, S']
        rw [← ccTensor02Symm_sub]
      _ ≤ ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1)
          (X - Y)‖ :=
        norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) (X - Y)
      _ = ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          (smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2)
            (X - Y))‖ := by
        rw [tensorHsInclusion_smoothCcToTensorHs]
      _ = _ := by
        rw [smoothCcToTensorHs_sub]
        simp only [X, Y]
        rw [coreRep_spec, coreRep_spec]
  have hcoreX :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hreal x =
        deTurckSmoothN (I := I) (M := M) g gBase 1 S hδ₀_lt hδS := by
    rfl
  have hcoreY :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hreal y =
        deTurckSmoothN (I := I) (M := M) g gBase 1 S' hδ₀_lt hδS' := by
    rfl
  rw [hcoreX, hcoreY]
  refine hbase.trans ?_
  have htop := mul_le_mul_of_nonneg_left hdiff3 (mul_nonneg hCtop hR)
  have hlow := mul_le_mul_of_nonneg_left hdiff2 (hB0 R hR)
  have hhigh := add_le_add hS3 hS3'
  have hprod := mul_le_mul hhigh hdiff2 (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmixed :
      B1 R *
          (‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2) S‖ +
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 2) S'‖) *
        ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) (S - S')‖ ≤
      B1 R *
          (‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
            (((1 : ℕ) : ℝ) + 2))‖ +
            ‖(y.1.1 : TensorHs (I := I) (M := M) g 0 2
              (((1 : ℕ) : ℝ) + 2))‖) *
        ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
          ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
            (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
    calc
      _ = B1 R *
          ((‖smoothCcToTensorHs (I := I) (M := M) g
                (((1 : ℕ) : ℝ) + 2) S‖ +
              ‖smoothCcToTensorHs (I := I) (M := M) g
                (((1 : ℕ) : ℝ) + 2) S'‖) *
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) (S - S')‖) := by ring
      _ ≤ B1 R *
          ((‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
              ‖(y.1.1 : TensorHs (I := I) (M := M) g 0 2
                (((1 : ℕ) : ℝ) + 2))‖) *
            ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
                (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖) :=
        mul_le_mul_of_nonneg_left hprod (hB1 R hR)
      _ = _ := by ring
  exact add_le_add (add_le_add htop hlow) hmixed

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/TameEstimates.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/DenseTameBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open _root_.DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem coreN_outer_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ Q : ℝ, 0 ≤ Q → 0 ≤ B0 Q) ∧
      (∀ Q : ℝ, 0 ≤ Q → 0 ≤ B1 Q) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ {Q R : ℝ} (_hQ : 0 ≤ Q) (_hQρ : Q ≤ ρ)
          (_hR : 0 ≤ R) (hRQ : R ≤ Q)
          (hrealQ : ∀ T : SmoothCcTensor g 0 2,
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) T‖ ≤ Q →
              gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) δ₀)
          (x y : smoothCore (I := I) (M := M) g R),
          ‖deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt
                (realizeOfLE (I := I) (M := M) g hRQ hrealQ) x -
              deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt
                (realizeOfLE (I := I) (M := M) g hRQ hrealQ) y‖ ≤
            Ctop * Q *
                ‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
                  (((1 : ℕ) : ℝ) + 2)) - y.1.1‖ +
              B0 Q *
                ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                  ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ +
              B1 Q *
                  (‖(x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2))‖ +
                    ‖(y.1.1 : TensorHs (I := I) (M := M) g 0 2
                      (((1 : ℕ) : ℝ) + 2))‖) *
                ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                  ((x.1.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2)) - y.1.1)‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hcore⟩ :=
    deTurckRemainderOnSmoothCore_tame_uniform_bound (I := I) (M := M) hDim gBase hΛ
      hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro g hEq hjet Q R hQ hQρ hR hRQ hrealQ x y
  let xQ0 : lowerState (I := I) (M := M) g 1 Q :=
    ⟨x.1.1, x.1.2.trans hRQ⟩
  let yQ0 : lowerState (I := I) (M := M) g 1 Q :=
    ⟨y.1.1, y.1.2.trans hRQ⟩
  let xQ : smoothCore (I := I) (M := M) g Q := ⟨xQ0, x.2⟩
  let yQ : smoothCore (I := I) (M := M) g Q := ⟨yQ0, y.2⟩
  have hxrep : coreRep g xQ = coreRep g x := by
    apply smoothHs_inj (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2)
    rw [coreRep_spec, coreRep_spec]
  have hyrep : coreRep g yQ = coreRep g y := by
    apply smoothHs_inj (I := I) (M := M) g (((1 : ℕ) : ℝ) + 2)
    rw [coreRep_spec, coreRep_spec]
  have hxN :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hrealQ xQ =
        deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt
          (realizeOfLE (I := I) (M := M) g hRQ hrealQ) x := by
    unfold deTurckRemainderOnSmoothCore
    apply deTurckSmoothRemainderTensorHs_eq_of_smoothCcToTensorHs_eq (I := I) (M := M) g gBase 1
    rw [hxrep]
  have hyN :
      deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hrealQ yQ =
        deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt
          (realizeOfLE (I := I) (M := M) g hRQ hrealQ) y := by
    unfold deTurckRemainderOnSmoothCore
    apply deTurckSmoothRemainderTensorHs_eq_of_smoothCcToTensorHs_eq (I := I) (M := M) g gBase 1
    rw [hyrep]
  have hbound := hcore g hEq hjet hQ hQρ hrealQ xQ yQ
  rw [hxN, hyN] at hbound
  simpa only [xQ, yQ, xQ0, yQ0] using hbound

theorem deTurckRemainderOnLowerState_outer_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ ρ Ctop : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧
      (∀ Q : ℝ, 0 ≤ Q → 0 ≤ B0 Q) ∧
      (∀ Q : ℝ, 0 ≤ Q → 0 ≤ B1 Q) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ {Q R : ℝ} (_hQ : 0 ≤ Q) (_hQρ : Q ≤ ρ)
          (hR : 0 < R) (hRQ : R ≤ Q)
          (hrealQ : ∀ T : SmoothCcTensor g 0 2,
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) T‖ ≤ Q →
              gFibreOpBound (I := I) (M := M) g
                (ccTensorBilinSymm (I := I) g T) δ₀),
          Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g gBase hR hδ₀_lt
            (realizeOfLE (I := I) (M := M) g hRQ hrealQ)) ∧
          Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt
            (realizeOfLE (I := I) (M := M) g hRQ hrealQ)) ∧
          ∀ u v : lowerState (I := I) (M := M) g 1 R,
            ‖deTurckRemainderOnLowerState (I := I) (M := M) g gBase hR hδ₀_lt
                  (realizeOfLE (I := I) (M := M) g hRQ hrealQ) u -
                deTurckRemainderOnLowerState (I := I) (M := M) g gBase hR hδ₀_lt
                  (realizeOfLE (I := I) (M := M) g hRQ hrealQ) v‖ ≤
              Ctop * Q *
                  ‖(u.1 : TensorHs (I := I) (M := M) g 0 2
                    (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
                B0 Q *
                  ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                    ((u.1 : TensorHs (I := I) (M := M) g 0 2
                      (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
                B1 Q *
                    (‖(u.1 : TensorHs (I := I) (M := M) g 0 2
                      (((1 : ℕ) : ℝ) + 2))‖ +
                      ‖(v.1 : TensorHs (I := I) (M := M) g 0 2
                        (((1 : ℕ) : ℝ) + 2))‖) *
                  ‖tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
                    ((u.1 : TensorHs (I := I) (M := M) g 0 2
                      (((1 : ℕ) : ℝ) + 2)) - v.1)‖ := by
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, hcore⟩ :=
    coreN_outer_uniform (I := I) (M := M) hDim gBase hΛ
      hδ₀_nonneg hδ₀_lt
  refine ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, ?_⟩
  intro g hEq hjet Q R hQ hQρ hR hRQ hrealQ
  let hrealR := realizeOfLE (I := I) (M := M) g hRQ hrealQ
  let D : Set (lowerState (I := I) (M := M) g 1 R) :=
    smoothCore (I := I) (M := M) g R
  let F : D → TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) :=
    deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ₀_lt hrealR
  let e : lowerState (I := I) (M := M) g 1 R →
      TensorHs (I := I) (M := M) g 0 2
        (((1 : ℕ) : ℝ) + 2) := fun u => u.1
  let J := tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
  let z : lowerState (I := I) (M := M) g 1 R :=
    ⟨0, zero_mem_lowerState (I := I) (M := M) g 1 hR.le⟩
  have hD : Dense D := by
    simpa only [D] using smoothCore_dense (I := I) (M := M) g hR
  have htame : ∀ x y : D,
      ‖F x - F y‖ ≤
        Ctop * Q * ‖e x.1 - e y.1‖ +
          B0 Q * ‖J (e x.1 - e y.1)‖ +
          B1 Q * (‖e x.1‖ + ‖e y.1‖) * ‖J (e x.1 - e y.1)‖ := by
    intro x y
    simpa only [D, F, e, J, hrealR] using
      hcore g hEq hjet hQ hQρ hR.le hRQ hrealQ x y
  have he : Isometry e := by
    exact isometry_subtype_coe
  have he0 : e z = 0 := rfl
  have hball : ∀ r : ℝ, ∃ K : ℝ≥0,
      LipschitzOnWith K F
        {x : D | dist (x : lowerState (I := I) (M := M) g 1 R) z ≤ r} :=
    tame_lip_balls F z e he he0 J Ctop (B0 Q) (B1 Q) Q
      hCtop (hB0 Q hQ) (hB1 Q hQ) hQ htame
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro d
    let r : ℝ := dist (d : lowerState (I := I) (M := M) g 1 R) z + 1
    obtain ⟨K, hK⟩ := hball r
    have hdball : (d : lowerState (I := I) (M := M) g 1 R) ∈
        Metric.ball z r := by
      rw [Metric.mem_ball]
      dsimp only [r]
      linarith
    have hclosed : Metric.closedBall z r ∈
        𝓝 (d : lowerState (I := I) (M := M) g 1 R) :=
      Metric.closedBall_mem_nhds_of_mem hdball
    have hpre : ((↑) : D → lowerState (I := I) (M := M) g 1 R) ⁻¹'
        Metric.closedBall z r ∈ 𝓝 d :=
      continuousAt_subtype_val.preimage_mem_nhds hclosed
    have hd : d ∈ {x : D |
        dist (x : lowerState (I := I) (M := M) g 1 R) z ≤ r} := by
      change dist (d : lowerState (I := I) (M := M) g 1 R) z ≤
        dist (d : lowerState (I := I) (M := M) g 1 R) z + 1
      linarith
    apply (hK.continuousOn d hd).continuousAt
    change ((↑) : D → lowerState (I := I) (M := M) g 1 R) ⁻¹'
      Metric.closedBall z r ∈ 𝓝 d
    exact hpre
  have hcont := dense_cont_on_balls hD F z hball
  have hfull := dense_tame_extend hD F z hball e continuous_subtype_val J
    Ctop (B0 Q) (B1 Q) Q htame
  refine ⟨?_, ?_, ?_⟩
  · simpa only [deTurckRemainderOnLowerState, D, F, hrealR] using hcont
  · simpa only [D, F, hrealR] using hFcont
  · intro u v
    simpa only [deTurckRemainderOnLowerState, D, F, e, J, hrealR] using hfull u v

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/DenseTameBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/ZeroOrderClass.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

structure ZeroOrderNonlinearityParameters where
  zeroBd : ℝ

structure HasUniformZeroOrderNonlinearityBound
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ)
    (Z : ZeroOrderNonlinearityParameters) : Prop where
  zero_nonneg : 0 ≤ Z.zeroBd
  zero : ∀ (g : SmoothRiemannianMetric I M),
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    ∀ {R δ : ℝ} (hR : 0 < R) (hδ : δ < 1)
      (hreal : ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
      (_hcore : Continuous
        (deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ hreal)),
      ‖deTurckRemainderOnLowerState (I := I) (M := M) g gBase hR hδ hreal
        ⟨0, zero_mem_lowerState (I := I) (M := M) g 1 hR.le⟩‖ ≤ Z.zeroBd

noncomputable def zeroOrderNonlinearityParameters
    (gBase : SmoothRiemannianMetric I M) (Λ Ksup : ℝ) : ZeroOrderNonlinearityParameters where
  zeroBd := zeroStateRemainderBound Ksup Λ
    ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
    (Module.finrank ℝ E)

theorem has_uniform_zero_order_nonlinearity_bound
    (gBase : SmoothRiemannianMetric I M) {Λ Ksup : ℝ}
    (hKsup : 0 ≤ Ksup)
    (hsup : ∀ g : SmoothRiemannianMetric I M,
      (∀ (x : M) (v : TangentSpace I x),
        Λ⁻¹ * gBase.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ Λ * gBase.inner x v v) →
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
      MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
      MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g gBase Λ →
      ∀ j : ℕ, j ≤ 1 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + j) x
          ((iteratedCovGrad (I := I) g 0 2 j
            (deTurckRHSSection (I := I) gBase g)).toSection x) ≤ Ksup ^ 2) :
    HasUniformZeroOrderNonlinearityBound (I := I) (M := M) gBase Λ
      (zeroOrderNonlinearityParameters (I := I) (M := M) gBase Λ Ksup) := by
  refine ⟨?_, ?_⟩
  · exact nZeroC_nonneg hKsup Λ
      ((riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ)
      (Module.finrank ℝ E)
  · intro g hEq hjet R δ hR hδ hreal hcore
    have hcomp : ∀ (x : M) (v : TangentSpace I x),
        Λ⁻¹ * gBase.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ Λ * gBase.inner x v v :=
      fun x v => hEq.2 x (Set.mem_univ x) v
    have hsupg := hsup g hcomp
      (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) (hjet 3 (by norm_num))
    simpa only [zeroOrderNonlinearityParameters] using
      zero_state_remainder_uniform_bound (I := I) (M := M) gBase g hR hδ hreal hcore hKsup hEq hsupg

theorem exists_uniform_zero_order_nonlinearity_parameters
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ Z : ZeroOrderNonlinearityParameters,
      HasUniformZeroOrderNonlinearityBound (I := I) (M := M) gBase Λ Z := by
  obtain ⟨Ksup, hKsup, hsup⟩ :=
    uniformKsupLeOne (I := I) (M := M) gBase hΛ
  exact ⟨zeroOrderNonlinearityParameters (I := I) (M := M) gBase Λ Ksup,
    has_uniform_zero_order_nonlinearity_bound (I := I) (M := M) gBase hKsup hsup⟩

theorem zero_order_nonlinearity_bound_of_uniform_parameters
    {gBase : SmoothRiemannianMetric I M} {Λ : ℝ} {Z : ZeroOrderNonlinearityParameters}
    (hZ : HasUniformZeroOrderNonlinearityBound (I := I) (M := M) gBase Λ Z)
    (g : SmoothRiemannianMetric I M)
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
    (hjet : ∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ)
    {δ Ctop B1 ρ P : ℝ} (hδ : δ < 1) (hCtop : 0 ≤ Ctop)
    (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hδ
      (lowRegularityMetricRealization (I := I) (M := M) g
        (Ctop := Ctop) (B1 := B1) (ρ := ρ) hP.le hreal))) :
    ‖boundedDeTurckRemainderOnLowerState (I := I) (M := M) g gBase hδ hCtop hB1 hρ hP hreal
      ⟨0, zero_mem_lowerState (I := I) (M := M) g 1
        (lowRegularityStateRadius_pos hCtop hB1 hρ hP).le⟩‖ ≤ Z.zeroBd := by
  simpa only [boundedDeTurckRemainderOnLowerState] using hZ.zero g hEq hjet
    (lowRegularityStateRadius_pos hCtop hB1 hρ hP) hδ
    (lowRegularityMetricRealization (I := I) (M := M) g
      (Ctop := Ctop) (B1 := B1) (ρ := ρ) hP.le hreal) hcore

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Remainder/ZeroOrderClass.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/MetricPerturbationRadius.lean ======
section


noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor

open Bundle _root_.Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

structure MetricPerturbationRealizationParameters where
  threshold : ℝ
  radius : ℝ

structure HasUniformMetricPerturbationRealization
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ)
    (R : MetricPerturbationRealizationParameters) : Prop where
  threshold_nonneg : 0 ≤ R.threshold
  threshold_le_third : R.threshold ≤ 1 / 3
  threshold_lt : R.threshold < 1
  radius_pos : 0 < R.radius
  realize : ∀ (g : SmoothRiemannianMetric I M),
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤ R.radius →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) R.threshold

noncomputable def metricPerturbationRealizationParameters
    (gBase : SmoothRiemannianMetric I M) (Λ Kb₀ Kb₁ : ℝ) : MetricPerturbationRealizationParameters where
  threshold := deTurckRemainderContractionThreshold (Module.finrank ℝ E)
  radius := actionRealizationRadius (morreyTwoC (I := I) (M := M) gBase Λ)
    (uniformPtCurvZeroC (Module.finrank ℝ E) Λ Kb₀ Kb₁)
    (Module.finrank ℝ E)

theorem has_uniform_metric_perturbation_realization
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hKb₀_nonneg : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (LeviCivita (I := I) gBase) x v w u)
          (riemannOp (LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁_nonneg : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁) :
    HasUniformMetricPerturbationRealization (I := I) (M := M) gBase Λ
      (metricPerturbationRealizationParameters (I := I) (M := M) gBase Λ Kb₀ Kb₁) := by
  have hMorreyDim : Module.finrank ℝ E / 2 + 2 = 3 := by
    rw [hDim]
  obtain ⟨hCpt, hmorrey⟩ :=
    morreyTwoC_spec (I := I) (M := M) gBase (le_trans zero_le_one hΛ) hMorreyDim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (de_turck_remainder_contraction_threshold_pos (Module.finrank ℝ E)).le
  · exact de_turck_remainder_contraction_threshold_le_third_of_ne_zero (Module.finrank ℝ E)
  · exact de_turck_remainder_contraction_threshold_lt_one_of_ne_zero (Module.finrank ℝ E)
  · exact actionRealizationRadius_pos hCpt
      (uniformPtCurvZeroC (Module.finrank ℝ E) Λ Kb₀ Kb₁)
      (Module.finrank ℝ E)
  · intro g hEq hjet T hT
    have hjet1 := hjet 1 (by norm_num)
    have hjet2 := hjet 2 (by norm_num)
    have hjet3 := hjet 3 (by norm_num)
    have hcomp : ∀ (x : M) (v : TangentSpace I x),
        Λ⁻¹ * gBase.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ Λ * gBase.inner x v v :=
      fun x v => hEq.2 x (Set.mem_univ x) v
    have hact := uniformCurvAction0_of (I := I) (M := M) gBase g hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3
    have hreal := realize_at_action (I := I) (M := M) hDim g hact hCpt
      (hmorrey g hEq hjet1 hjet2)
    simpa only [metricPerturbationRealizationParameters] using hreal T hT

theorem exists_uniform_metric_perturbation_realization_parameters
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ R : MetricPerturbationRealizationParameters,
      HasUniformMetricPerturbationRealization (I := I) (M := M) gBase Λ R := by
  obtain ⟨Kb₀, hKb₀_nonneg, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁_nonneg, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  have hKb₁' : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁ := by
    intro x
    simpa using hKb₁ x
  exact ⟨metricPerturbationRealizationParameters (I := I) (M := M) gBase Λ Kb₀ Kb₁,
    has_uniform_metric_perturbation_realization (I := I) (M := M) hDim gBase hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'⟩

theorem horizon_action_pos {Ctop B0 B1 D ρ Cpt K : ℝ} (d : ℕ)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hCpt : 0 ≤ Cpt) :
    0 < lowRegularityTimeHorizon Ctop B0 B1 D ρ (actionRealizationRadius Cpt K d) :=
  lowRegularityTimeHorizon_pos hCtop hB0 hB1 hD hρ (actionRealizationRadius_pos hCpt K d)

theorem lowRegularityTimeHorizon_uniform_pos {Ctop B0 B1 D ρ Cpt : ℝ} {Fc : ℕ → ℝ} (d : ℕ)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hCpt : 0 ≤ Cpt) (hFc : ∀ p, 0 ≤ Fc p) :
    0 < lowRegularityTimeHorizon Ctop B0 B1 D ρ (uniformRealizationRadius Cpt Fc d) :=
  lowRegularityTimeHorizon_pos hCtop hB0 hB1 hD hρ (uniformRealizationRadius_pos hCpt hFc d)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/MetricPerturbationRadius.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/UniformBounds.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open _root_.DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

structure HasUniformLowRegularityBounds
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ)
    (K : LowRegularityBoundParameters) : Prop where
  bounds : ∀ g : SmoothRiemannianMetric I M,
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    HasLowRegularityBoundsAt (I := I) (M := M) g gBase K

structure HasUniformLowRegularityBoundCaps
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ)
    (U : LowRegularityHorizonParameters) : Prop where
  bounds : ∀ g : SmoothRiemannianMetric I M,
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    ∃ K : LowRegularityBoundParameters,
      HasLowRegularityBoundsAt (I := I) (M := M) g gBase K ∧ IsLowRegularityBoundCap K U

theorem HasUniformLowRegularityBounds.to_caps
    {gBase : SmoothRiemannianMetric I M} {Λ : ℝ} {K : LowRegularityBoundParameters}
    (hK : HasUniformLowRegularityBounds (I := I) (M := M) gBase Λ K) :
    HasUniformLowRegularityBoundCaps (I := I) (M := M) gBase Λ K.toHorizon where
  bounds g hEq hjet :=
    ⟨K, hK.bounds g hEq hjet, boundCap_refl K⟩

theorem exists_uniform_low_regularity_bound_parameters
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ K : LowRegularityBoundParameters,
      HasUniformLowRegularityBounds (I := I) (M := M) gBase Λ K := by
  obtain ⟨RD, hRD⟩ :=
    exists_uniform_metric_perturbation_realization_parameters (I := I) (M := M) hDim gBase hΛ
  obtain ⟨ZD, hZD⟩ := exists_uniform_zero_order_nonlinearity_parameters (I := I) (M := M) gBase hΛ
  obtain ⟨ρ, Ctop, B0, B1, hρ, hCtop, hB0, hB1, houter⟩ :=
    deTurckRemainderOnLowerState_outer_uniform_bound (I := I) (M := M) hDim gBase hΛ
      hRD.threshold_nonneg hRD.threshold_lt
  let Q : ℝ := lowRegularityOuterRadius Ctop ρ RD.radius
  have hQpos : 0 < Q := by
    simpa only [Q] using lowRegularityOuterRadius_pos hCtop hρ hRD.radius_pos
  have hB1Q : 0 ≤ B1 Q := hB1 Q hQpos.le
  have hSpos : 0 < lowRegularityStateRadius Ctop (B1 Q) ρ RD.radius :=
    lowRegularityStateRadius_pos hCtop hB1Q hρ hRD.radius_pos
  have hQρ : Q ≤ ρ := by
    have hhalf := lowRegularityOuterRadius_le_rho
      (Ctop := Ctop) (ρ := ρ) (P := RD.radius)
    dsimp only [Q]
    linarith
  have hQP : Q ≤ RD.radius := by
    have hhalf := lowRegularityOuterRadius_le_P
      (Ctop := Ctop) (ρ := ρ) (P := RD.radius)
    dsimp only [Q]
    linarith
  have hSQ : lowRegularityStateRadius Ctop (B1 Q) ρ RD.radius ≤ Q := by
    have hhalf := lowRegularityStateRadius_le_Q
      (Ctop := Ctop) (B1 := B1 Q) (ρ := ρ) (P := RD.radius)
    linarith
  let K : LowRegularityBoundParameters := {
    threshold := RD.threshold
    top := Ctop
    base := B0 Q
    slope := B1 Q
    zeroBd := ZD.zeroBd
    outer := ρ
    realize := RD.radius
    threshold_lt := hRD.threshold_lt
    top_nonneg := hCtop
    base_nonneg := hB0 Q hQpos.le
    slope_nonneg := hB1Q
    zero_nonneg := hZD.zero_nonneg
    outer_pos := hρ
    realize_pos := hRD.radius_pos
  }
  refine ⟨K, { bounds := ?_ }⟩
  intro g hEq hjet
  have hreal := hRD.realize g hEq hjet
  have hrealQ : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ Q →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) RD.threshold :=
    realizeOfLE (I := I) (M := M) g hQP hreal
  obtain ⟨hcont0, hcore0, htame0⟩ :=
    houter g hEq hjet hQpos.le hQρ hSpos hSQ hrealQ
  have hcore' : Continuous
      (deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hRD.threshold_lt
        (lowRegularityMetricRealization (I := I) (M := M) g
          (Ctop := Ctop) (B1 := B1 Q) (ρ := ρ)
          hRD.radius_pos.le hreal)) := by
    simpa only using hcore0
  have hzero0 := zero_order_nonlinearity_bound_of_uniform_parameters (I := I) (M := M) hZD g hEq hjet
    hRD.threshold_lt hCtop hB1Q hρ hRD.radius_pos hreal hcore'
  have hrealK : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ K.realize →
        gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) K.threshold := by
    simpa only [K] using hreal
  refine {
    threshold_nonneg := by simpa only [K] using hRD.threshold_nonneg
    threshold_le_third := by simpa only [K] using hRD.threshold_le_third
    metric_realization := hrealK
    remainder_continuous := ?_
    remainder_lipschitz := ?_
    remainder_zero_bound := ?_
    smoothCore_continuous := ?_ }
  · simpa only [K, Q, boundedDeTurckRemainderOnLowerState] using hcont0
  · simpa only [K, Q, boundedDeTurckRemainderOnLowerState] using htame0
  · simpa only [K, Q] using hzero0
  · simpa only [K, Q] using hcore'

theorem exists_uniform_low_regularity_horizon_parameters
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ U : LowRegularityHorizonParameters,
      HasUniformLowRegularityBoundCaps (I := I) (M := M) gBase Λ U := by
  obtain ⟨K, hK⟩ := exists_uniform_low_regularity_bound_parameters (I := I) (M := M) hDim gBase hΛ
  exact ⟨K.toHorizon, HasUniformLowRegularityBounds.to_caps (I := I) (M := M) hK⟩

theorem exists_low_regularity_solution_of_uniform_bounds
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (K : LowRegularityBoundParameters)
    (hK : HasUniformLowRegularityBounds (I := I) (M := M) gBase Λ K) :
    0 < lowRegularityTimeHorizon K.top K.base K.slope K.zeroBd K.outer K.realize ∧
      ∀ (g : SmoothRiemannianMetric I M)
        (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
        (hjet : ∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ),
        ∀ {T : ℝ} (hT : 0 < T)
          (_ : T ≤ lowRegularityTimeHorizon K.top K.base K.slope K.zeroBd K.outer K.realize)
          (hT1 : T ≤ 1),
          ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
            (gforce : timeL2
              (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T),
            IsBackgroundLowRegularitySolution (I := I) (M := M) g gBase K
              (hK.bounds g hEq hjet) hT hT1 u gforce := by
  refine ⟨lowRegularityTimeHorizon_pos K.top_nonneg K.base_nonneg K.slope_nonneg
    K.zero_nonneg K.outer_pos K.realize_pos, ?_⟩
  intro g hEq hjet T hT hTτ hT1
  exact exists_background_lowRegularity_solution (I := I) (M := M) g gBase K
    (hK.bounds g hEq hjet) hT hTτ hT1

theorem exists_low_regularity_solution_of_uniform_caps
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (U : LowRegularityHorizonParameters)
    (hU : HasUniformLowRegularityBoundCaps (I := I) (M := M) gBase Λ U) :
    0 < lowRegularityTimeHorizon U.top U.base U.slope U.zeroBd U.outer U.realize ∧
      ∀ (g : SmoothRiemannianMetric I M)
        (_hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
        (_hjet : ∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ),
        ∀ {T : ℝ} (hT : 0 < T)
          (_ : T ≤ lowRegularityTimeHorizon U.top U.base U.slope U.zeroBd U.outer U.realize)
          (hT1 : T ≤ 1),
          ∃ (K : LowRegularityBoundParameters)
            (hK : HasLowRegularityBoundsAt (I := I) (M := M) g gBase K)
            (u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
            (gforce : timeL2
              (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T),
            IsLowRegularityBoundCap K U ∧
              IsBackgroundLowRegularitySolution (I := I) (M := M) g gBase K hK hT hT1 u gforce := by
  refine ⟨lowRegularityTimeHorizon_pos U.top_nonneg U.base_nonneg U.slope_nonneg
    U.zero_nonneg U.outer_pos U.realize_pos, ?_⟩
  intro g hEq hjet T hT hTτ hT1
  obtain ⟨K, hK, hcap⟩ := hU.bounds g hEq hjet
  obtain ⟨u, gforce, hsol⟩ := exists_background_lowRegularity_solution (I := I) (M := M) g gBase K hK
    hT (hTτ.trans (horizon_le_of_cap hcap)) hT1
  exact ⟨K, hK, u, gforce, hcap, hsol⟩

theorem exists_uniform_low_regularity_solution
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ U : LowRegularityHorizonParameters,
      0 < lowRegularityTimeHorizon U.top U.base U.slope U.zeroBd U.outer U.realize ∧
        ∀ (g : SmoothRiemannianMetric I M)
          (_hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ)
          (_hjet : ∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ),
          ∀ {T : ℝ} (hT : 0 < T)
            (_ : T ≤ lowRegularityTimeHorizon U.top U.base U.slope U.zeroBd U.outer U.realize)
            (hT1 : T ≤ 1),
            ∃ (K : LowRegularityBoundParameters)
              (hK : HasLowRegularityBoundsAt (I := I) (M := M) g gBase K)
              (u : MaximalRegularitySolutionSpace (I := I) (M := M) ((1 : ℕ) : ℝ) T)
              (gforce : timeL2
                (TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)) T),
              IsLowRegularityBoundCap K U ∧
                IsBackgroundLowRegularitySolution (I := I) (M := M) g gBase K hK hT hT1 u gforce := by
  obtain ⟨U, hU⟩ := exists_uniform_low_regularity_horizon_parameters (I := I) (M := M) hDim gBase hΛ
  obtain ⟨hpos, hsolve⟩ := exists_low_regularity_solution_of_uniform_caps (I := I) (M := M) gBase U hU
  exact ⟨U, hpos, hsolve⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Solution/UniformBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/SmallPerturbationBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open _root_.DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_lowRealize_at
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ delta Rcap : ℝ}
    (hΛ : 1 ≤ Λ) (hdelta : 0 < delta) (hdeltathird : delta ≤ 1 / 3)
    (hRcap : 0 < Rcap) :
    ∃ D : MetricPerturbationRealizationParameters,
      HasUniformMetricPerturbationRealization (I := I) (M := M) gBase Λ D ∧
        D.threshold = delta ∧ D.radius ≤ Rcap := by
  obtain ⟨D0, hD0⟩ := exists_uniform_metric_perturbation_realization_parameters (I := I) (M := M) hDim gBase hΛ
  let radius : ℝ := min (delta * D0.radius / 2) Rcap
  let D : MetricPerturbationRealizationParameters := { threshold := delta, radius := radius }
  have hradius : 0 < radius := by
    dsimp only [radius]
    exact lt_min (div_pos (mul_pos hdelta hD0.radius_pos) (by norm_num)) hRcap
  have hradiuscap : radius ≤ Rcap := min_le_right _ _
  refine ⟨D, ?_, ?_, ?_⟩
  · refine ⟨hdelta.le, hdeltathird,
      hdeltathird.trans_lt (by norm_num), hradius, ?_⟩
    intro g hEq hjet T hT
    obtain ⟨C, hC, hlin, hCP⟩ := realize_h2_bound (I := I) (M := M) g
      hD0.radius_pos (hD0.threshold_le_third.trans (by norm_num))
      (hD0.realize g hEq hjet)
    have hCP2 : C * D0.radius ≤ 2 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hCP
      nlinarith
    have hTradius :
        ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ delta * D0.radius / 2 := by
      exact hT.trans (min_le_left _ _)
    have hcoeff : C * ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ delta := by
      calc
        _ ≤ C * (delta * D0.radius / 2) :=
          mul_le_mul_of_nonneg_left hTradius hC.le
        _ = delta / 2 * (C * D0.radius) := by ring
        _ ≤ delta / 2 * 2 :=
          mul_le_mul_of_nonneg_left hCP2 (by positivity)
        _ = delta := by ring
    exact metricCauchySchwarzBound_mono (I := I) (M := M) g _ hcoeff (hlin T)
  · rfl
  · simpa only [D] using hradiuscap

theorem exists_lowBounds_at
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ delta Rcap : ℝ}
    (hΛ : 1 ≤ Λ) (hdelta : 0 < delta) (hdeltathird : delta ≤ 1 / 3)
    (hRcap : 0 < Rcap) :
    ∃ K : LowRegularityBoundParameters,
      HasUniformLowRegularityBounds (I := I) (M := M) gBase Λ K ∧
        K.threshold = delta ∧
        lowRegularityStateRadius K.top K.slope K.outer K.realize ≤ Rcap := by
  obtain ⟨RD, hRD, hRDdelta, hRDradius⟩ :=
    exists_lowRealize_at (I := I) (M := M) hDim gBase hΛ
      hdelta hdeltathird hRcap
  obtain ⟨ZD, hZD⟩ := exists_uniform_zero_order_nonlinearity_parameters (I := I) (M := M) gBase hΛ
  obtain ⟨rho, Ctop, B0, B1, hrho, hCtop, hB0, hB1, houter⟩ :=
    deTurckRemainderOnLowerState_outer_uniform_bound (I := I) (M := M) hDim gBase hΛ
      hRD.threshold_nonneg hRD.threshold_lt
  let Q : ℝ := lowRegularityOuterRadius Ctop rho RD.radius
  have hQpos : 0 < Q := by
    simpa only [Q] using lowRegularityOuterRadius_pos hCtop hrho hRD.radius_pos
  have hB1Q : 0 ≤ B1 Q := hB1 Q hQpos.le
  have hSpos : 0 < lowRegularityStateRadius Ctop (B1 Q) rho RD.radius :=
    lowRegularityStateRadius_pos hCtop hB1Q hrho hRD.radius_pos
  have hQrho : Q ≤ rho := by
    have hhalf := lowRegularityOuterRadius_le_rho
      (Ctop := Ctop) (ρ := rho) (P := RD.radius)
    dsimp only [Q]
    linarith
  have hQP : Q ≤ RD.radius := by
    have hhalf := lowRegularityOuterRadius_le_P
      (Ctop := Ctop) (ρ := rho) (P := RD.radius)
    dsimp only [Q]
    linarith
  have hSQ : lowRegularityStateRadius Ctop (B1 Q) rho RD.radius ≤ Q := by
    have hhalf := lowRegularityStateRadius_le_Q
      (Ctop := Ctop) (B1 := B1 Q) (ρ := rho) (P := RD.radius)
    linarith
  let K : LowRegularityBoundParameters := {
    threshold := RD.threshold
    top := Ctop
    base := B0 Q
    slope := B1 Q
    zeroBd := ZD.zeroBd
    outer := rho
    realize := RD.radius
    threshold_lt := hRD.threshold_lt
    top_nonneg := hCtop
    base_nonneg := hB0 Q hQpos.le
    slope_nonneg := hB1Q
    zero_nonneg := hZD.zero_nonneg
    outer_pos := hrho
    realize_pos := hRD.radius_pos
  }
  have hstatecap :
      lowRegularityStateRadius K.top K.slope K.outer K.realize ≤ Rcap := by
    exact (lowRegularityStateRadius_le_P K.realize_pos.le).trans hRDradius
  refine ⟨K, { bounds := ?_ }, ?_, hstatecap⟩
  · intro g hEq hjet
    have hreal := hRD.realize g hEq hjet
    have hrealQ : ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 1) T‖ ≤ Q →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) RD.threshold :=
      realizeOfLE (I := I) (M := M) g hQP hreal
    obtain ⟨hcont0, hcore0, htame0⟩ :=
      houter g hEq hjet hQpos.le hQrho hSpos hSQ hrealQ
    have hcore' : Continuous
        (deTurckRemainderOnSmoothCore (I := I) (M := M) g gBase hRD.threshold_lt
          (lowRegularityMetricRealization (I := I) (M := M) g
            (Ctop := Ctop) (B1 := B1 Q) (ρ := rho)
            hRD.radius_pos.le hreal)) := by
      simpa only using hcore0
    have hzero0 := zero_order_nonlinearity_bound_of_uniform_parameters (I := I) (M := M) hZD g hEq hjet
      hRD.threshold_lt hCtop hB1Q hrho hRD.radius_pos hreal hcore'
    have hrealK : ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g
            (((1 : ℕ) : ℝ) + 1) T‖ ≤ K.realize →
          gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) K.threshold := by
      simpa only [K] using hreal
    refine {
      threshold_nonneg := by simpa only [K] using hRD.threshold_nonneg
      threshold_le_third := by simpa only [K] using hRD.threshold_le_third
      metric_realization := hrealK
      remainder_continuous := ?_
      remainder_lipschitz := ?_
      remainder_zero_bound := ?_
      smoothCore_continuous := ?_ }
    · simpa only [K, Q, boundedDeTurckRemainderOnLowerState] using hcont0
    · simpa only [K, Q, boundedDeTurckRemainderOnLowerState] using htame0
    · simpa only [K, Q] using hzero0
    · simpa only [K, Q] using hcore'
  · simpa only [K] using hRDdelta

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/LowRegularity/Uniform/Bounds/SmallPerturbationBounds.lean ======
