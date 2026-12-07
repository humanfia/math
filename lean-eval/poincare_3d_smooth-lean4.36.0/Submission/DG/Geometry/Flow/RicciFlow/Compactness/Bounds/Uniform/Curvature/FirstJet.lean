-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/JetDifference.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/SectionBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/PalatiniFirstDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/FirstJet.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Curvature.Supremum
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.Algebra.CovariantSumCross
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Uniform.JetComparison.Tower
import Submission.DG.Tensor.Mixed.Field
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Connection.SecondDerivative
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Curvature.CurvatureOperator.Derivatives.Pointwise
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/JetDifference.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

set_option autoImplicit false

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem exists_curvJet_sup (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M,
        Real.sqrt (normSq0S (I := I) g x (4 + a)
          (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) a x)) ≤ K := by
  obtain ⟨C, hC0, hC⟩ :=
    sqrtNormSq0S_bddOn (I := I) (M := M) (K := (Set.univ : Set M)) isCompact_univ (4 + a) g
      (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) a)
  exact ⟨C, hC0, fun x => hC x (Set.mem_univ x)⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvJet1_diff_eq (g₀ gBase : SmoothRiemannianMetric I M) :
    iterCov (I := I) g₀ 4 (metricRm04 (I := I) (M := M) g₀) 1 -
        iterCov (I := I) gBase 4 (metricRm04 (I := I) (M := M) gBase) 1 =
      diffStep (I := I) g₀ gBase 4 (metricRm04 (I := I) (M := M) g₀) +
        covStep (I := I) gBase 4
          (metricRm04 (I := I) (M := M) g₀ - metricRm04 (I := I) (M := M) gBase) := by
  change covStep (I := I) g₀ 4 (metricRm04 (I := I) (M := M) g₀) -
      covStep (I := I) gBase 4 (metricRm04 (I := I) (M := M) gBase) = _
  rw [covStep_sub (I := I) gBase 4 (metricRm04 (I := I) (M := M) g₀)
    (metricRm04 (I := I) (M := M) gBase)]
  simp only [diffStep]
  abel


omit [SigmaCompactSpace M] in
theorem uniformRm04Sup
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : M,
        Real.sqrt (normSq0S (I := I) g₀ x 4
          (metricRm04 (I := I) (M := M) g₀ x)) ≤ C := by
  classical
  obtain ⟨F, hF0, hF⟩ :=
    uniformCurvSup (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * F, by positivity, fun x => ?_⟩
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g₀ x
  have hinv : MetricInverseInBasis (I := I) g₀ x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hcompB : ∀ slots : Fin 4 → Fin (Module.finrank Real (TangentSpace I x)),
      |component0S (I := I) basis (metricRm04 (I := I) (M := M) g₀ x) slots| ≤ F := by
    intro slots
    have hvec : (fun a : Fin 4 => basis (slots a)) =
        vec4 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
          (basis (slots 3)) := by
      funext a
      fin_cases a <;> simp [vec4]
    have hval : component0S (I := I) basis (metricRm04 (I := I) (M := M) g₀ x) slots =
        g₀.inner x (basis (slots 3))
          (riemannOp (cov := LeviCivita (I := I) g₀) x
            (basis (slots 0)) (basis (slots 1)) (basis (slots 2))) := by
      rw [component0S, hvec]
      rw [show metricRm04 (I := I) (M := M) g₀ x = metricRm04At (I := I) (M := M) g₀ x from rfl]
      rw [← metricRm04StandardAt_apply (I := I) (M := M) g₀ x]
      exact metricRm04StandardAt_eq_inner_riemannOp (I := I) (M := M) g₀ x _ _ _ _
    rw [hval]
    have hunit : ∀ i, g₀.inner x (basis i) (basis i) = 1 := by
      intro i; rw [hON i i]; simp
    set R : TangentSpace I x :=
      riemannOp (cov := LeviCivita (I := I) g₀) x
        (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) with hR
    have hRR : g₀.inner x R R ≤ F ^ 2 := by
      have := hF x (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
      rw [hunit (slots 0), hunit (slots 1), hunit (slots 2)] at this
      simpa [hR] using this
    calc |g₀.inner x (basis (slots 3)) R|
        ≤ Real.sqrt (g₀.inner x (basis (slots 3)) (basis (slots 3))) *
            Real.sqrt (g₀.inner x R R) :=
          abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x _ _
      _ = Real.sqrt (g₀.inner x R R) := by rw [hunit (slots 3)]; simp
      _ ≤ Real.sqrt (F ^ 2) := Real.sqrt_le_sqrt hRR
      _ = F := Real.sqrt_sq hF0
  have hcard := normSq0S_le_card_of_component_bound (I := I) g₀ x 4 basis hinv
    (metricRm04 (I := I) (M := M) g₀ x) F hF0 hcompB
  have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcardval :
      (Fintype.card (Fin 4 → Fin (Module.finrank Real (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) ^ 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hfr]
    push_cast
    ring
  rw [hcardval] at hcard
  have hsq : (Module.finrank ℝ E : ℝ) ^ 4 * F ^ 2 =
      ((Module.finrank ℝ E : ℝ) ^ 2 * F) ^ 2 := by ring
  rw [hsq] at hcard
  calc Real.sqrt (normSq0S (I := I) g₀ x 4 (metricRm04 (I := I) (M := M) g₀ x))
      ≤ Real.sqrt (((Module.finrank ℝ E : ℝ) ^ 2 * F) ^ 2) := Real.sqrt_le_sqrt hcard
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * F := Real.sqrt_sq (by positivity)


omit [SigmaCompactSpace M] in
theorem uniformCurvJet1Conn
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : M,
        Real.sqrt (normSq0S (I := I) g₀ x 5
          (diffStep (I := I) g₀ gBase 4
            (metricRm04 (I := I) (M := M) g₀) x)) ≤ C := by
  classical
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨C0, hC00, hC0⟩ :=
    uniformRm04Sup (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ v => hcomp x v⟩
  refine ⟨(4 : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
    ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ)) * C0, by positivity, fun x => ?_⟩
  have hneg : diffStep (I := I) g₀ gBase 4 (metricRm04 (I := I) (M := M) g₀) x =
      -(diffStep (I := I) gBase g₀ 4 (metricRm04 (I := I) (M := M) g₀) x) := by
    simp only [diffStep, ContMDiffSection.coe_sub, Pi.sub_apply]
    abel
  rw [hneg, DifferentialGeometry.Tensor0SBundle.normSq0S_neg]
  refine le_trans
    (diffStep_jet_one_le (I := I) (M := M) gBase g₀ 4
      (metricRm04 (I := I) (M := M) g₀) hEq hjet1 (Set.mem_univ x)) ?_
  have hpre : (0 : ℝ) ≤ (4 : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
      ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ)) := by positivity
  have hstep := mul_le_mul_of_nonneg_left (hC0 x) hpre
  refine le_trans (le_of_eq ?_) hstep
  norm_num

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/JetDifference.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/SectionBounds.lean ======
section


open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
   riemannianFiberNormSq_nonneg)

set_option autoImplicit false

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev.Tensor

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


def smoothCompactTensorOfField (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ s) :
    SmoothCcTensor g 0 s where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ A
  hasCompactSupport := HasCompactSupport.of_compactSpace _


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem smoothCompactTensorOfField_unit (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ s) :
    ccUnitField (I := I) g s (smoothCompactTensorOfField (I := I) g s A) = A :=
  MixedSection.toMultilinearSection_fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
    (E := (TangentSpace I : M → Type _)) ∞ A

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_smoothCompactTensorOfField_eq (g : SmoothRiemannianMetric I M) (s j : ℕ)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ s)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + j) x
        ((iteratedCovGrad (I := I) g 0 s j (smoothCompactTensorOfField (I := I) g s A)).toSection x) =
      normSq0S (I := I) g x (s + j) (iterCov (I := I) g s A j x) := by
  rw [riemannianFiberNormSq_iterCovGrad_eq (I := I) g s j (smoothCompactTensorOfField (I := I) g s A) x, smoothCompactTensorOfField_unit]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem zeroS_eq_unit (x : M) (D : Tensor0SSpace 0 I x) :
    D = (Tensor0SNabla.tensor0Iso I M x D) • (unitZeroSec (I := I) (M := M) x) := by
  classical
  have hunit :
      Tensor0SNabla.tensor0Iso I M x (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := by
    have h := Tensor0SNabla.scalarFn_unitZero (I := I) (M := M)
    have hx := congrFun h x
    simpa [Tensor0SNabla.scalarFn_apply, unitZeroSec_apply] using hx
  apply (Tensor0SNabla.tensor0Iso I M x).injective
  rw [map_smul, hunit, smul_eq_mul, mul_one]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem rs0_apply_eq_smul {s : ℕ} (x : M)
    (Φ : Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x) (D : Tensor0SSpace 0 I x) :
    Φ D = (Tensor0SNabla.tensor0Iso I M x D) • Φ (unitZeroSec (I := I) (M := M) x) := by
  conv_lhs => rw [zeroS_eq_unit (I := I) (M := M) x D]
  rw [map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCompactTensor_ext_unitField (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W₁ W₂ : SmoothCcTensor g 0 s)
    (h : ∀ x : M, ccUnitField (I := I) g s W₁ x = ccUnitField (I := I) g s W₂ x) :
    W₁ = W₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply tensorRSSpace_ext
  intro D
  rw [rs0_apply_eq_smul (I := I) (M := M) x
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W₁.toSection x) D,
    rs0_apply_eq_smul (I := I) (M := M) x
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W₂.toSection x) D]
  exact congrArg _ (h x)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iterCovGrad_smoothCompactTensorOfField (g : SmoothRiemannianMetric I M) (s j : ℕ)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ s) :
    iteratedCovGrad (I := I) g 0 s j (smoothCompactTensorOfField (I := I) g s A) =
      smoothCompactTensorOfField (I := I) g (s + j) (iterCov (I := I) g s A j) := by
  refine smoothCompactTensor_ext_unitField (I := I) g _ _ (fun x => ?_)
  have hL := congrFun
    (iterCovGrad_unit_eq (I := I) g s (smoothCompactTensorOfField (I := I) g s A) j) x
  rw [smoothCompactTensorOfField_unit (I := I) g s A] at hL
  have hR : ccUnitField (I := I) g (s + j)
      (smoothCompactTensorOfField (I := I) g (s + j) (iterCov (I := I) g s A j)) x =
      iterCov (I := I) g s A j x := by
    rw [smoothCompactTensorOfField_unit (I := I) g (s + j) (iterCov (I := I) g s A j)]
  rw [hR]
  exact hL


def riemannCurvatureSection (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 4 :=
  smoothCompactTensorOfField (I := I) g 4 (metricRm04 (I := I) (M := M) g)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem riemannCurvatureSection_unit (g : SmoothRiemannianMetric I M) :
    ccUnitField (I := I) g 4 (riemannCurvatureSection (I := I) (M := M) g) =
      metricRm04 (I := I) (M := M) g :=
  smoothCompactTensorOfField_unit (I := I) g 4 (metricRm04 (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_riemannCurvatureSection_eq (g : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 (4 + j) x
        ((iteratedCovGrad (I := I) g 0 4 j (riemannCurvatureSection (I := I) (M := M) g)).toSection x) =
      normSq0S (I := I) g x (4 + j)
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) j x) :=
  riemannianFiberNormSq_smoothCompactTensorOfField_eq (I := I) g 4 j (metricRm04 (I := I) (M := M) g) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iterCovGrad_riemannCurvatureSection (g : SmoothRiemannianMetric I M) (a : ℕ) :
    iteratedCovGrad (I := I) g 0 4 a (riemannCurvatureSection (I := I) (M := M) g) =
      smoothCompactTensorOfField (I := I) g (4 + a)
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) a) :=
  iterCovGrad_smoothCompactTensorOfField (I := I) g 4 a (metricRm04 (I := I) (M := M) g)

private theorem sqLeOfSqrtLe {a K : ℝ} (ha : 0 ≤ a) (h : Real.sqrt a ≤ K) :
    a ≤ K ^ 2 := by
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_riemannCurvatureSection_jet_bound (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (4 + a) x
          ((iteratedCovGrad (I := I) g 0 4 a (riemannCurvatureSection (I := I) (M := M) g)).toSection x) ≤
        K ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_curvJet_sup (I := I) (M := M) g a
  refine ⟨K, hK0, fun x => ?_⟩
  refine sqLeOfSqrtLe (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (4 + a) x _) ?_
  rw [riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g a x]
  exact hK x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_riemannCurvatureSection_jet_bounds (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ a, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (4 + j) x
          ((iteratedCovGrad (I := I) g 0 4 j (riemannCurvatureSection (I := I) (M := M) g)).toSection x) ≤
        K ^ 2 := by
  induction a with
  | zero =>
      obtain ⟨K, hK0, hK⟩ := exists_riemannCurvatureSection_jet_bound (I := I) (M := M) g 0
      refine ⟨K, hK0, fun j hj x => ?_⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact hK x
  | succ a ih =>
      obtain ⟨K, hK0, hK⟩ := ih
      obtain ⟨K', hK'0, hK'⟩ := exists_riemannCurvatureSection_jet_bound (I := I) (M := M) g (a + 1)
      refine ⟨max K K', le_trans hK0 (le_max_left _ _), fun j hj x => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · have hmono : K' ^ 2 ≤ max K K' ^ 2 := by nlinarith [le_max_right K K']
        exact le_trans (hK' x) hmono
      · have hmono : K ^ 2 ≤ max K K' ^ 2 := by nlinarith [le_max_left K K']
        exact le_trans (hK j (Nat.lt_succ_iff.mp hlt) x) hmono


omit [SigmaCompactSpace M] in
theorem exists_uniform_riemannCurvatureSection_bound
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((riemannCurvatureSection (I := I) (M := M) g₀).toSection x) ≤ C ^ 2 := by
  obtain ⟨C, hC0, hC⟩ :=
    uniformRm04Sup (I := I) (M := M) gBase g₀ hΛ hcomp hjet1 hjet2
  refine ⟨C, hC0, fun x => ?_⟩
  have hkey : riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
        ((riemannCurvatureSection (I := I) (M := M) g₀).toSection x) =
      normSq0S (I := I) g₀ x 4 (metricRm04 (I := I) (M := M) g₀ x) :=
    riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g₀ 0 x
  refine sqLeOfSqrtLe (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 4 x _) ?_
  rw [hkey]
  exact hC x

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/SectionBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/PalatiniFirstDerivative.lean ======
section


set_option autoImplicit false

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold I (1 + 1) M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
private local instance :
    ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)

private noncomputable def extSec (x : M) (v : TangentSpace I x) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
    (smoothExtensionTangent_contMDiff (I := I) x v)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] private theorem extSec_apply (x : M) (v : TangentSpace I x) :
    extSec (I := I) x v x = v :=
  smoothExtensionTangent_eq (I := I) x v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem covD_congr
    (g₂ g₁ : SmoothRiemannianMetric I M)
    (W X Y W' X' Y' : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    {x : M} (hW : W x = W' x) (hX : X x = X' x) (hY : Y x = Y' x) :
    covDerivConnectionDifference (I := I) g₂ g₁ W X Y x =
      covDerivConnectionDifference (I := I) g₂ g₁ W' X' Y' x := by
  classical
  have : IsManifold I 2 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := by
    change IsManifold I ∞ M
    infer_instance
  have : IsManifold I (1 + 1) M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
  have hpair : ∀ Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _),
      g₁.inner x (covDerivConnectionDifference (I := I) g₂ g₁ W X Y x) (Z x) =
        g₁.inner x (covDerivConnectionDifference (I := I) g₂ g₁ W' X' Y' x) (Z x) := by
    intro Z
    have h1 := connectionDifference_koszul_deriv (I := I) g₁ g₂ W X Y Z x
    have h2 := connectionDifference_koszul_deriv (I := I) g₁ g₂ W' X' Y' Z x
    simp only [← Tensor0SBundle.totalNabla0SFun_apply_section] at h1 h2
    rw [hW, hX, hY] at h1
    have h3 := h1.trans h2.symm
    linarith [h3]
  set a : TangentSpace I x := covDerivConnectionDifference (I := I) g₂ g₁ W X Y x with ha
  set b : TangentSpace I x := covDerivConnectionDifference (I := I) g₂ g₁ W' X' Y' x with hb
  have hZ := hpair (extSec (I := I) x (a - b))
  rw [extSec_apply] at hZ
  have hsym1 : g₁.inner x a (a - b) = g₁.inner x (a - b) a :=
    g₁.symm x a (a - b)
  have hsym2 : g₁.inner x b (a - b) = g₁.inner x (a - b) b :=
    g₁.symm x b (a - b)
  have hzero : g₁.inner x (a - b) (a - b) = 0 := by
    rw [map_sub, ← hsym1, ← hsym2, hZ, sub_self]
  have hsub : a - b = 0 := by
    by_contra hne
    exact (ne_of_gt (g₁.pos x (a - b) hne)) hzero
  exact sub_eq_zero.mp hsub

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem covD_eq_ext
    (g₂ g₁ : SmoothRiemannianMetric I M)
    (W X Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) (x : M) :
    covDerivConnectionDifference (I := I) g₂ g₁ W X Y x =
      covDerivConnectionDifference (I := I) g₂ g₁
        (extSec (I := I) x (W x))
        (extSec (I := I) x (X x))
        (extSec (I := I) x (Y x)) x := by
  apply covD_congr (I := I) g₂ g₁ W X Y
    (extSec (I := I) x (W x))
    (extSec (I := I) x (X x))
    (extSec (I := I) x (Y x))
  all_goals simp

noncomputable def palatiniJet1At
    (gBase g₀ : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z : TangentSpace I x) : TangentSpace I x :=
  covDerivPalatini (I := I) gBase g₀
    (extSec (I := I) x D) (extSec (I := I) x X)
    (extSec (I := I) x Y) (extSec (I := I) x Z) x

def palatiniOneC (Λ : ℝ) : ℝ :=
  2 * (3 / 2 * Λ ^ 5 * Λ + 9 / 2 * Λ ^ 6 * Λ * Λ + 3 * Λ ^ 7 * Λ ^ 3) +
    4 * (3 / 2 * Λ ^ 3 * Λ) * (3 / 2 * Λ ^ 4 * (Λ + Λ * Λ ^ 2))


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_aux_p
    (C₀ C₁ a b d x y z : ℝ)
    (hC₁0 : 0 ≤ C₁)
    (hd : 0 ≤ d) (hx : 0 ≤ x)
    (h1 : a ≤ C₁ * d * x * b)
    (h2 : b ≤ C₀ * y * z) :
    a ≤ C₀ * C₁ * (d * x * y * z) := by
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₁ * d * x)
  calc
    a ≤ C₁ * d * x * b := h1
    _ ≤ C₁ * d * x * (C₀ * y * z) := hmul
    _ = C₀ * C₁ * (d * x * y * z) := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_aux_r
    (C₀ C₁ a b d x y z : ℝ)
    (hC₁0 : 0 ≤ C₁)
    (hd : 0 ≤ d) (hx : 0 ≤ x)
    (h1 : a ≤ C₁ * d * x * b)
    (h2 : b ≤ C₀ * y * z) :
    a ≤ C₀ * C₁ * (d * y * x * z) := by
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₁ * d * x)
  calc
    a ≤ C₁ * d * x * b := h1
    _ ≤ C₁ * d * x * (C₀ * y * z) := hmul
    _ = C₀ * C₁ * (d * y * x * z) := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_aux_q
    (C₀ C₁ a b d x y z : ℝ)
    (hC₀0 : 0 ≤ C₀) (hx : 0 ≤ x)
    (h1 : a ≤ C₀ * b * x)
    (h2 : b ≤ C₁ * d * y * z) :
    a ≤ C₀ * C₁ * (d * x * y * z) := by
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₀ * x)
  calc
    a ≤ C₀ * b * x := h1
    _ ≤ C₀ * x * (C₁ * d * y * z) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    _ = C₀ * C₁ * (d * x * y * z) := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_aux_s
    (C₀ C₁ a b d x y z : ℝ)
    (hC₀0 : 0 ≤ C₀) (hy : 0 ≤ y)
    (h1 : a ≤ C₀ * b * y)
    (h2 : b ≤ C₁ * d * x * z) :
    a ≤ C₀ * C₁ * (d * x * y * z) := by
  have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C₀ * y)
  calc
    a ≤ C₀ * b * y := h1
    _ ≤ C₀ * y * (C₁ * d * x * z) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    _ = C₀ * C₁ * (d * x * y * z) := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_P1
    (gBase g₀ : SmoothRiemannianMetric I M) {x : M}
    (L : TangentSpace I x → ℝ) (D X : TangentSpace I x)
    (Ds Xs AYZs : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (P : TangentSpace I x) (C₁ : ℝ)
    (hL : ∀ v, L v = Real.sqrt (gBase.inner x v v))
    (hP : P = covDerivConnectionDifference (I := I) gBase g₀ Ds Xs AYZs x)
    (hD : Ds x = D) (hX : Xs x = X)
    (h : Real.sqrt (gBase.inner x (covDerivConnectionDifference (I := I) gBase g₀ Ds Xs AYZs x)
          (covDerivConnectionDifference (I := I) gBase g₀ Ds Xs AYZs x)) ≤
        C₁ * Real.sqrt (gBase.inner x (Ds x) (Ds x)) *
          Real.sqrt (gBase.inner x (Xs x) (Xs x)) *
          Real.sqrt (gBase.inner x (AYZs x) (AYZs x))) :
    L P ≤ C₁ * L D * L X * L (AYZs x) := by
  rw [hL P, hL D, hL X, hL (AYZs x)]
  simpa [hP, hD, hX] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_R1
    (gBase g₀ : SmoothRiemannianMetric I M) {x : M}
    (L : TangentSpace I x → ℝ) (D Y : TangentSpace I x)
    (Ds Ys AXZs : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (R : TangentSpace I x) (C₁ : ℝ)
    (hL : ∀ v, L v = Real.sqrt (gBase.inner x v v))
    (hR : R = covDerivConnectionDifference (I := I) gBase g₀ Ds Ys AXZs x)
    (hD : Ds x = D) (hY : Ys x = Y)
    (h : Real.sqrt (gBase.inner x (covDerivConnectionDifference (I := I) gBase g₀ Ds Ys AXZs x)
          (covDerivConnectionDifference (I := I) gBase g₀ Ds Ys AXZs x)) ≤
        C₁ * Real.sqrt (gBase.inner x (Ds x) (Ds x)) *
          Real.sqrt (gBase.inner x (Ys x) (Ys x)) *
          Real.sqrt (gBase.inner x (AXZs x) (AXZs x))) :
    L R ≤ C₁ * L D * L Y * L (AXZs x) := by
  rw [hL R, hL D, hL Y, hL (AXZs x)]
  simpa [hR, hD, hY] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatini_conn_tail
    (gBase : SmoothRiemannianMetric I M) {x : M}
    (L : TangentSpace I x → ℝ)
    (A B P Q R S : TangentSpace I x)
    (C₂ C₀ C₁ prod : ℝ)
    (hL : ∀ v, L v = Real.sqrt (gBase.inner x v v))
    (hA : L A ≤ C₂ * prod) (hB : L B ≤ C₂ * prod)
    (hP : L P ≤ C₀ * C₁ * prod) (hQ : L Q ≤ C₀ * C₁ * prod)
    (hR : L R ≤ C₀ * C₁ * prod) (hS : L S ≤ C₀ * C₁ * prod) :
    Real.sqrt (gBase.inner x ((A - B) + ((P + Q) - (R + S)))
      ((A - B) + ((P + Q) - (R + S)))) ≤
      (2 * C₂ + 4 * C₀ * C₁) * prod := by
  have hsub : ∀ u v : TangentSpace I x, L (u - v) ≤ L u + L v := by
    intro u v
    rw [hL (u - v), hL u, hL v]
    have hneg : Real.sqrt (gBase.inner x (-v) (-v)) = Real.sqrt (gBase.inner x v v) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
        Geometry.Riemannian.sqrt_inner_smul (I := I) gBase x (-1 : ℝ) v
    calc
      Real.sqrt (gBase.inner x (u - v) (u - v))
          = Real.sqrt (gBase.inner x (u + -v) (u + -v)) := by rw [sub_eq_add_neg]
      _ ≤ Real.sqrt (gBase.inner x u u) + Real.sqrt (gBase.inner x (-v) (-v)) :=
        Geometry.Riemannian.sqrt_inner_add_le (I := I) gBase x u (-v)
      _ = Real.sqrt (gBase.inner x u u) + Real.sqrt (gBase.inner x v v) := by rw [hneg]
  have hleft : L (A - B) ≤ L A + L B := hsub A B
  have hpq : L (P + Q) ≤ L P + L Q := by
    rw [hL (P + Q), hL P, hL Q]
    exact Geometry.Riemannian.sqrt_inner_add_le (I := I) gBase x P Q
  have hrs : L (R + S) ≤ L R + L S := by
    rw [hL (R + S), hL R, hL S]
    exact Geometry.Riemannian.sqrt_inner_add_le (I := I) gBase x R S
  have hright : L ((P + Q) - (R + S)) ≤ (L P + L Q) + (L R + L S) :=
    le_trans (hsub (P + Q) (R + S)) (add_le_add hpq hrs)
  calc
    Real.sqrt (gBase.inner x ((A - B) + ((P + Q) - (R + S)))
        ((A - B) + ((P + Q) - (R + S)))) = L ((A - B) + ((P + Q) - (R + S))) := by
      rw [hL ((A - B) + ((P + Q) - (R + S)))]
    _ ≤ L (A - B) + L ((P + Q) - (R + S)) := by
      rw [hL ((A - B) + ((P + Q) - (R + S))), hL (A - B), hL ((P + Q) - (R + S))]
      exact Geometry.Riemannian.sqrt_inner_add_le (I := I) gBase x (A - B) ((P + Q) - (R + S))
    _ ≤ (L A + L B) + ((L P + L Q) + (L R + L S)) := by
      exact add_le_add hleft hright
    _ ≤ (C₂ * prod + C₂ * prod) +
        ((C₀ * C₁ * prod + C₀ * C₁ * prod) +
          (C₀ * C₁ * prod + C₀ * C₁ * prod)) := by
      gcongr
    _ = (2 * C₂ + 4 * C₀ * C₁) * prod := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem uniformPalatini1_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (palatiniJet1At (I := I) gBase g₀ x D X Y Z)
          (palatiniJet1At (I := I) gBase g₀ x D X Y Z)) ≤
        palatiniOneC Λ * Real.sqrt (gBase.inner x D D) *
          Real.sqrt (gBase.inner x X X) *
          Real.sqrt (gBase.inner x Y Y) *
          Real.sqrt (gBase.inner x Z Z) := by
  classical
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _hx v => hcomp x v⟩
  let C₀ : ℝ := 3 / 2 * Λ ^ 3 * Λ
  have hC₀0 : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hC₀ : ∀ (x : M) (v w : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)) ≤
        C₀ * Real.sqrt (gBase.inner x v v) *
          Real.sqrt (gBase.inner x w w) := by
    intro x v w
    have h := connectionDifference_gJet_le (I := I) hEq hjet1 (Set.mem_univ x) w v
    unfold DifferentialGeometry.PDE.DeTurck.connectionDifference
      DifferentialGeometry.Geometry.Connection.LeviCivita
    simpa [C₀, mul_assoc, mul_left_comm, mul_comm] using h
  let C₁ : ℝ := 3 / 2 * Λ ^ 4 * (Λ + Λ * Λ ^ 2)
  have hC₁0 : 0 ≤ C₁ := by
    dsimp [C₁]
    positivity
  have hC₁ : ∀ (x : M) (v w u : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)
          (covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x w)
            (smoothExtensionTangent (I := I) x u) x)) ≤
        C₁ * Real.sqrt (gBase.inner x v v) *
          Real.sqrt (gBase.inner x w w) *
          Real.sqrt (gBase.inner x u u) := by
    intro x v w u
    simpa [C₁] using
      covDerivConnectionDifference_gJet_le (I := I) hEq hjet1 hjet2
        (Set.mem_univ x) v w u
  let C₂ : ℝ :=
    3 / 2 * Λ ^ 5 * Λ + 9 / 2 * Λ ^ 6 * Λ * Λ + 3 * Λ ^ 7 * Λ ^ 3
  have hC₂0 : 0 ≤ C₂ := by
    dsimp [C₂]
    positivity
  intro x D X Y Z
  let Ds := extSec (I := I) x D
  let Xs := extSec (I := I) x X
  let Ys := extSec (I := I) x Y
  let Zs := extSec (I := I) x Z
  let A₂xy : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference (I := I) gBase g₀ Ds Xs Ys Zs x
  let A₂yx : TangentSpace I x :=
    DifferentialGeometry.Geometry.Curvature.secondCovDerivConnectionDifference (I := I) gBase g₀ Ds Ys Xs Zs x
  let AYZs : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk
      (diffSec (LeviCivita (I := I) gBase) (LeviCivita (I := I) g₀) Ys Zs)
      (by
        apply diffSec_contMDiff
        · exact Ys.contMDiff
        · simpa using Zs.contMDiff)
  let AXZs : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk
      (diffSec (LeviCivita (I := I) gBase) (LeviCivita (I := I) g₀) Xs Zs)
      (by
        apply diffSec_contMDiff
        · exact Xs.contMDiff
        · simpa using Zs.contMDiff)
  let Cdyzs : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk
      (fun p => covDerivConnectionDifference (I := I) gBase g₀ Ds Ys Zs p)
      (by
        simpa [Ds, Ys, Zs] using
          covDerivConnectionDifference_contMDiff (I := I) gBase g₀ Ds Ys Zs)
  let Cdxzs : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    ContMDiffSection.mk
      (fun p => covDerivConnectionDifference (I := I) gBase g₀ Ds Xs Zs p)
      (by
        simpa [Ds, Xs, Zs] using
          covDerivConnectionDifference_contMDiff (I := I) gBase g₀ Ds Xs Zs)
  let P : TangentSpace I x :=
    covDerivConnectionDifference (I := I) gBase g₀ Ds Xs AYZs x
  let Q : TangentSpace I x :=
    diffSec (LeviCivita (I := I) gBase) (LeviCivita (I := I) g₀) Xs Cdyzs x
  let R : TangentSpace I x :=
    covDerivConnectionDifference (I := I) gBase g₀ Ds Ys AXZs x
  let S : TangentSpace I x :=
    diffSec (LeviCivita (I := I) gBase) (LeviCivita (I := I) g₀) Ys Cdxzs x
  let L : TangentSpace I x → ℝ := fun v => Real.sqrt (gBase.inner x v v)
  let prod4 : ℝ := L D * L X * L Y * L Z
  have hsplit :
      palatiniJet1At (I := I) gBase g₀ x D X Y Z =
        A₂xy - A₂yx + (P + Q) - (R + S) := by
    simpa [palatiniJet1At, Ds, Xs, Ys, Zs, A₂xy, A₂yx,
      AYZs, AXZs, Cdyzs, Cdxzs, P, Q, R, S] using
      covDerivPal_eq (I := I) gBase g₀ Ds Xs Ys Zs x
  have hprod40 : 0 ≤ prod4 := by
    dsimp [prod4, L]
    positivity
  have hA₂xy : L A₂xy ≤ C₂ * prod4 := by
    simpa [A₂xy, Ds, Xs, Ys, Zs, extSec, L, prod4, C₂,
      mul_assoc] using
      CheegerGromovCompactness.second_covariant_derivative_connection_difference_norm_le (I := I) hEq hjet1 hjet2 hjet3
        (Set.mem_univ x) D X Y Z
  have hA₂yx : L A₂yx ≤ C₂ * prod4 := by
    have h := CheegerGromovCompactness.second_covariant_derivative_connection_difference_norm_le (I := I)
      hEq hjet1 hjet2 hjet3 (Set.mem_univ x) D Y X Z
    simpa [A₂yx, Ds, Xs, Ys, Zs, extSec, L, prod4, C₂, mul_assoc,
      mul_left_comm, mul_comm] using h
  have hAYZ : L (AYZs x) ≤ C₀ * L Y * L Z := by
    have h := hC₀ x Z Y
    simpa [AYZs, Ys, Zs, L, DifferentialGeometry.PDE.DeTurck.connectionDifference,
      diffSec, mul_assoc, mul_left_comm, mul_comm] using h
  have hAXZ : L (AXZs x) ≤ C₀ * L X * L Z := by
    have h := hC₀ x Z X
    simpa [AXZs, Xs, Zs, L, DifferentialGeometry.PDE.DeTurck.connectionDifference,
      diffSec, mul_assoc, mul_left_comm, mul_comm] using h
  have hCdyz : L (Cdyzs x) ≤ C₁ * L D * L Y * L Z := by
    have h := hC₁ x D Y Z
    change Real.sqrt (gBase.inner x
        (covDerivConnectionDifference (I := I) gBase g₀
          (extSec (I := I) x D) (extSec (I := I) x Y) (extSec (I := I) x Z) x)
        (covDerivConnectionDifference (I := I) gBase g₀
          (extSec (I := I) x D) (extSec (I := I) x Y) (extSec (I := I) x Z) x)) ≤
      C₁ * Real.sqrt (gBase.inner x D D) * Real.sqrt (gBase.inner x Y Y) *
        Real.sqrt (gBase.inner x Z Z)
    have hD :
        (extSec (I := I) x D : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x D := rfl
    have hY :
        (extSec (I := I) x Y : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x Y := rfl
    have hZ :
        (extSec (I := I) x Z : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x Z := rfl
    rw [hD, hY, hZ]
    exact h
  have hCdxz : L (Cdxzs x) ≤ C₁ * L D * L X * L Z := by
    have h := hC₁ x D X Z
    change Real.sqrt (gBase.inner x
        (covDerivConnectionDifference (I := I) gBase g₀
          (extSec (I := I) x D) (extSec (I := I) x X) (extSec (I := I) x Z) x)
        (covDerivConnectionDifference (I := I) gBase g₀
          (extSec (I := I) x D) (extSec (I := I) x X) (extSec (I := I) x Z) x)) ≤
      C₁ * Real.sqrt (gBase.inner x D D) * Real.sqrt (gBase.inner x X X) *
        Real.sqrt (gBase.inner x Z Z)
    have hD :
        (extSec (I := I) x D : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x D := rfl
    have hX :
        (extSec (I := I) x X : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x X := rfl
    have hZ :
        (extSec (I := I) x Z : (p : M) → TangentSpace I p) =
          smoothExtensionTangent (I := I) x Z := rfl
    rw [hD, hX, hZ]
    exact h
  have hR : L R ≤ C₀ * C₁ * prod4 := by
    have heq :
        covDerivConnectionDifference (I := I) gBase g₀ Ds Ys AXZs x =
          covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) x (Ds x))
            (smoothExtensionTangent (I := I) x (Ys x))
            (smoothExtensionTangent (I := I) x (AXZs x)) x := by
      simpa [extSec] using covD_eq_ext (I := I) gBase g₀ Ds Ys AXZs x
    have h := hC₁ x (Ds x) (Ys x) (AXZs x)
    rw [← heq] at h
    have hR1 : L R ≤ C₁ * L D * L Y * L (AXZs x) :=
      palatini_R1 gBase g₀ L D Y Ds Ys AXZs R C₁
        (fun _ => rfl) rfl (by simp [Ds]) (by simp [Ys]) h
    exact palatini_aux_r C₀ C₁ (L R) (L (AXZs x)) (L D) (L Y) (L X) (L Z)
      hC₁0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hR1 hAXZ
  have hP : L P ≤ C₀ * C₁ * prod4 := by
    have heq :
        covDerivConnectionDifference (I := I) gBase g₀ Ds Xs AYZs x =
          covDerivConnectionDifference (I := I) gBase g₀
            (smoothExtensionTangent (I := I) x (Ds x))
            (smoothExtensionTangent (I := I) x (Xs x))
            (smoothExtensionTangent (I := I) x (AYZs x)) x := by
      simpa [extSec] using covD_eq_ext (I := I) gBase g₀ Ds Xs AYZs x
    have h := hC₁ x (Ds x) (Xs x) (AYZs x)
    rw [← heq] at h
    have hP1 : L P ≤ C₁ * L D * L X * L (AYZs x) :=
      palatini_P1 gBase g₀ L D X Ds Xs AYZs P C₁
        (fun _ => rfl) rfl (by simp [Ds]) (by simp [Xs]) h
    exact palatini_aux_p C₀ C₁ (L P) (L (AYZs x)) (L D) (L X) (L Y) (L Z)
      hC₁0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hP1 hAYZ
  have hQ : L Q ≤ C₀ * C₁ * prod4 := by
    have h := hC₀ x (Cdyzs x) (Xs x)
    exact palatini_aux_q C₀ C₁ (L Q) (L (Cdyzs x)) (L D) (L X) (L Y) (L Z)
      hC₀0 (Real.sqrt_nonneg _)
      (by simpa [Q, Cdyzs, Xs, L, DifferentialGeometry.PDE.DeTurck.connectionDifference,
        diffSec] using h)
      hCdyz
  have hS : L S ≤ C₀ * C₁ * prod4 := by
    have h := hC₀ x (Cdxzs x) (Ys x)
    exact palatini_aux_s C₀ C₁ (L S) (L (Cdxzs x)) (L D) (L X) (L Y) (L Z)
      hC₀0 (Real.sqrt_nonneg _)
      (by simpa [S, Cdxzs, Ys, L, DifferentialGeometry.PDE.DeTurck.connectionDifference,
        diffSec] using h)
      hCdxz
  have hcore :
      Real.sqrt (gBase.inner x
        ((A₂xy - A₂yx) + ((P + Q) - (R + S)))
        ((A₂xy - A₂yx) + ((P + Q) - (R + S)))) ≤
        (2 * C₂ + 4 * C₀ * C₁) * prod4 :=
    palatini_conn_tail gBase L A₂xy A₂yx P Q R S C₂ C₀ C₁ prod4
      (fun _ => rfl) hA₂xy hA₂yx hP hQ hR hS
  calc
    Real.sqrt (gBase.inner x
        (palatiniJet1At (I := I) gBase g₀ x D X Y Z)
        (palatiniJet1At (I := I) gBase g₀ x D X Y Z)) =
        Real.sqrt (gBase.inner x
          ((A₂xy - A₂yx) + ((P + Q) - (R + S)))
          ((A₂xy - A₂yx) + ((P + Q) - (R + S)))) := by
          rw [hsplit]
          congr 1
          abel_nf
    _ ≤ (2 * C₂ + 4 * C₀ * C₁) * prod4 := hcore
    _ = (2 * C₂ + 4 * C₀ * C₁) *
        Real.sqrt (gBase.inner x D D) *
        Real.sqrt (gBase.inner x X X) *
        Real.sqrt (gBase.inner x Y Y) *
        Real.sqrt (gBase.inner x Z Z) := by
      dsimp [prod4, L]
      ring
    _ = palatiniOneC Λ * Real.sqrt (gBase.inner x D D) *
        Real.sqrt (gBase.inner x X X) *
        Real.sqrt (gBase.inner x Y Y) *
        Real.sqrt (gBase.inner x Z Z) := by
      dsimp [palatiniOneC, C₀, C₁, C₂]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem uniformPalatini1
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (D X Y Z : TangentSpace I x),
        Real.sqrt (gBase.inner x
            (palatiniJet1At (I := I) gBase g₀ x D X Y Z)
            (palatiniJet1At (I := I) gBase g₀ x D X Y Z)) ≤
          C * Real.sqrt (gBase.inner x D D) *
            Real.sqrt (gBase.inner x X X) *
            Real.sqrt (gBase.inner x Y Y) *
            Real.sqrt (gBase.inner x Z Z) := by
  refine ⟨palatiniOneC Λ, ?_, ?_⟩
  · unfold palatiniOneC
    positivity
  · exact uniformPalatini1_le (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2 hjet3

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/JetComparison/PalatiniFirstDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/FirstJet.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq
   riemannianFiberNormSq_nonneg)

set_option autoImplicit false

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Laplacian

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold I (1 + 1) M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞)
    (by decide : ((1 : WithTop ℕ∞) + 1) ≤ ∞)
private local instance :
    ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
  TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := 1)

private noncomputable def extSec1 (x : M) (v : TangentSpace I x) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _) :=
  ContMDiffSection.mk (smoothExtensionTangent (I := I) x v)
    (smoothExtensionTangent_contMDiff (I := I) x v)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] private theorem extSec1_apply (x : M) (v : TangentSpace I x) :
    extSec1 (I := I) x v x = v :=
  smoothExtensionTangent_eq (I := I) x v

noncomputable def curvConnAt
    (gBase g₀ : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z : TangentSpace I x) : TangentSpace I x :=
  let A := DeTurck.connectionDifference (I := I) g₀ gBase x
  let R := riemannOp (cov := LeviCivita (I := I) g₀) x
  A (R X Y Z) D -
      R (A X D) Y Z -
    R X (A Y D) Z -
  R X Y (A Z D)


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem nablaRm_split
    (gBase g₀ : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z : TangentSpace I x) :
    nablaRiemannOp (I := I) g₀ x D X Y Z =
      curvConnAt (I := I) gBase g₀ x D X Y Z +
        covDerivPalatini (I := I) gBase g₀
          (extSec1 (I := I) x D) (extSec1 (I := I) x X)
          (extSec1 (I := I) x Y) (extSec1 (I := I) x Z) x +
        nablaRiemannOp (I := I) gBase x D X Y Z := by
  classical
  let Ds := extSec1 (I := I) x D
  let Xs := extSec1 (I := I) x X
  let Ys := extSec1 (I := I) x Y
  let Zs := extSec1 (I := I) x Z
  let covB := LeviCivita (I := I) gBase
  let cov₀ := LeviCivita (I := I) g₀
  let Rsec : Π p : M, TangentSpace I p := fun p =>
    connectionRiemannCurvatureField (I := I) cov₀
      (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p
  have hcov₀ : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) cov₀ (∞ : WithTop ℕ∞) := by
    dsimp only [cov₀]
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
    exact leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g₀
  have hR : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% Rsec) :=
    fun p => by
      simpa [Rsec] using
        CovariantDerivative.curvField_contMDiffAt
          (I := I) cov₀ hcov₀ Xs Ys Zs p
  have houter0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    ((hR x).mdifferentiableAt (by simp)) (Ds x)
  have hX0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Xs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have hY0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Ys.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have hZ0 := DeTurck.connectionDifference_apply (I := I) g₀ gBase
    (Zs.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) (Ds x)
  have houter :
      cov₀.toFun Rsec x (Ds x) =
        covB.toFun Rsec x (Ds x) +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Rsec x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp houter0.symm
    simpa [covB, cov₀, add_comm] using h
  have hX :
      covApply cov₀ (fun p => Ds p) (fun p => Xs p) x =
        covApply covB (fun p => Ds p) (fun p => Xs p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Xs x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hX0.symm
    simpa [covApply, covB, cov₀, add_comm] using h
  have hY :
      covApply cov₀ (fun p => Ds p) (fun p => Ys p) x =
        covApply covB (fun p => Ds p) (fun p => Ys p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Ys x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hY0.symm
    simpa [covApply, covB, cov₀, add_comm] using h
  have hZ :
      covApply cov₀ (fun p => Ds p) (fun p => Zs p) x =
        covApply covB (fun p => Ds p) (fun p => Zs p) x +
          DeTurck.connectionDifference (I := I) g₀ gBase x (Zs x) (Ds x) := by
    have h := (sub_eq_iff_eq_add).mp hZ0.symm
    simpa [covApply, covB, cov₀, add_comm] using h
  have houterRaw :
      (LeviCivita (I := I) g₀).toFun
          (fun p : M =>
            connectionRiemannCurvatureField (I := I) (LeviCivita (I := I) g₀)
              (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p)
          x (Ds x) =
        (LeviCivita (I := I) gBase).toFun
            (fun p : M =>
              connectionRiemannCurvatureField (I := I) (LeviCivita (I := I) g₀)
                (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) p)
            x (Ds x) +
          DeTurck.connectionDifference (I := I) g₀ gBase x
            (connectionRiemannCurvatureField (I := I) (LeviCivita (I := I) g₀)
              (fun q : M => Xs q) (fun q : M => Ys q) (fun q : M => Zs q) x)
            (Ds x) := by
    simpa [covB, cov₀, Rsec] using houter
  have hconn :
      curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x -
          mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x =
        curvConnAt (I := I) gBase g₀ x D X Y Z := by
    let : NormedAddCommGroup
        (TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let : NormedAddCommGroup
        (TangentSpace I x →L[ℝ]
          TangentSpace I x →L[ℝ] TangentSpace I x) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hDX₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Xs p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Xs.contMDiff
    have hDY₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Ys p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Ys.contMDiff
    have hDZ₀ : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply cov₀ (fun p => Ds p) (fun p => Zs p))) :=
      covApply_contMDiff (cov := cov₀) Ds.contMDiff Zs.contMDiff
    have hDXB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Xs p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Xs.contMDiff
    have hDYB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Ys p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Ys.contMDiff
    have hDZB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞)
        (T% (covApply covB (fun p => Ds p) (fun p => Zs p))) :=
      covApply_contMDiff (cov := covB) Ds.contMDiff Zs.contMDiff
    have hRop_of
        (A B C : (p : M) → TangentSpace I p)
        (hA : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% A))
        (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% B))
        (hC : ContMDiff I (I.prod 𝓘(ℝ, E)) (∞ : WithTop ℕ∞) (T% C)) :
        connectionRiemannCurvatureField (I := I) cov₀ A B C x =
          riemannOp (cov := cov₀) x (A x) (B x) (C x) := by
      change riemannSec cov₀ A B C x =
        riemannOp (cov := cov₀) x (A x) (B x) (C x)
      exact (riemannOp_apply_smooth (cov := cov₀) hA hB hC).symm
    have hRXYZ := hRop_of (fun p => Xs p) (fun p => Ys p) (fun p => Zs p)
      Xs.contMDiff Ys.contMDiff Zs.contMDiff
    have hRDX₀ := hRop_of
      (fun p => cov₀.toFun (fun q => Xs q) p (Ds p))
      (fun p => Ys p) (fun p => Zs p)
      (by simpa only [covApply] using hDX₀) Ys.contMDiff Zs.contMDiff
    have hRDXB := hRop_of
      (fun p => covB.toFun (fun q => Xs q) p (Ds p))
      (fun p => Ys p) (fun p => Zs p)
      (by simpa only [covApply] using hDXB) Ys.contMDiff Zs.contMDiff
    have hRDY₀ := hRop_of
      (fun p => Xs p) (fun p => cov₀.toFun (fun q => Ys q) p (Ds p))
      (fun p => Zs p) Xs.contMDiff
      (by simpa only [covApply] using hDY₀) Zs.contMDiff
    have hRDYB := hRop_of
      (fun p => Xs p) (fun p => covB.toFun (fun q => Ys q) p (Ds p))
      (fun p => Zs p) Xs.contMDiff
      (by simpa only [covApply] using hDYB) Zs.contMDiff
    have hRDZ₀ := hRop_of
      (fun p => Xs p) (fun p => Ys p)
      (fun p => cov₀.toFun (fun q => Zs q) p (Ds p))
      Xs.contMDiff Ys.contMDiff (by simpa only [covApply] using hDZ₀)
    have hRDZB := hRop_of
      (fun p => Xs p) (fun p => Ys p)
      (fun p => covB.toFun (fun q => Zs q) p (Ds p))
      Xs.contMDiff Ys.contMDiff (by simpa only [covApply] using hDZB)
    have hXRaw :
        cov₀.toFun (fun p => Xs p) x (Ds x) =
          covB.toFun (fun p => Xs p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Xs x) (Ds x) := by
      simpa only [covApply] using hX
    have hYRaw :
        cov₀.toFun (fun p => Ys p) x (Ds x) =
          covB.toFun (fun p => Ys p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Ys x) (Ds x) := by
      simpa only [covApply] using hY
    have hZRaw :
        cov₀.toFun (fun p => Zs p) x (Ds x) =
          covB.toFun (fun p => Zs p) x (Ds x) +
            DeTurck.connectionDifference (I := I) g₀ gBase x (Zs x) (Ds x) := by
      simpa only [covApply] using hZ
    unfold curvCovDerivOpAt mixedCurvDeriv curvConnAt
    simp only [cov₀]
    rw [houterRaw, hRXYZ, hRDX₀, hRDXB, hRDY₀, hRDYB, hRDZ₀, hRDZB]
    rw [hXRaw, hYRaw, hZRaw]
    simp only [map_add, add_apply]
    simp only [Ds, Xs, Ys, Zs, cov₀, extSec1_apply]
    abel
  have hpal := mixed_sub_eq_pal (I := I) gBase g₀ Ds Xs Ys Zs x
  have h₀ := nablaRiemannOp_eq (I := I) g₀ Ds Xs Ys Zs x
  have hB := nablaRiemannOp_eq (I := I) gBase Ds Xs Ys Zs x
  have hB' :
      curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x =
        nablaRiemannOp (I := I) gBase x (Ds x) (Xs x) (Ys x) (Zs x) := by
    dsimp only [covB]
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
    exact hB.symm
  simpa [Ds, Xs, Ys, Zs, covB, cov₀] using
    calc
      nablaRiemannOp (I := I) g₀ x (Ds x) (Xs x) (Ys x) (Zs x) =
          curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x := by
            dsimp only [cov₀]
            rw [LeviCivita_eq_leviCivitaConnectionOfMetric]
            exact h₀
      _ = (curvCovDerivOpAt (I := I) cov₀ Ds Xs Ys Zs x -
            mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x) +
          (mixedCurvDeriv (I := I) gBase g₀ Ds Xs Ys Zs x -
            curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x) +
          curvCovDerivOpAt (I := I) covB Ds Xs Ys Zs x := by abel
      _ = curvConnAt (I := I) gBase g₀ x D X Y Z +
          covDerivPalatini (I := I) gBase g₀ Ds Xs Ys Zs x +
          nablaRiemannOp (I := I) gBase x (Ds x) (Xs x) (Ys x) (Zs x) := by
            rw [hconn, hpal, hB']

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem jet1_eval (g : SmoothRiemannianMetric I M) (x : M)
    (D X Y Z W : TangentSpace I x) :
    iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x
        (vec5 (I := I) D X Y Z W) =
      g.inner x W (nablaRiemannOp (I := I) g x D X Y Z) :=
  nablaRm04_apply (I := I) (M := M) g x D X Y Z W

private theorem sqrt_cancel {q A : ℝ}
    (hq : 0 ≤ q) (hA : 0 ≤ A) (h : q ^ 2 ≤ A * q) :
    q ≤ A := by
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    exact hA
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hqpos

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem base_le_scaled
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (x : M) (v : TangentSpace I x) :
    gBase.inner x v v ≤ Λ * g₀.inner x v v := by
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le one_pos hΛ
  have hz := mul_le_mul_of_nonneg_left (hcomp x v).1 hΛ0.le
  rwa [← mul_assoc, mul_inv_cancel₀ hΛ0.ne', one_mul] at hz

private theorem sqrt_scaled {a b Λ : ℝ}
    (hΛ : 0 ≤ Λ) (h : a ≤ Λ * b) :
    Real.sqrt a ≤ Real.sqrt Λ * Real.sqrt b := by
  calc
    Real.sqrt a ≤ Real.sqrt (Λ * b) := Real.sqrt_le_sqrt h
    _ = Real.sqrt Λ * Real.sqrt b := Real.sqrt_mul hΛ b

private theorem sqrt_sq_mul3 {F a b c : ℝ}
    (hF : 0 ≤ F) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (F ^ 2 * a * b * c) =
      F * Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  rw [show F ^ 2 * a * b * c = F ^ 2 * (a * (b * c)) by ring,
    Real.sqrt_mul (sq_nonneg F), Real.sqrt_sq hF,
    Real.sqrt_mul ha, Real.sqrt_mul hb]
  ring

noncomputable def curvConnC (Λ Kb : ℝ) : ℝ :=
  4 * (Real.sqrt Λ) ^ 3 * (3 / 2 * Λ ^ 3 * Λ) *
    (Λ ^ 2 * (riemannDiffC Λ Λ Λ + Real.sqrt Kb))

noncomputable def rmOneOpC (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  curvConnC Λ Kb₀ + (Real.sqrt Λ) ^ 5 * palatiniOneC Λ +
    (Real.sqrt Λ) ^ 5 * Kb₁

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curv_aux_outer
    (S C₀ F a b c d e f g h i : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C₀)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : a ≤ S * b) (h2 : b ≤ C₀ * c * d)
    (h3 : c ≤ S * e) (h4 : d ≤ S * f)
    (h5 : e ≤ F * g * h * i) :
    a ≤ S ^ 3 * C₀ * F * f * g * h * i := by
  calc
    a ≤ S * b := h1
    _ ≤ S * (C₀ * c * d) := by gcongr
    _ ≤ S * (C₀ * (S * e) * (S * f)) := by gcongr
    _ ≤ S * (C₀ * (S * (F * g * h * i)) * (S * f)) := by gcongr
    _ = S ^ 3 * C₀ * F * f * g * h * i := by ring

private lemma curv_aux_x
    (S C₀ F a b c d e f g h i : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C₀) (hF : 0 ≤ F)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (h1 : a ≤ F * e * h * i)
    (h2 : e ≤ S * b)
    (h3 : b ≤ C₀ * c * d)
    (h4 : c ≤ S * g)
    (h5 : d ≤ S * f) :
    a ≤ S ^ 3 * C₀ * F * f * g * h * i := by
  calc
    a ≤ F * e * h * i := h1
    _ ≤ F * (S * b) * h * i := by gcongr
    _ ≤ F * (S * (C₀ * c * d)) * h * i := by gcongr
    _ ≤ F * (S * (C₀ * (S * g) * (S * f))) * h * i := by gcongr
    _ = S ^ 3 * C₀ * F * f * g * h * i := by ring

private lemma curv_aux_y
    (S C₀ F a b c d e f g h i : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C₀) (hF : 0 ≤ F)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (h1 : a ≤ F * g * e * i)
    (h2 : e ≤ S * b)
    (h3 : b ≤ C₀ * c * d)
    (h4 : c ≤ S * h)
    (h5 : d ≤ S * f) :
    a ≤ S ^ 3 * C₀ * F * f * g * h * i := by
  calc
    a ≤ F * g * e * i := h1
    _ ≤ F * g * (S * b) * i := by gcongr
    _ ≤ F * g * (S * (C₀ * c * d)) * i := by gcongr
    _ ≤ F * g * (S * (C₀ * (S * h) * (S * f))) * i := by gcongr
    _ = S ^ 3 * C₀ * F * f * g * h * i := by ring

private lemma curv_aux_z
    (S C₀ F a b c d e f g h i : ℝ)
    (hS : 0 ≤ S) (hC : 0 ≤ C₀) (hF : 0 ≤ F)
    (hd : 0 ≤ d) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (h1 : a ≤ F * g * h * e)
    (h2 : e ≤ S * b)
    (h3 : b ≤ C₀ * c * d)
    (h4 : c ≤ S * i)
    (h5 : d ≤ S * f) :
    a ≤ S ^ 3 * C₀ * F * f * g * h * i := by
  calc
    a ≤ F * g * h * e := h1
    _ ≤ F * g * h * (S * b) := by gcongr
    _ ≤ F * g * h * (S * (C₀ * c * d)) := by gcongr
    _ ≤ F * g * h * (S * (C₀ * (S * i) * (S * f))) := by gcongr
    _ = S ^ 3 * C₀ * F * f * g * h * i := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_sub_le
    (g₀ : SmoothRiemannianMetric I M) {x : M} (u v : TangentSpace I x) :
    Real.sqrt (g₀.inner x (u - v) (u - v)) ≤
      Real.sqrt (g₀.inner x u u) + Real.sqrt (g₀.inner x v v) := by
  have hneg : Real.sqrt (g₀.inner x (-v) (-v)) = Real.sqrt (g₀.inner x v v) := by
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
      Geometry.Riemannian.sqrt_inner_smul (I := I) g₀ x (-1 : ℝ) v
  calc
    Real.sqrt (g₀.inner x (u - v) (u - v))
        = Real.sqrt (g₀.inner x (u + -v) (u + -v)) := by rw [sub_eq_add_neg]
    _ ≤ Real.sqrt (g₀.inner x u u) + Real.sqrt (g₀.inner x (-v) (-v)) :=
      Geometry.Riemannian.sqrt_inner_add_le (I := I) g₀ x u (-v)
    _ = Real.sqrt (g₀.inner x u u) + Real.sqrt (g₀.inner x v v) := by rw [hneg]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma curv_conn_tail
    (g₀ : SmoothRiemannianMetric I M) {x : M}
    (L₀ : TangentSpace I x → ℝ) (u v w z : TangentSpace I x) (B : ℝ)
    (hL₀ : ∀ a, L₀ a = Real.sqrt (g₀.inner x a a))
    (hu : L₀ u ≤ B) (hv : L₀ v ≤ B) (hw : L₀ w ≤ B) (hz : L₀ z ≤ B) :
    Real.sqrt (g₀.inner x (u - v - w - z) (u - v - w - z)) ≤ 4 * B := by
  have hsub : ∀ a b : TangentSpace I x, L₀ (a - b) ≤ L₀ a + L₀ b := by
    intro a b
    rw [hL₀ (a - b), hL₀ a, hL₀ b]
    exact sqrt_sub_le (I := I) (M := M) g₀ a b
  have hle : L₀ (u - v - w - z) ≤ 4 * B := by
    calc
      L₀ (u - v - w - z) ≤ L₀ (u - v - w) + L₀ z := hsub (u - v - w) z
      _ ≤ (L₀ (u - v) + L₀ w) + L₀ z := by
        nlinarith [hsub (u - v) w]
      _ ≤ ((L₀ u + L₀ v) + L₀ w) + L₀ z := by
        nlinarith [hsub u v]
      _ ≤ (B + B + B) + B := by
        gcongr
      _ = 4 * B := by ring
  rw [hL₀ (u - v - w - z)] at hle
  exact hle

theorem rmOneOpC_nonneg {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 0 ≤ Λ) (hKb₁ : 0 ≤ Kb₁) :
    0 ≤ rmOneOpC Λ Kb₀ Kb₁ := by
  unfold rmOneOpC curvConnC palatiniOneC riemannDiffC
  positivity

noncomputable def rmOneC (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * rmOneOpC Λ Kb₀ Kb₁

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curvConn_le_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    {Kb : ℝ} (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g₀.inner x
          (curvConnAt (I := I) gBase g₀ x D X Y Z)
          (curvConnAt (I := I) gBase g₀ x D X Y Z)) ≤
        curvConnC Λ Kb * Real.sqrt (g₀.inner x D D) *
          Real.sqrt (g₀.inner x X X) *
          Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) := by
  classical
  have hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ :=
    ⟨hΛ, fun x _ => hcomp x⟩
  let C₀ : ℝ := 3 / 2 * Λ ^ 3 * Λ
  have hC₀0 : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hC₀ : ∀ (x : M) (v w : TangentSpace I x),
      Real.sqrt (gBase.inner x
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)
          (DifferentialGeometry.PDE.DeTurck.connectionDifference (I := I) g₀ gBase x v w)) ≤
        C₀ * Real.sqrt (gBase.inner x v v) * Real.sqrt (gBase.inner x w w) := by
    intro x v w
    have h := connectionDifference_gJet_le (I := I) hEq hjet1 (Set.mem_univ x) w v
    simpa [C₀, DifferentialGeometry.PDE.DeTurck.connectionDifference,
      LeviCivita_eq_leviCivitaConnectionOfMetric,
      mul_assoc, mul_left_comm, mul_comm] using h
  let F : ℝ := Λ ^ 2 * (riemannDiffC Λ Λ Λ + Real.sqrt Kb)
  have hF0 : 0 ≤ F := by
    dsimp [F, riemannDiffC]
    positivity
  have hF := uniformCurvSup_of (I := I) (M := M) gBase g₀ hΛ
    hKb0 hKb hcomp hjet1 hjet2
  let S : ℝ := Real.sqrt Λ
  intro x D X Y Z
  let L₀ : TangentSpace I x → ℝ := fun v => Real.sqrt (g₀.inner x v v)
  let LB : TangentSpace I x → ℝ := fun v => Real.sqrt (gBase.inner x v v)
  let A := DeTurck.connectionDifference (I := I) g₀ gBase x
  let R := riemannOp (cov := LeviCivita (I := I) g₀) x
  let B : ℝ := S ^ 3 * C₀ * F * L₀ D * L₀ X * L₀ Y * L₀ Z
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
  have h0B : ∀ v : TangentSpace I x, L₀ v ≤ S * LB v := by
    intro v
    exact sqrt_scaled hΛ0 (hcomp x v).2
  have hB0 : ∀ v : TangentSpace I x, LB v ≤ S * L₀ v := by
    intro v
    exact sqrt_scaled hΛ0 (base_le_scaled (I := I) (M := M)
      gBase g₀ hΛ hcomp x v)
  have hA : ∀ v w : TangentSpace I x,
      LB (A v w) ≤ C₀ * LB v * LB w := by
    intro v w
    simpa [LB, A] using hC₀ x v w
  have hR : ∀ v w u : TangentSpace I x,
      L₀ (R v w u) ≤ F * L₀ v * L₀ w * L₀ u := by
    intro v w u
    have h := hF x v w u
    calc
      L₀ (R v w u) ≤
          Real.sqrt (F ^ 2 * g₀.inner x v v *
            g₀.inner x w w * g₀.inner x u u) := by
        dsimp [L₀, R]
        exact Real.sqrt_le_sqrt h
      _ = F * L₀ v * L₀ w * L₀ u := by
        simpa [L₀] using sqrt_sq_mul3 hF0
          (metric_inner_self_nonneg (I := I) (M := M) g₀ x v)
          (metric_inner_self_nonneg (I := I) (M := M) g₀ x w)
  have houter : L₀ (A (R X Y Z) D) ≤ B := by
    dsimp [B]
    exact curv_aux_outer S C₀ F (L₀ (A (R X Y Z) D))
      (LB (A (R X Y Z) D)) (LB (R X Y Z)) (LB D)
      (L₀ (R X Y Z)) (L₀ D) (L₀ X) (L₀ Y) (L₀ Z)
      (by positivity) hC₀0
      (by positivity) (by positivity) (by positivity)
      (h0B _) (hA _ _) (hB0 _) (hB0 _) (hR _ _ _)
  have hX : L₀ (R (A X D) Y Z) ≤ B := by
    dsimp [B]
    exact curv_aux_x S C₀ F (L₀ (R (A X D) Y Z))
      (LB (A X D)) (LB X) (LB D) (L₀ (A X D))
      (L₀ D) (L₀ X) (L₀ Y) (L₀ Z)
      (by positivity) hC₀0 hF0
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hR _ _ _) (h0B _) (hA _ _) (hB0 _) (hB0 _)
  have hY : L₀ (R X (A Y D) Z) ≤ B := by
    dsimp [B]
    exact curv_aux_y S C₀ F (L₀ (R X (A Y D) Z))
      (LB (A Y D)) (LB Y) (LB D) (L₀ (A Y D))
      (L₀ D) (L₀ X) (L₀ Y) (L₀ Z)
      (by positivity) hC₀0 hF0
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hR _ _ _) (h0B _) (hA _ _) (hB0 _) (hB0 _)
  have hZ : L₀ (R X Y (A Z D)) ≤ B := by
    dsimp [B]
    exact curv_aux_z S C₀ F (L₀ (R X Y (A Z D)))
      (LB (A Z D)) (LB Z) (LB D) (L₀ (A Z D))
      (L₀ D) (L₀ X) (L₀ Y) (L₀ Z)
      (by positivity) hC₀0 hF0
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hR _ _ _) (h0B _) (hA _ _) (hB0 _) (hB0 _)
  have hsqrt :
      Real.sqrt (g₀.inner x
        (A (R X Y Z) D - R (A X D) Y Z -
          R X (A Y D) Z - R X Y (A Z D))
        (A (R X Y Z) D - R (A X D) Y Z -
          R X (A Y D) Z - R X Y (A Z D))) ≤ 4 * B :=
    curv_conn_tail g₀ L₀
      (A (R X Y Z) D) (R (A X D) Y Z) (R X (A Y D) Z) (R X Y (A Z D)) B
      (fun _ => rfl) houter hX hY hZ
  calc
    Real.sqrt (g₀.inner x
        (curvConnAt (I := I) gBase g₀ x D X Y Z)
        (curvConnAt (I := I) gBase g₀ x D X Y Z)) ≤ 4 * B := by
      simpa [curvConnAt, A, R, L₀] using hsqrt
    _ = (4 * S ^ 3 * C₀ * F) * Real.sqrt (g₀.inner x D D) *
        Real.sqrt (g₀.inner x X X) *
        Real.sqrt (g₀.inner x Y Y) *
        Real.sqrt (g₀.inner x Z Z) := by
      dsimp [B, L₀]
      ring
    _ = curvConnC Λ Kb * Real.sqrt (g₀.inner x D D) *
        Real.sqrt (g₀.inner x X X) *
        Real.sqrt (g₀.inner x Y Y) *
        Real.sqrt (g₀.inner x Z Z) := by
      dsimp [curvConnC, S, C₀, F]

private theorem curvConn_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (D X Y Z : TangentSpace I x),
        Real.sqrt (g₀.inner x
            (curvConnAt (I := I) gBase g₀ x D X Y Z)
            (curvConnAt (I := I) gBase g₀ x D X Y Z)) ≤
          C * Real.sqrt (g₀.inner x D D) *
            Real.sqrt (g₀.inner x X X) *
            Real.sqrt (g₀.inner x Y Y) *
            Real.sqrt (g₀.inner x Z Z) := by
  obtain ⟨Kb, hKb0, hKb⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  refine ⟨curvConnC Λ Kb, ?_, ?_⟩
  · have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
    dsimp [curvConnC, riemannDiffC]
    positivity
  · exact curvConn_le_of (I := I) (M := M) gBase g₀ hΛ
      hKb0 hKb hcomp hjet1 hjet2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem fixedRmOpOne_of (g : SmoothRiemannianMetric I M)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : M,
      Real.sqrt (normSq0S (I := I) g x 5
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x)) ≤ K) :
    ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x
          (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        K * Real.sqrt (g.inner x D D) *
          Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z) := by
  classical
  intro x D X Y Z
  let R : TangentSpace I x := nablaRiemannOp (I := I) g x D X Y Z
  let q : ℝ := Real.sqrt (g.inner x R R)
  let A : ℝ :=
    K * Real.sqrt (g.inner x D D) *
      Real.sqrt (g.inner x X X) *
      Real.sqrt (g.inner x Y Y) *
      Real.sqrt (g.inner x Z Z)
  have hRR : 0 ≤ g.inner x R R :=
    metric_inner_self_nonneg (I := I) (M := M) g x R
  have hA0 : 0 ≤ A := by
    dsimp [A]
    positivity
  have hraw := Tensor0SBundle.abs_apply_le_norm0S (I := I) g x 5
    (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x)
    (vec5 (I := I) D X Y Z R)
  rw [jet1_eval] at hraw
  have hprod :
      (∏ a : Fin 5,
          Real.sqrt (g.inner x
            (vec5 (I := I) D X Y Z R a)
            (vec5 (I := I) D X Y Z R a))) =
        Real.sqrt (g.inner x D D) *
          Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) *
          Real.sqrt (g.inner x Z Z) * q := by
    simp [vec5, Fin.prod_univ_succ, q, mul_assoc]
  have hprod0 : 0 ≤
      (∏ a : Fin 5,
        Real.sqrt (g.inner x
          (vec5 (I := I) D X Y Z R a)
          (vec5 (I := I) D X Y Z R a))) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hbound := hraw.trans (mul_le_mul_of_nonneg_right (hK x) hprod0)
  rw [hprod, abs_of_nonneg hRR] at hbound
  have hquad : q ^ 2 ≤ A * q := by
    rw [show q ^ 2 = g.inner x R R from Real.sq_sqrt hRR]
    simpa [A, mul_assoc] using hbound
  have hq := sqrt_cancel (Real.sqrt_nonneg _) hA0 hquad
  simpa [q, A, R] using hq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem fixedRmOpOne (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x : M) (D X Y Z : TangentSpace I x),
        Real.sqrt (g.inner x
            (nablaRiemannOp (I := I) g x D X Y Z)
            (nablaRiemannOp (I := I) g x D X Y Z)) ≤
          K * Real.sqrt (g.inner x D D) *
            Real.sqrt (g.inner x X X) *
            Real.sqrt (g.inner x Y Y) *
            Real.sqrt (g.inner x Z Z) := by
  obtain ⟨K, hK0, hK⟩ := exists_curvJet_sup (I := I) (M := M) g 1
  exact ⟨K, hK0, fixedRmOpOne_of (I := I) (M := M) g hK0 hK⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem jet1_norm_le
    (g : SmoothRiemannianMetric I M) {K : ℝ} (hK : 0 ≤ K)
    (hop : ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g.inner x (nablaRiemannOp (I := I) g x D X Y Z)
          (nablaRiemannOp (I := I) g x D X Y Z)) ≤
        K * Real.sqrt (g.inner x D D) * Real.sqrt (g.inner x X X) *
          Real.sqrt (g.inner x Y Y) * Real.sqrt (g.inner x Z Z))
    (x : M) :
    Real.sqrt (normSq0S (I := I) g x 5
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * K := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  have hunit : ∀ i, g.inner x (basis i) (basis i) = 1 := by
    intro i
    rw [hON i i]
    simp
  have hcompB : ∀ slots : Fin 5 → Fin (Module.finrank Real (TangentSpace I x)),
      |component0S (I := I) basis
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x) slots| ≤ K := by
    intro slots
    have hvec : (fun a : Fin 5 => basis (slots a)) =
        vec5 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
          (basis (slots 3)) (basis (slots 4)) := by
      funext a
      fin_cases a <;> simp [vec5]
    have hval : component0S (I := I) basis
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x) slots =
        g.inner x (basis (slots 4))
          (nablaRiemannOp (I := I) g x (basis (slots 0)) (basis (slots 1))
            (basis (slots 2)) (basis (slots 3))) := by
      rw [component0S, hvec]
      exact jet1_eval (I := I) (M := M) g x _ _ _ _ _
    rw [hval]
    set N : TangentSpace I x :=
      nablaRiemannOp (I := I) g x (basis (slots 0)) (basis (slots 1))
        (basis (slots 2)) (basis (slots 3)) with hN
    have hNN : Real.sqrt (g.inner x N N) ≤ K := by
      have h := hop x (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
        (basis (slots 3))
      rw [hunit (slots 0), hunit (slots 1), hunit (slots 2), hunit (slots 3)] at h
      simpa [hN] using h
    calc
      |g.inner x (basis (slots 4)) N| ≤
          Real.sqrt (g.inner x (basis (slots 4)) (basis (slots 4))) *
            Real.sqrt (g.inner x N N) :=
        abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g x _ _
      _ = Real.sqrt (g.inner x N N) := by
        rw [hunit (slots 4)]
        simp
      _ ≤ K := hNN
  have hcard := normSq0S_le_card_of_component_bound (I := I) g x 5 basis hinv
    (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x) K hK hcompB
  have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcardval :
      (Fintype.card (Fin 5 → Fin (Module.finrank Real (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) ^ 5 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hfr]
    push_cast
    ring
  rw [hcardval] at hcard
  calc
    Real.sqrt (normSq0S (I := I) g x 5
        (iterCov (I := I) g 4 (metricRm04 (I := I) (M := M) g) 1 x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5 * K ^ 2) :=
        Real.sqrt_le_sqrt hcard
    _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * K := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hK]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem uniformRmOpOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    {Kb₀ Kb₁ : ℝ} (hKb₀0 : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁0 : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ (x : M) (D X Y Z : TangentSpace I x),
      Real.sqrt (g₀.inner x
          (nablaRiemannOp (I := I) g₀ x D X Y Z)
          (nablaRiemannOp (I := I) g₀ x D X Y Z)) ≤
        rmOneOpC Λ Kb₀ Kb₁ * Real.sqrt (g₀.inner x D D) *
          Real.sqrt (g₀.inner x X X) *
          Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) := by
  classical
  let Cc : ℝ := curvConnC Λ Kb₀
  let Cp : ℝ := palatiniOneC Λ
  let Cb : ℝ := Kb₁
  have hCc0 : 0 ≤ Cc := by
    have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
    dsimp [Cc, curvConnC, riemannDiffC]
    positivity
  have hCp0 : 0 ≤ Cp := by
    dsimp [Cp, palatiniOneC]
    positivity
  have hCb0 : 0 ≤ Cb := by simpa [Cb] using hKb₁0
  have hCc := curvConn_le_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀0 hKb₀ hcomp hjet1 hjet2
  have hCp := uniformPalatini1_le (I := I) (M := M) gBase g₀
    hΛ hcomp hjet1 hjet2 hjet3
  have hCb := fixedRmOpOne_of (I := I) (M := M) gBase hKb₁0 hKb₁
  let S : ℝ := Real.sqrt Λ
  intro x D X Y Z
  let L₀ : TangentSpace I x → ℝ := fun v => Real.sqrt (g₀.inner x v v)
  let LB : TangentSpace I x → ℝ := fun v => Real.sqrt (gBase.inner x v v)
  let Vc : TangentSpace I x := curvConnAt (I := I) gBase g₀ x D X Y Z
  let Vp : TangentSpace I x :=
    covDerivPalatini (I := I) gBase g₀
      (extSec1 (I := I) x D) (extSec1 (I := I) x X)
      (extSec1 (I := I) x Y) (extSec1 (I := I) x Z) x
  let Vb : TangentSpace I x := nablaRiemannOp (I := I) gBase x D X Y Z
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
  have h0B : ∀ v : TangentSpace I x, L₀ v ≤ S * LB v := by
    intro v
    exact sqrt_scaled hΛ0 (hcomp x v).2
  have hB0 : ∀ v : TangentSpace I x, LB v ≤ S * L₀ v := by
    intro v
    exact sqrt_scaled hΛ0 (base_le_scaled (I := I) (M := M)
      gBase g₀ hΛ hcomp x v)
  have hc : L₀ Vc ≤ Cc * L₀ D * L₀ X * L₀ Y * L₀ Z := by
    simpa [L₀, Vc] using hCc x D X Y Z
  have hpB : LB Vp ≤ Cp * LB D * LB X * LB Y * LB Z := by
    with_unfolding_all
      exact hCp x D X Y Z
  have hbB : LB Vb ≤ Cb * LB D * LB X * LB Y * LB Z := by
    simpa [LB, Vb] using hCb x D X Y Z
  have hp : L₀ Vp ≤ S ^ 5 * Cp * L₀ D * L₀ X * L₀ Y * L₀ Z := by
    calc
      L₀ Vp ≤ S * LB Vp := h0B _
      _ ≤ S * (Cp * LB D * LB X * LB Y * LB Z) := by
        gcongr
      _ ≤ S * (Cp * (S * L₀ D) * (S * L₀ X) *
          (S * L₀ Y) * (S * L₀ Z)) := by
        gcongr
        · exact hB0 _
        · exact hB0 _
        · exact hB0 _
        · exact hB0 _
      _ = S ^ 5 * Cp * L₀ D * L₀ X * L₀ Y * L₀ Z := by ring
  have hb : L₀ Vb ≤ S ^ 5 * Cb * L₀ D * L₀ X * L₀ Y * L₀ Z := by
    calc
      L₀ Vb ≤ S * LB Vb := h0B _
      _ ≤ S * (Cb * LB D * LB X * LB Y * LB Z) := by
        gcongr
      _ ≤ S * (Cb * (S * L₀ D) * (S * L₀ X) *
          (S * L₀ Y) * (S * L₀ Z)) := by
        gcongr
        · exact hB0 _
        · exact hB0 _
        · exact hB0 _
        · exact hB0 _
      _ = S ^ 5 * Cb * L₀ D * L₀ X * L₀ Y * L₀ Z := by ring
  have hsplit :
      nablaRiemannOp (I := I) g₀ x D X Y Z = Vc + Vp + Vb := by
    simpa [Vc, Vp, Vb] using
      nablaRm_split (I := I) (M := M) gBase g₀ x D X Y Z
  have hadd :
      L₀ (Vc + Vp + Vb) ≤ (L₀ Vc + L₀ Vp) + L₀ Vb := by
    calc
      L₀ (Vc + Vp + Vb) ≤ L₀ (Vc + Vp) + L₀ Vb := by
        simpa [L₀] using
          Geometry.Riemannian.sqrt_inner_add_le (I := I) g₀ x (Vc + Vp) Vb
      _ ≤ (L₀ Vc + L₀ Vp) + L₀ Vb := by
        gcongr
        simpa [L₀] using
          Geometry.Riemannian.sqrt_inner_add_le (I := I) g₀ x Vc Vp
  calc
    Real.sqrt (g₀.inner x
        (nablaRiemannOp (I := I) g₀ x D X Y Z)
        (nablaRiemannOp (I := I) g₀ x D X Y Z)) =
        L₀ (Vc + Vp + Vb) := by rw [hsplit]
    _ ≤ (L₀ Vc + L₀ Vp) + L₀ Vb := hadd
    _ ≤ (Cc * L₀ D * L₀ X * L₀ Y * L₀ Z +
          S ^ 5 * Cp * L₀ D * L₀ X * L₀ Y * L₀ Z) +
        S ^ 5 * Cb * L₀ D * L₀ X * L₀ Y * L₀ Z := by
      gcongr
    _ = (Cc + S ^ 5 * Cp + S ^ 5 * Cb) *
          Real.sqrt (g₀.inner x D D) *
          Real.sqrt (g₀.inner x X X) *
          Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) := by
      dsimp [L₀]
      ring
    _ = rmOneOpC Λ Kb₀ Kb₁ * Real.sqrt (g₀.inner x D D) *
          Real.sqrt (g₀.inner x X X) *
          Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) := by
      dsimp [rmOneOpC, Cc, Cp, Cb, S]

private theorem uniformRmOpOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : M) (D X Y Z : TangentSpace I x),
        Real.sqrt (g₀.inner x
            (nablaRiemannOp (I := I) g₀ x D X Y Z)
            (nablaRiemannOp (I := I) g₀ x D X Y Z)) ≤
          C * Real.sqrt (g₀.inner x D D) *
            Real.sqrt (g₀.inner x X X) *
            Real.sqrt (g₀.inner x Y Y) *
            Real.sqrt (g₀.inner x Z Z) := by
  obtain ⟨Kb₀, hKb₀0, hKb₀⟩ :=
    exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁0, hKb₁⟩ :=
    exists_curvJet_sup (I := I) (M := M) gBase 1
  refine ⟨rmOneOpC Λ Kb₀ Kb₁, ?_, ?_⟩
  · have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
    dsimp [rmOneOpC, curvConnC, palatiniOneC, riemannDiffC]
    positivity
  · exact uniformRmOpOne_of (I := I) (M := M) gBase g₀ hΛ
      hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem uniformRmJetOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hKb₀0 : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁0 : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      Real.sqrt (normSq0S (I := I) g₀ x 5
        (iterCov (I := I) g₀ 4
          (metricRm04 (I := I) (M := M) g₀) 1 x)) ≤
        rmOneC (E := E) Λ Kb₀ Kb₁ := by
  have hOp0 : 0 ≤ rmOneOpC Λ Kb₀ Kb₁ := by
    have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hΛ
    dsimp [rmOneOpC, curvConnC, palatiniOneC, riemannDiffC]
    positivity
  have hOp := uniformRmOpOne_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3
  intro x
  simpa [rmOneC] using
    jet1_norm_le (I := I) (M := M) g₀ hOp0 hOp x


theorem uniformRmJetOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : M,
        Real.sqrt (normSq0S (I := I) g₀ x 5
          (iterCov (I := I) g₀ 4
            (metricRm04 (I := I) (M := M) g₀) 1 x)) ≤ K := by
  obtain ⟨C, hC0, hC⟩ :=
    uniformRmOpOne (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2 hjet3
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * C, by positivity, ?_⟩
  intro x
  exact jet1_norm_le (I := I) (M := M) g₀ hC0 hC x

private theorem sq_le_of_sqrt_le {a K : ℝ}
    (ha : 0 ≤ a) (h : Real.sqrt a ≤ K) :
    a ≤ K ^ 2 := by
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a]


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem uniformRmSecOne_of
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hKb₀0 : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (cov := LeviCivita (I := I) gBase) x v w u)
          (riemannOp (cov := LeviCivita (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁0 : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 4 1
            (riemannCurvatureSection (I := I) (M := M) g₀)).toSection x) ≤
        rmOneC (E := E) Λ Kb₀ Kb₁ ^ 2 := by
  intro x
  apply sq_le_of_sqrt_le
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + 1) x _)
  rw [riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g₀ 1 x]
  exact uniformRmJetOne_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀0 hKb₀ hKb₁0 hKb₁ hcomp hjet1 hjet2 hjet3 x


theorem uniformRmSecOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + 1) x
          ((iteratedCovGrad (I := I) g₀ 0 4 1
            (riemannCurvatureSection (I := I) (M := M) g₀)).toSection x) ≤ K ^ 2 := by
  obtain ⟨K, hK0, hK⟩ :=
    uniformRmJetOne (I := I) (M := M) gBase g₀
      hΛ hcomp hjet1 hjet2 hjet3
  refine ⟨K, hK0, fun x => ?_⟩
  apply sq_le_of_sqrt_le
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + 1) x _)
  rw [riemannianFiberNormSq_riemannCurvatureSection_eq (I := I) g₀ 1 x]
  exact hK x

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Uniform/Curvature/FirstJet.lean ======
