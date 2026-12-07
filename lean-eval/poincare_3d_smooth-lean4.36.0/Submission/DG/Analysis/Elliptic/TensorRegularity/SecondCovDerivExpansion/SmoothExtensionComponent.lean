-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentSecondFormula.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SmoothExtensionComponent.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartFormLowerOrder
import Submission.DG.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
import Submission.DG.Geometry.Connection.CovApplyCovRSChartBasisExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentSecondFormula.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma euclidPartial_contDiffOn_chartTarget'
    (α : M) (n : Fin (Module.finrank ℝ E))
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (euclidPartial (E := E) n u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single n 1)) ∘ (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single n 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

noncomputable def covDerivComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    tensorChartComponentProjection (E := E) r s Idx Jdx
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covDerivComponentEuclid_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx y =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma covDerivComponentEuclid_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EqOn (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx)
      (fun y =>
        euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y
          + covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [covDerivComponentEuclid_def]
  exact covDerivComponent_eq_euclidPartial_add_lowerOrder
    (I := I) (M := M) g r s S α m Idx Jdx hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
theorem covDerivComponentEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h1 : ContDiffOn ℝ ∞
      (euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M) g r s S α m Idx Jdx
  have h2 : ContDiffOn ℝ ∞
      (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
    covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M) g r s S α m Idx Jdx
      (fun Idx' Jdx' => chartPushedRaw_tensorChartComponentRaw_contDiffOn
        (I := I) (M := M) g r s S α Idx' Jdx')
  have hsum := h1.add h2
  refine hsum.congr (fun y hy => ?_)
  exact covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α S m Idx Jdx hy

noncomputable def rawComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma rawComponentEuclid_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx y =
      tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma rawComponentEuclid_eqOn_chartPushed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EqOn (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx)
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [rawComponentEuclid_def]
  exact (chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hy).symm

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem rawComponentEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h := chartPushedRaw_tensorChartComponentRaw_contDiffOn
    (I := I) (M := M) g r s S α Idx Jdx
  refine h.congr (fun y hy => ?_)
  exact rawComponentEuclid_eqOn_chartPushed (I := I) (M := M)
    g r s α S Idx Jdx hy

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma euclidPartial_rawComponentEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) n
        (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx))
      (chartTargetEuclid (I := I) (M := M) α) :=
  euclidPartial_contDiffOn_chartTarget' (I := I) (M := M) α n
    (rawComponentEuclid_contDiffOn (I := I) (M := M) g r s α S Idx Jdx)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_rawComponentEuclid_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    EqOn (euclidPartial (E := E) n
        (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx))
      (euclidPartial (E := E) n
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  intro y hy
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have heq : EqOn (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx)
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
      (chartTargetEuclid (I := I) (M := M) α) :=
    rawComponentEuclid_eqOn_chartPushed (I := I) (M := M) g r s α S Idx Jdx
  have hfderiv : fderiv ℝ
      (rawComponentEuclid (I := I) (M := M) g r s α S Idx Jdx) y =
    fderiv ℝ
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y :=
    Filter.EventuallyEq.fderiv_eq
      (heq.eventuallyEq_of_mem (hopen.mem_nhds hy))
  rw [euclidPartial_def, euclidPartial_def, hfderiv]

noncomputable def lowerOrderSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (p : (Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
      rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma lowerOrderSummand_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (p : (Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E)))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p y =
      covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
        rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y := rfl

omit [CompleteSpace E] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lowerOrderSummand_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (p : (Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E))) :
    ContDiffOn ℝ ∞ (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx p.1 Jdx p.2).mul
    (rawComponentEuclid_contDiffOn (I := I) (M := M) g r s α S p.1 p.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covDerivLowerOrderTerm_eq_sum_lowerOrderSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p y := by
  rw [covDerivLowerOrderTerm_def]
  rfl

noncomputable def secondCovDerivLOGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx'

noncomputable def secondCovDerivLOValueCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m n : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  euclidPartial (E := E) n
    (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx')

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem secondCovDerivLO_gradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivLOGradCoeff (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx')
      (chartTargetEuclid (I := I) (M := M) α) :=
  covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx'

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem secondCovDerivLO_valueCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (m n : Fin (Module.finrank ℝ E))
    (Idx Idx' : Fin r → Fin (Module.finrank ℝ E))
    (Jdx Jdx' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (secondCovDerivLOValueCoeff (I := I) (M := M) g r s α m n Idx Idx' Jdx Jdx')
      (chartTargetEuclid (I := I) (M := M) α) :=
  euclidPartial_contDiffOn_chartTarget' (I := I) (M := M) α n
    (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx Idx' Jdx Jdx')

omit [CompleteSpace E] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_lowerOrderSummand_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (p : (Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E)))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) n
        (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y =
      secondCovDerivLOValueCoeff (I := I) (M := M) g r s α m n
          Idx p.1 Jdx p.2 y *
        rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y +
      secondCovDerivLOGradCoeff (I := I) (M := M) g r s α m
          Idx p.1 Jdx p.2 y *
        euclidPartial (E := E) n
          (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2) y := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcoeff : ContDiffOn ℝ ∞
      (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2)
      (chartTargetEuclid (I := I) (M := M) α) :=
    covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx p.1 Jdx p.2
  have hraw : ContDiffOn ℝ ∞
      (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2)
      (chartTargetEuclid (I := I) (M := M) α) :=
    rawComponentEuclid_contDiffOn (I := I) (M := M) g r s α S p.1 p.2
  have hcoeff_diff : DifferentiableAt ℝ
      (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2) y := by
    have h : DifferentiableOn ℝ
        (covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2)
        (chartTargetEuclid (I := I) (M := M) α) :=
      hcoeff.differentiableOn (by norm_cast)
    exact (h.differentiableAt (hopen.mem_nhds hy))
  have hraw_diff : DifferentiableAt ℝ
      (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2) y := by
    have h : DifferentiableOn ℝ
        (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2)
        (chartTargetEuclid (I := I) (M := M) α) :=
      hraw.differentiableOn (by norm_cast)
    exact (h.differentiableAt (hopen.mem_nhds hy))
  have hleib := euclidPartial_mul (E := E) n hcoeff_diff hraw_diff
  rw [show lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p =
      (fun z =>
        covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 z *
          rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 z) from rfl]
  rw [hleib]
  unfold secondCovDerivLOValueCoeff secondCovDerivLOGradCoeff
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma euclidPartial_covDerivComponentEuclid_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) n
        (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx) y =
      euclidPartial (E := E) n
        (fun y' =>
          euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y'
            + covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y') y := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have heq := covDerivComponentEuclid_eqOn (I := I) (M := M) g r s α S m Idx Jdx
  have hfderiv : fderiv ℝ
      (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx) y =
    fderiv ℝ
      (fun y' =>
        euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y'
          + covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y') y :=
    Filter.EventuallyEq.fderiv_eq
      (heq.eventuallyEq_of_mem (hopen.mem_nhds hy))
  rw [euclidPartial_def, euclidPartial_def, hfderiv]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_sum_split
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) n
        (fun y' =>
          euclidPartial (E := E) m
              (chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y'
            + covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y') y =
      euclidPartial (E := E) n
          (euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))) y
        + euclidPartial (E := E) n
            (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx) y := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h1 : ContDiffOn ℝ ∞
      (euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M) g r s S α m Idx Jdx
  have h2 : ContDiffOn ℝ ∞
      (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
    covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M) g r s S α m Idx Jdx
      (fun Idx' Jdx' => chartPushedRaw_tensorChartComponentRaw_contDiffOn
        (I := I) (M := M) g r s S α Idx' Jdx')
  have h1_diff : DifferentiableAt ℝ
      (euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))) y := by
    have hd : DifferentiableOn ℝ
        (euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)))
        (chartTargetEuclid (I := I) (M := M) α) :=
      h1.differentiableOn (by norm_cast)
    exact (hd.differentiableAt (hopen.mem_nhds hy))
  have h2_diff : DifferentiableAt ℝ
      (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx) y := by
    have hd : DifferentiableOn ℝ
        (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α) :=
      h2.differentiableOn (by norm_cast)
    exact (hd.differentiableAt (hopen.mem_nhds hy))
  rw [euclidPartial_def, euclidPartial_def, euclidPartial_def]
  rw [fderiv_fun_add h1_diff h2_diff]
  rw [add_apply]

omit [CompleteSpace E] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_covDerivLowerOrderTerm_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) n
        (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx) y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        euclidPartial (E := E) n
          (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have heq : EqOn (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx)
      (fun z =>
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro z _
    exact covDerivLowerOrderTerm_eq_sum_lowerOrderSummand
      (I := I) (M := M) g r s α S m Idx Jdx z
  have hfderiv : fderiv ℝ
      (covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx) y =
    fderiv ℝ
      (fun z =>
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p z) y :=
    Filter.EventuallyEq.fderiv_eq
      (heq.eventuallyEq_of_mem (hopen.mem_nhds hy))
  have hsummand_diff : ∀ p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      DifferentiableAt ℝ (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y := by
    intro p
    have h := lowerOrderSummand_contDiffOn (I := I) (M := M) g r s α S m Idx Jdx p
    have hd : DifferentiableOn ℝ
        (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p)
        (chartTargetEuclid (I := I) (M := M) α) :=
      h.differentiableOn (by norm_cast)
    exact hd.differentiableAt (hopen.mem_nhds hy)
  have hfsum :
      fderiv ℝ
        (fun z =>
          ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p z) y =
        ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          fderiv ℝ (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y :=
    fderiv_fun_sum (fun p _ => hsummand_diff p)
  rw [euclidPartial_def, hfderiv, hfsum]
  rw [show (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          fderiv ℝ (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y)
        (EuclideanSpace.single n 1) =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        fderiv ℝ (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y
          (EuclideanSpace.single n 1) by
    rw [sum_apply]]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
theorem covDerivComponent_second_eq_iteratedFDeriv_add_lowerOrder
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) n
        (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx) y =
      euclidPartial (E := E) n
          (euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))) y
        + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            secondCovDerivLOValueCoeff (I := I) (M := M) g r s α m n
                Idx p.1 Jdx p.2 y *
              rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y)
        + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            secondCovDerivLOGradCoeff (I := I) (M := M) g r s α m
                Idx p.1 Jdx p.2 y *
              euclidPartial (E := E) n
                (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2) y) := by
  classical
  rw [euclidPartial_covDerivComponentEuclid_eq (I := I) (M := M)
    g r s α S m n Idx Jdx hy]
  rw [euclidPartial_sum_split (I := I) (M := M) g r s α S m n Idx Jdx hy]
  rw [euclidPartial_covDerivLowerOrderTerm_eq_sum (I := I) (M := M)
    g r s α S m n Idx Jdx hy]
  rw [show
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          euclidPartial (E := E) n
            (lowerOrderSummand (I := I) (M := M) g r s α S m Idx Jdx p) y) =
      (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          (secondCovDerivLOValueCoeff (I := I) (M := M) g r s α m n
                Idx p.1 Jdx p.2 y *
              rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y +
            secondCovDerivLOGradCoeff (I := I) (M := M) g r s α m
                Idx p.1 Jdx p.2 y *
              euclidPartial (E := E) n
                (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2) y)) by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact euclidPartial_lowerOrderSummand_apply (I := I) (M := M)
      g r s α S m n Idx Jdx p hy]
  rw [Finset.sum_add_distrib]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
theorem covDerivComponent_second_existential
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m n : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (valueCoeff gradCoeff :
        (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ p, ContDiffOn ℝ ∞ (valueCoeff p)
              (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ p, ContDiffOn ℝ ∞ (gradCoeff p)
              (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))},
        y ∈ chartTargetEuclid (I := I) (M := M) α →
          euclidPartial (E := E) n
              (covDerivComponentEuclid (I := I) (M := M) g r s α S m Idx Jdx) y =
            euclidPartial (E := E) n
                (euclidPartial (E := E) m
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))) y
              + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                  valueCoeff p y *
                    rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2 y)
              + (∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
                      (Fin s → Fin (Module.finrank ℝ E)),
                  gradCoeff p y *
                    euclidPartial (E := E) n
                      (rawComponentEuclid (I := I) (M := M) g r s α S p.1 p.2) y)) := by
  classical
  refine ⟨fun p => secondCovDerivLOValueCoeff (I := I) (M := M)
            g r s α m n Idx p.1 Jdx p.2,
          fun p => secondCovDerivLOGradCoeff (I := I) (M := M)
            g r s α m Idx p.1 Jdx p.2, ?_, ?_, ?_⟩
  · intro p
    exact secondCovDerivLO_valueCoeff_contDiffOn (I := I) (M := M)
      g r s α m n Idx p.1 Jdx p.2
  · intro p
    exact secondCovDerivLO_gradCoeff_contDiffOn (I := I) (M := M)
      g r s α m Idx p.1 Jdx p.2
  · intro y hy
    exact covDerivComponent_second_eq_iteratedFDeriv_add_lowerOrder
      (I := I) (M := M) g r s α S m n Idx Jdx hy

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/CovDeriv/ComponentSecondFormula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SmoothExtensionComponent.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

private def euclidNeighbourhood (α : M) (U : Set M) :
    Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  chartTargetEuclid (I := I) (M := M) α ∩
    {y | (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ U}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma euclidNeighbourhood_mem_iff (α : M) (U : Set M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} :
    y ∈ euclidNeighbourhood (I := I) (M := M) α U ↔
      y ∈ chartTargetEuclid (I := I) (M := M) α ∧
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈ U := Iff.rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma euclidNeighbourhood_subset_chartTargetEuclid
    (α : M) (U : Set M) :
    euclidNeighbourhood (I := I) (M := M) α U ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  intro y hy; exact hy.1

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma euclidNeighbourhood_isOpen
    (α : M) {U : Set M} (hU_open : IsOpen U) :
    IsOpen (euclidNeighbourhood (I := I) (M := M) α U) := by
  classical
  have hchartT_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcont_te : Continuous
      ((toEuclidean (E := E)).symm :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E) :=
    (toEuclidean (E := E)).symm.continuous
  have hcont_extsymm :
      ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
    continuousOn_extChartAt_symm α
  have hmap_target : MapsTo
      ((toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α)
      (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨z, hz_target, hz_eq⟩
    have hyz : (toEuclidean (E := E)).symm y = z := by
      rw [← hz_eq]; exact (toEuclidean (E := E)).symm_apply_apply _
    rw [hyz]
    exact hz_target
  have hcont_comp :
      ContinuousOn
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
    hcont_extsymm.comp hcont_te.continuousOn hmap_target
  have hset_eq :
      euclidNeighbourhood (I := I) (M := M) α U =
        chartTargetEuclid (I := I) (M := M) α ∩
          (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
              (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ⁻¹' U := rfl
  rw [hset_eq]
  exact hcont_comp.isOpen_inter_preimage hchartT_open hU_open

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma toEuclidean_extChartAt_mem_euclidNeighbourhood
    (α : M) {U : Set M} (hU_sub_good : U ⊆ chartLeviCivitaGoodSet (I := I) α)
    {b₀ : M} (hb₀_U : b₀ ∈ U) :
    toEuclidean ((extChartAt I α) b₀) ∈
      euclidNeighbourhood (I := I) (M := M) α U := by
  classical
  have hb₀_good : b₀ ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb₀_U
  have hb₀_source : b₀ ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb₀_good
  have hb₀_target : (extChartAt I α) b₀ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb₀_source
  refine ⟨?_, ?_⟩
  · exact ⟨(extChartAt I α) b₀, hb₀_target, rfl⟩
  · change (extChartAt I α).symm
        ((toEuclidean (E := E)).symm (toEuclidean ((extChartAt I α) b₀))) ∈ U
    have hsymm_te : (toEuclidean (E := E)).symm
        (toEuclidean ((extChartAt I α) b₀)) =
        (extChartAt I α) b₀ :=
      (toEuclidean (E := E)).symm_apply_apply _
    rw [hsymm_te]
    have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b₀) = b₀ :=
      (extChartAt I α).left_inv hb₀_source
    rw [hleft_inv]
    exact hb₀_U

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_chartPushed_tensorComponent_eqOn_covDerivComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s) (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b₀ : M} (hb₀ : b₀ ∈ chartLeviCivitaGoodSet (I := I) α) :
    ∃ S_k_ext : Cₛ^∞⟮I; TensorRSModel r s ℝ E,
                       fun b : M => TensorRSSpace r s I b⟯,
    ∃ V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      IsOpen V ∧
      toEuclidean ((extChartAt I α) b₀) ∈ V ∧
      Set.EqOn
        (chartPushedRaw I α
          (fun b : M =>
            tensorChartComponentProjection r s Idx Jdx
              ((trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ
                b (S_k_ext.toFun b))))
        (covDerivComponentEuclid (I := I) (M := M) g r s α T₀ k Idx Jdx)
        V := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  obtain ⟨S_k_ext, U, hU_open, hb₀_U, hU_sub_good, hU_eq⟩ :=
    covApply_covRS_chartBasis_globalSmoothExtension
      (I := I) (M := M) g r s α T₀ k (b₀ := b₀) hb₀
  set V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    euclidNeighbourhood (I := I) (M := M) α U with hV_def
  have hV_open : IsOpen V :=
    euclidNeighbourhood_isOpen (I := I) (M := M) α hU_open
  have hb₀_V : toEuclidean ((extChartAt I α) b₀) ∈ V :=
    toEuclidean_extChartAt_mem_euclidNeighbourhood
      (I := I) (M := M) α hU_sub_good hb₀_U
  refine ⟨S_k_ext, V, hV_open, hb₀_V, ?_⟩
  intro y hy
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α := hy.1
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_U : b ∈ U := hy.2
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := hU_sub_good hb_U
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy_target]
  rw [covDerivComponentEuclid_def]
  congr 1
  congr 1
  have hStep_BTCi : (S_k_ext : Π b' : M, TensorRSSpace r s I b') b =
      covApply
        (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) T₀.toSection b := hU_eq b hb_U
  have hSk_unfold :
      S_k_ext.toFun b = (S_k_ext : Π b' : M, TensorRSSpace r s I b') b := rfl
  rw [hSk_unfold, hStep_BTCi]
  rw [covApply_apply]
  have hCovDerivAt : (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun T₀.toSection b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b) =
      tensorCovDerivAt (I := I) (M := M) g r s T₀ b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b)) := by
    rw [tensorCovDerivAt_def]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [hCovDerivAt]
  exact tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
    (I := I) (M := M) g r s T₀ α k (b := b) hb_good

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/SecondCovDerivExpansion/SmoothExtensionComponent.lean ======
