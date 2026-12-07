import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.BundledKernel
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.RowInitial
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpinResidual
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.CenteredGaussian

/-! # The physical evolution and initial value of a localized heat row -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock Submission.Lib.FramedHessianL2 Submission.Lib.FramedHeatTrace
open Submission.Lib.FramedHeatColumns
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open Metric Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {c : BoxCover I M} {f : Frame I M}

/-- The actual residual matrices satisfy the Gaussian row estimates with uniform constants
for every public localization and every chart. -/
theorem physical_residual_bound (c : BoxCover I M) (f : Frame I M) :
    ∃ S > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (L : Localization f c)
      (Q : OneForm I (M := M)) (G : TwoForm I (M := M)) {r C : ℝ}, 0 < r → 0 ≤ C →
      ResidualBound L Q G r C → ∀ (i : Fin c.size) {u : ℝ}, 0 < u → r*u ≤ 1 →
      ChartKernels.LocalBound c (S*Real.sqrt u) ((A*C)*HeatDuhamel.envelope r u)
        (fun j => if j = i then rowKernelMap M ((chartCutoffsOfLocalization L).residualMatrix i Q G u) else 0) := by
  obtain ⟨S,hS,A,hA,h⟩ := localized_residual_rows c f
  refine ⟨S,hS,A,hA,?_⟩
  intro L Q G r C hr hC hR i u hu hru
  let l := chartCutoffsOfLocalization L
  apply h L Q G hr hC hR i hu hru
  · intro x y hxy
    rcases hxy with hx | hy
    · exact l.residualMatrix_zero_of_weight i Q G hu (image_eq_zero_of_notMem_tsupport hx) y
    · exact l.residualMatrix_zero_off_box i Q G hu x y (Or.inr hy)
  · intro p q _ _ v
    exact l.residualMatrix_apply i Q G hu _ _ v

private theorem derivative_after_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) (k : ℝ → V) {u : ℝ}
    (v : V) (hk : HasDerivAt k v u) : HasDerivAt (fun t => T (k t)) (T v) u :=
  T.hasFDerivAt.comp_hasDerivAt u hk

set_option backward.isDefEq.respectTransparency false in
/-- The real physical row kernel has its uniform derivative in time. -/
theorem localized_kernel_hasDerivAt (l : ChartCutoffs c f) (i : Fin c.size)
    (Q : OneForm I (M := M)) (G : TwoForm I (M := M)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t => rowKernelMap M (l.trialMatrix i Q G t))
      (rowKernelMap M (l.timeMatrix i Q G u)) u :=
  derivative_after_linear (V := C(M × M,SpinEnd)) (W := C(M × M,Fiber →L[ℝ] SpinHilbert))
    (rowKernelMap M) (l.trialMatrix i Q G) (l.timeMatrix i Q G u) (l.trialMatrix_hasDerivAt i Q G hu)

variable [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} (g : Background a c)

omit [BorelSpace M] in
/-- Testing the actual localized kernel against the full Hessian gives its spin heat defect. -/
theorem localized_kernel_residual (l : ChartCutoffs c g.frame) (i : Fin c.size)
    (r s : ℝ) (P : OneForm I (M := M)) (F G : TwoForm I (M := M)) {u : ℝ} (hu : 0 < u) :
    let Q := s • P
    HeatColumns.Residual g r ⟨P,F,0⟩ s (rowKernelMap M (l.trialMatrix i Q G u))
      (rowKernelMap M (l.timeMatrix i Q G u)) (rowKernelMap M (l.residualMatrix i Q G u)) := by
  apply spin_matrix_residual g r s P F
  · intro x v
    simp only [l.trialMatrix_apply i (s • P) G hu]
    exact l.kernel_test_smooth i (s • P) G x v hu
  · intro x y v
    simp only [l.residualMatrix_apply i (s • P) G hu,l.timeMatrix_apply i (s • P) G hu,
      l.trialMatrix_apply i (s • P) G hu,ChartCutoffs.defect]

variable [SecondCountableTopology M] [IsFiniteMeasure g.vol]

theorem localized_kernel_initial (l : ChartCutoffs c g.frame) (i : Fin c.size)
    (Q : OneForm I (M := M)) (G : TwoForm I (M := M)) {r s : ℝ} {u : Configuration I M}
    (m : Modes g r u s) (j : m.carrier) :
    Tendsto (fun t => ContinuousMap.toLp 2 g.vol ℝ
      (SpatialKernels.applyKernel g.vol (rowKernelMap M (l.trialMatrix i Q G t)) (HeatColumns.representative m j)))
      (𝓝[>] 0) (𝓝 (weightedSpin g (l.χ i) (spinMode g m j))) :=
  weighted_matrix_row_initial g m j i Q G l.κ l.inner_lt.le (l.χ i) (l.weights_support i)
    (fun p hp => (l.room i p (mem_ball_zero_iff.mp hp).le).mono_right l.large_box)
    (l.trialMatrix i Q G) (fun _ ht x y => l.trialMatrix_apply i Q G ht x y)

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
