-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Formula.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Basic.lean, DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/DeTurck.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.DeTurckLinearization.PrincipalSymbol.Remainder
import Submission.DG.Analysis.Parabolic.RicciLinearization.Variation.InverseGram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Formula.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace DeTurckLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section GramBridge

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_extChartAt_self (g : SmoothRiemannianMetric I M) (x : M)
    (k j : Fin (Module.finrank ℝ E)) :
    chartGramOnE (I := I) g x k j (extChartAt I x x) =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k j := by
  rw [chartGramOnE_def, extChartAt_to_inv]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma sum_chartGram_mul_chartInvGram_self (g : SmoothRiemannianMetric I M) (x : M)
    (j l : Fin (Module.finrank ℝ E)) :
    ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k j *
          chartInvGramMatrix (I := I) g x x k l =
      (if l = j then (1 : ℝ) else 0) := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g x hx
  have hentry : (chartInvGramMatrix (I := I) g x x *
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x) l j = (1 : Matrix _ _ ℝ) l j := by
    rw [hmul]
  rw [Matrix.one_apply, Matrix.mul_apply] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [chartInvGramMatrix_self_symm (I := I) g x l k]
  ring

end GramBridge

section SymbolComponent


def deTurckCorrectionSymbolComp (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g x k j (extChartAt I x x) *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                    formComp (I := I) x t l b +
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                    formComp (I := I) x t l a -
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                    formComp (I := I) x t a b))) +
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g x i k (extChartAt I x x) *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                    formComp (I := I) x t l b +
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                    formComp (I := I) x t l a -
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                    formComp (I := I) x t a b)))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma deTurckCorrectionSymbolComp_def (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ t i j =
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g x k j (extChartAt I x x) *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) +
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g x i k (extChartAt I x x) *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) := rfl

end SymbolComponent

section ClosedForm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma block_term_a (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (d m : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x a b *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
            formComp (I := I) x t m b) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
        raisedFormContractionSnd (I := I) g x ξ t m := by
  calc
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x a b *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
              formComp (I := I) x t m b)
      = ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
            (raisedCovectorComp (I := I) g x ξ b * formComp (I := I) x t m b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [raisedCovectorComp_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [chartInvGramMatrix_self_symm (I := I) g x a b]
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
          raisedFormContractionSnd (I := I) g x ξ t m := by
        rw [raisedFormContractionSnd_def, Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma block_term_b (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (d m : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x a b *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
            formComp (I := I) x t m a) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
        raisedFormContractionSnd (I := I) g x ξ t m := by
  calc
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x a b *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
              formComp (I := I) x t m a)
      = ∑ a : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
            (raisedCovectorComp (I := I) g x ξ a * formComp (I := I) x t m a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [raisedCovectorComp_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
          raisedFormContractionSnd (I := I) g x ξ t m := by
        rw [raisedFormContractionSnd_def, Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma block_term_trace (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (d m : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x a b *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
            formComp (I := I) x t a b) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
        formMetricTrace (I := I) g x t := by
  rw [formMetricTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma deTurckCorrection_block_contraction (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (d m : Fin (Module.finrank ℝ E)) :
    ∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x a b *
              ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x k l *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                      formComp (I := I) x t l b +
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                      formComp (I := I) x t l a -
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                      formComp (I := I) x t a b)) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
            raisedFormContractionSnd (I := I) g x ξ t m -
        (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
          formMetricTrace (I := I) g x t) := by
  have hstage1 : ∀ a b : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
            (chartInvGramMatrix (I := I) g x x a b *
              ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x k l *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                      formComp (I := I) x t l b +
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                      formComp (I := I) x t l a -
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                      formComp (I := I) x t a b))) =
        chartInvGramMatrix (I := I) g x x a b *
          ((1 / 2 : ℝ) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                formComp (I := I) x t m b +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                formComp (I := I) x t m a -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
                formComp (I := I) x t a b)) := by
    intro a b
    set P : Fin (Module.finrank ℝ E) → ℝ := fun l =>
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
          formComp (I := I) x t l b +
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
          formComp (I := I) x t l a -
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
          formComp (I := I) x t a b with hP
    calc
      ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
              (chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) g x x k l * P l))
        = ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
              (chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g x x k l * P l))) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
              (chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * (chartInvGramMatrix (I := I) g x x k l * P l))) :=
          Finset.sum_comm
      _ = ∑ l : Fin (Module.finrank ℝ E),
            (if l = m then (1 : ℝ) else 0) *
              (chartInvGramMatrix (I := I) g x x a b * ((1 / 2 : ℝ) * P l)) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [← sum_chartGram_mul_chartInvGram_self (I := I) g x m l, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          ring
      _ = chartInvGramMatrix (I := I) g x x a b * ((1 / 2 : ℝ) * P m) := by
          rw [Finset.sum_eq_single m]
          · rw [ite_eq_left rfl, one_mul]
          · intro l _ hl
            rw [ite_eq_right hl, zero_mul]
          · intro hm
            exact absurd (Finset.mem_univ m) hm
  have reorder :
      (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) g x x k l *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) =
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
              (chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) g x x k l *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) := by
    have hrow : (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) g x x k l *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) =
        ∑ k : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
              (chartInvGramMatrix (I := I) g x x a b *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) g x x k l *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
    rw [hrow, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  rw [reorder]
  rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k m *
            (chartInvGramMatrix (I := I) g x x a b *
              ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x k l *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                      formComp (I := I) x t l b +
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                      formComp (I := I) x t l a -
                    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                      formComp (I := I) x t a b)))) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x a b *
          ((1 / 2 : ℝ) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                formComp (I := I) x t m b +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                formComp (I := I) x t m a -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
                formComp (I := I) x t a b)) from by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact hstage1 a b]
  calc
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x a b *
            ((1 / 2 : ℝ) *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                  formComp (I := I) x t m b +
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                  formComp (I := I) x t m a -
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
                  formComp (I := I) x t a b))
      = (1 / 2 : ℝ) * ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x a b *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                  formComp (I := I) x t m b +
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                  formComp (I := I) x t m a -
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
                  formComp (I := I) x t a b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
    _ = (1 / 2 : ℝ) *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x a b *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                  formComp (I := I) x t m b)) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x a b *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                    formComp (I := I) x t m a)) -
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g x x a b *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
                    formComp (I := I) x t a b))) := by
        refine congrArg _ ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
            raisedFormContractionSnd (I := I) g x ξ t m -
          (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
            formMetricTrace (I := I) g x t) := by
        rw [block_term_a (I := I) g x ξ t d m, block_term_b (I := I) g x ξ t d m,
          block_term_trace (I := I) g x ξ t d m]
        ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbolComp_eq_closedForm (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ t i j =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          raisedFormContractionSnd (I := I) g x ξ t j +
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j *
          raisedFormContractionSnd (I := I) g x ξ t i -
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j *
          formMetricTrace (I := I) g x t := by
  have hgram : ∀ k j' : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g x k j' (extChartAt I x x) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k j' :=
    fun k j' => chartGramOnE_extChartAt_self (I := I) g x k j'
  have hinv : ∀ a b : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g x a b (extChartAt I x x) =
        chartInvGramMatrix (I := I) g x x a b :=
    fun a b => chartInvGramOnE_extChartAt_self (I := I) g x a b
  have hksum : ∀ d m : Fin (Module.finrank ℝ E),
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g x k m (extChartAt I x x) *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d *
              raisedFormContractionSnd (I := I) g x ξ t m -
          (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ d * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ m *
            formMetricTrace (I := I) g x t) := by
    intro d m
    rw [← deTurckCorrection_block_contraction (I := I) g x ξ t d m]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hgram k m]
    refine congrArg _ ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hinv a b]
    refine congrArg _ ?_
    refine congrArg _ ?_
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hinv k l]
  have hsecond :
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g x i k (extChartAt I x x) *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b))) =
        ∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g x k i (extChartAt I x x) *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g x a b (extChartAt I x x) *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g x k l (extChartAt I x x) *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ a *
                        formComp (I := I) x t l b +
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ b *
                        formComp (I := I) x t l a -
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                        formComp (I := I) x t a b)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartGramOnE_symm (I := I) g x i k]
  rw [deTurckCorrectionSymbolComp_def, hsecond, hksum i j, hksum j i]
  ring

end ClosedForm

section Linearity

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbolComp_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ (t + t') i j =
      deTurckCorrectionSymbolComp (I := I) g x ξ t i j +
        deTurckCorrectionSymbolComp (I := I) g x ξ t' i j := by
  rw [deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ (t + t') i j,
    deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ t i j,
    deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ t' i j,
    raisedFormContractionSnd_add, raisedFormContractionSnd_add, formMetricTrace_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbolComp_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (a : ℝ) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ (a • t) i j =
      a * deTurckCorrectionSymbolComp (I := I) g x ξ t i j := by
  rw [deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ (a • t) i j,
    deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ t i j,
    raisedFormContractionSnd_smul, raisedFormContractionSnd_smul, formMetricTrace_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbolComp_zero (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) i j = 0 := by
  rw [deTurckCorrectionSymbolComp_eq_closedForm, raisedFormContractionSnd_zero,
    raisedFormContractionSnd_zero, formMetricTrace_zero]
  ring

end Linearity

section Symmetry

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbolComp_symm (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    deTurckCorrectionSymbolComp (I := I) g x ξ t i j =
      deTurckCorrectionSymbolComp (I := I) g x ξ t j i := by
  rw [deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ t i j,
    deTurckCorrectionSymbolComp_eq_closedForm (I := I) g x ξ t j i]
  ring

end Symmetry

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Formula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace DeTurckLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [hSigma : SigmaCompactSpace M] [hT2 : T2Space M]
  [hBoundaryless : BoundarylessManifold I M]

section Output

omit [NeZero (Module.finrank ℝ E)] hSigma hT2 hBoundaryless in
private lemma centeredChartTangentBasis_repr_apply_add (x : M)
    (v₁ v₂ : TangentSpace I x)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂) i =
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁ i +
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂ i := by
  exact congrArg
    (fun p : Fin (Module.finrank ℝ E) →₀ ℝ => p i)
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr.map_add v₁ v₂)

omit [NeZero (Module.finrank ℝ E)] hSigma hT2 hBoundaryless in
private lemma centeredChartTangentBasis_repr_apply_smul (x : M)
    (a : ℝ) (v : TangentSpace I x)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (a • v) i =
      a * (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i := by
  have h := congrArg
    (fun p : Fin (Module.finrank ℝ E) →₀ ℝ => p i)
    ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr.map_smul a v)
  simpa only [Finsupp.smul_apply, smul_eq_mul] using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
def deTurckCorrectionSymbolOutput (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun v w : TangentSpace I x =>
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
            deTurckCorrectionSymbolComp (I := I) g x ξ t i j)
    (fun v₁ v₂ w => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_add]
      ring)
    (fun a v w => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_smul]
      ring)
    (fun v w₁ w₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_add]
      ring)
    (fun a v w => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_smul]
      ring) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma deTurckCorrectionSymbolOutput_apply_apply (g : SmoothRiemannianMetric I M)
    (x : M) (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (v w : TangentSpace I x) :
    deTurckCorrectionSymbolOutput (I := I) g x ξ t v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w j *
            deTurckCorrectionSymbolComp (I := I) g x ξ t i j := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma deTurckCorrectionSymbolOutput_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    deTurckCorrectionSymbolOutput (I := I) g x ξ (t + t') =
      deTurckCorrectionSymbolOutput (I := I) g x ξ t +
        deTurckCorrectionSymbolOutput (I := I) g x ξ t' := by
  ext v w
  rw [LinearMap.add_apply, LinearMap.add_apply, deTurckCorrectionSymbolOutput_apply_apply,
    deTurckCorrectionSymbolOutput_apply_apply, deTurckCorrectionSymbolOutput_apply_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [deTurckCorrectionSymbolComp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma deTurckCorrectionSymbolOutput_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (a : ℝ) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    deTurckCorrectionSymbolOutput (I := I) g x ξ (a • t) =
      a • deTurckCorrectionSymbolOutput (I := I) g x ξ t := by
  ext v w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    deTurckCorrectionSymbolOutput_apply_apply, deTurckCorrectionSymbolOutput_apply_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [deTurckCorrectionSymbolComp_smul]
  ring

end Output

section Bundle

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
def deTurckCorrectionSymbol (g : SmoothRiemannianMetric I M) :
    TensorSymbol (E := E) I M :=
  fun x ξ =>
    { toFun := fun t => deTurckCorrectionSymbolOutput (I := I) g x ξ t
      map_add' := fun t t' => deTurckCorrectionSymbolOutput_add (I := I) g x ξ t t'
      map_smul' := fun a t => by
        simpa using deTurckCorrectionSymbolOutput_smul (I := I) g x ξ a t }

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma deTurckCorrectionSymbol_apply (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    deTurckCorrectionSymbol (I := I) g x ξ t =
      deTurckCorrectionSymbolOutput (I := I) g x ξ t := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbol_apply_apply (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    (deTurckCorrectionSymbol (I := I) g x ξ t)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j) =
      deTurckCorrectionSymbolComp (I := I) g x ξ t i j := by
  classical
  rw [deTurckCorrectionSymbol_apply, deTurckCorrectionSymbolOutput_apply_apply]
  rw [(DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr_self,
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr_self]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      ring
    · intro j' _ hj'
      rw [Finsupp.single_eq_of_ne hj']
      ring
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    rw [Finsupp.single_eq_of_ne hi']
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbol_apply_eq_closedForm (g : SmoothRiemannianMetric I M)
    (x : M) (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i j : Fin (Module.finrank ℝ E)) :
    (deTurckCorrectionSymbol (I := I) g x ξ t)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          raisedFormContractionSnd (I := I) g x ξ t j +
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j *
          raisedFormContractionSnd (I := I) g x ξ t i -
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j *
          formMetricTrace (I := I) g x t := by
  rw [deTurckCorrectionSymbol_apply_apply, deTurckCorrectionSymbolComp_eq_closedForm]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckCorrectionSymbol_apply_symm (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (v w : TangentSpace I x) :
    (deTurckCorrectionSymbol (I := I) g x ξ t) v w =
      (deTurckCorrectionSymbol (I := I) g x ξ t) w v := by
  rw [deTurckCorrectionSymbol_apply, deTurckCorrectionSymbolOutput_apply_apply,
    deTurckCorrectionSymbolOutput_apply_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [deTurckCorrectionSymbolComp_symm (I := I) g x ξ t j i]
  ring

end Bundle

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/DeTurck.lean ======
section


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def deTurckSymbol (g : SmoothRiemannianMetric I M) : TensorSymbol (E := E) I M :=
  fun x ξ => (-2 : ℝ) • ricciSymbol (I := I) g x ξ +
    deTurckCorrectionSymbol (I := I) g x ξ

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma deTurckSymbol_def (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) :
    deTurckSymbol (I := I) g x ξ =
      (-2 : ℝ) • ricciSymbol (I := I) g x ξ +
        deTurckCorrectionSymbol (I := I) g x ξ := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma deTurckSymbol_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    deTurckSymbol (I := I) g x ξ t =
      (-2 : ℝ) • ricciSymbol (I := I) g x ξ t +
        deTurckCorrectionSymbol (I := I) g x ξ t := by
  rw [deTurckSymbol_def, LinearMap.add_apply, LinearMap.smul_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma deTurckSymbol_apply_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (v w : TangentSpace I x) :
    (deTurckSymbol (I := I) g x ξ t) v w =
      -2 * (ricciSymbol (I := I) g x ξ t) v w +
        (deTurckCorrectionSymbol (I := I) g x ξ t) v w := by
  rw [deTurckSymbol_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContraction_eq_snd_of_symm (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (k : Fin (Module.finrank ℝ E)) :
    raisedFormContraction (I := I) g x ξ t k =
      raisedFormContractionSnd (I := I) g x ξ t k :=
  (raisedFormContractionSnd_eq_of_symm (I := I) g x ξ t ht k).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckSymbol_apply_apply_eq_isotropic_of_symm (g : SmoothRiemannianMetric I M)
    (x : M) (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (i k : Fin (Module.finrank ℝ E)) :
    (deTurckSymbol (I := I) g x ξ t)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) =
      metricCovectorNormSq (I := I) g x ξ * formComp (I := I) x t i k := by
  rw [deTurckSymbol_apply_apply]
  rw [ricciSymbol_apply_eq_closedForm (I := I) g x ξ t i k,
    deTurckCorrectionSymbol_apply_eq_closedForm (I := I) g x ξ t i k]
  rw [raisedFormContraction_eq_snd_of_symm (I := I) g x ξ t ht k]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckSymbol_apply_eq_smul_of_symm (g : SmoothRiemannianMetric I M)
    (x : M) (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) :
    deTurckSymbol (I := I) g x ξ t =
      metricCovectorNormSq (I := I) g x ξ • t := by
  refine LinearMap.ext_basis (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x)
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) (fun i k => ?_)
  calc (deTurckSymbol (I := I) g x ξ t)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
      = metricCovectorNormSq (I := I) g x ξ * formComp (I := I) x t i k :=
        deTurckSymbol_apply_apply_eq_isotropic_of_symm (I := I) g x ξ t ht i k
    _ = (metricCovectorNormSq (I := I) g x ξ • t)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) := by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, formComp_def]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckSymbol_isStrictlyParabolic_of_symm (g : SmoothRiemannianMetric I M) (x : M)
    {ξ : E} (hξ : ξ ≠ 0) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) :
    deTurckSymbol (I := I) g x ξ t =
        metricCovectorNormSq (I := I) g x ξ • t ∧
      0 < metricCovectorNormSq (I := I) g x ξ :=
  ⟨deTurckSymbol_apply_eq_smul_of_symm (I := I) g x ξ t ht,
    metricCovectorNormSq_pos (I := I) g x hξ⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem deTurckSymbol_eq_neg_laplacianSymbolCoeff_smul_of_symm
    (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) :
    deTurckSymbol (I := I) g x ξ t =
      (-(deTurckSymbolCoeff (I := I) g x ξ)) • t := by
  rw [deTurckSymbol_apply_eq_smul_of_symm (I := I) g x ξ t ht, deTurckSymbolCoeff_apply,
    neg_neg]

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/PrincipalSymbol/DeTurck.lean ======
