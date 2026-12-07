-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/SecondOrderPart.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Formula.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Basic.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/VectorField/Linearization.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/SecondOrder.lean, DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Remainder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.Variation.Christoffel
import Submission.DG.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
import Submission.DG.Geometry.Metric.DeTurck.Coordinates.Components

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/SecondOrderPart.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Differentiability

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α j l) y := by
  have hcd : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α j l)
      (extChartAt I α).target := chartInvGramOnE_contDiffOn (I := I) g α j l
  have hcd_int : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α j l)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hop : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hat : ContDiffAt ℝ ∞ (chartInvGramOnE (I := I) g α j l) y :=
    hcd_int.contDiffAt (hop.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_contDiff_of_contDiff
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u) := by
  have hfderiv : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hu.fderiv_right (by rw [ENat.coe_top_add_one])
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  exact hfderiv.clm_apply contDiff_const

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_perturbation_contDiff
    (h : ChartMetricPerturbation E) (i a b : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h a b)) :=
  partialDeriv_contDiff_of_contDiff (h.smooth a b) i

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_perturbation_differentiableAt
    (h : ChartMetricPerturbation E) (i a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h a b)) y :=
  ((partialDeriv_perturbation_contDiff h i a b).differentiable (by simp)).differentiableAt

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLinearizedChristoffelPrincipal_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j k y') y := by
  have hcd : ContDiffOn ℝ ∞
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j k y')
      (interior (extChartAt I α).target) :=
    (chartLinearizedChristoffelPrincipal_contDiffOn (I := I) g α h i j k).mono
      interior_subset
  have hat : ContDiffAt ℝ ∞
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j k y') y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_partialDeriv_perturbation_swap
    (h : ChartMetricPerturbation E) (a b p q : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b)) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h a b)) y := by
  classical
  have hsmooth : ContDiff ℝ ∞ (h a b) := h.smooth a b
  have hcontDiffAt : ContDiffAt ℝ ∞ (h a b) y := hsmooth.contDiffAt
  have hsymm2 : IsSymmSndFDerivAt ℝ (h a b) y := by
    refine ContDiffAt.isSymmSndFDerivAt hcontDiffAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    decide
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ (h a b)) y := by
    have hfderiv : ContDiff ℝ ∞ (fderiv ℝ (h a b)) :=
      hsmooth.fderiv_right (by rw [ENat.coe_top_add_one])
    exact (hfderiv.differentiable (by simp)).differentiableAt
  have hkey : ∀ r s : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) s (h a b)) y =
        (fderiv ℝ (fderiv ℝ (h a b)) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r))
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) s) := by
    intro r s
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    set L : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) s)
    have hcomp_eq : (fun z : E => fderiv ℝ (h a b) z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) s)) =
        L ∘ (fderiv ℝ (h a b)) := by
      funext z; rfl
    rw [hcomp_eq, fderiv_comp y L.differentiableAt hg_diff, L.fderiv]
    rfl
  rw [hkey p q, hkey q p]
  exact hsymm2 _ _

end Differentiability

def chartRicciSecondOrderPart (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciSecondOrderPart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPart (I := I) g α h i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y) :=
  rfl

def chartRicciSecondOrderPrincipalSymbol (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciSecondOrderPrincipalSymbol_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y) :=
  rfl

def chartRicciFirstOrderRemainder (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) -
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartRicciFirstOrderRemainder_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α h i k y =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) -
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) :=
  rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedChristoffelPrincipal
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (a b j d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b j y') y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y)) := by
  classical
  set S : Fin (Module.finrank ℝ E) → E → ℝ := fun l y' =>
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y' +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y' -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y' with hS
  have hS_diff : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (S l) y := by
    intro l
    have h1 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y :=
      partialDeriv_perturbation_differentiableAt h a l b y
    have h2 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y :=
      partialDeriv_perturbation_differentiableAt h b l a y
    have h3 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y :=
      partialDeriv_perturbation_differentiableAt h l a b y
    exact (h1.add h2).sub h3
  have hG_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α j l) y :=
    fun l => chartInvGramOnE_differentiableAt_interior (I := I) g α j l hy
  have hsummand_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α j l y' * S l y') y :=
    fun l => (hG_diff l).mul (hS_diff l)
  have hrewrite : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b j y') =
      fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α j l y' * S l y' := by
    funext y'
    rw [chartLinearizedChristoffelPrincipal_def]
  rw [hrewrite]
  rw [partialDeriv_const_mul (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y' * S l y')
        (DifferentiableAt.fun_sum (fun l _ => hsummand_diff l))]
  congr 1
  rw [partialDeriv_sum Finset.univ
        (fun l y' => chartInvGramOnE (I := I) g α j l y' * S l y')
        (fun l _ => hsummand_diff l)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_mul (chartInvGramOnE (I := I) g α j l) (S l)
        (hG_diff l) (hS_diff l)]
  have hSderiv : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (S l) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y := by
    have h1 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y :=
      partialDeriv_perturbation_differentiableAt h a l b y
    have h2 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y :=
      partialDeriv_perturbation_differentiableAt h b l a y
    have h3 : DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y :=
      partialDeriv_perturbation_differentiableAt h l a b y
    rw [hS]
    rw [partialDeriv_sub (E := E)
          (fun y' => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y' +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y')
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) (h1.add h2) h3]
    rw [partialDeriv_add (E := E)
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) h1 h2]
  rw [hSderiv, hS]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_eq_principalSymbol_add_remainder
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α h i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y +
        chartRicciFirstOrderRemainder (I := I) g α h i k y := by
  classical
  rw [chartRicciSecondOrderPart_def]
  have hexpand : ∀ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y =
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y))) -
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y))) := by
    intro j
    rw [partialDeriv_chartLinearizedChristoffelPrincipal (I := I) g α h i k j j hy,
      partialDeriv_chartLinearizedChristoffelPrincipal (I := I) g α h i j j k hy]
  rw [Finset.sum_congr rfl (fun j _ => hexpand j)]
  have hsplit : ∀ j : Fin (Module.finrank ℝ E),
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y))) -
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) +
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y))) =
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y) -
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y)) +
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) -
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y)) := by
    intro j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hsplit j)]
  rw [Finset.sum_add_distrib]
  have hrem : (∑ j : Fin (Module.finrank ℝ E),
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y) -
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y))) =
      chartRicciFirstOrderRemainder (I := I) g α h i k y := by
    rw [chartRicciFirstOrderRemainder_def]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsymbol : (∑ j : Fin (Module.finrank ℝ E),
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y) -
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y))) =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y := by
    rw [chartRicciSecondOrderPrincipalSymbol_def]
    have hcombine : ∀ j : Fin (Module.finrank ℝ E),
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α j l y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y) -
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α j l y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y)) =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y) := by
      intro j
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [partialDeriv_partialDeriv_perturbation_swap h l i j k y]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hcombine j), ← Finset.mul_sum]
  rw [hrem, hsymbol, add_comm]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_eq_principalSymbol_add_remainder_of_mem_source
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (chartAt H α).source) :
    chartRicciSecondOrderPart (I := I) g α h i k (extChartAt I α x) =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k (extChartAt I α x) +
        chartRicciFirstOrderRemainder (I := I) g α h i k (extChartAt I α x) := by
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  have hx_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  exact chartRicciSecondOrderPart_eq_principalSymbol_add_remainder (I := I) g α h i k hx_int

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_eq_first_order_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α h i k y =
      ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
            ((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
            (-(1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y +
            ((1 / 2 : ℝ) * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (chartInvGramOnE (I := I) g α j l) y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) := by
  classical
  rw [chartRicciFirstOrderRemainder_def]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciSecondOrderPart_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPart (I := I) g α
      (0 : ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciSecondOrderPart_def]
  have hzero : ∀ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) i k j y') y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) i j j y') y = 0 := by
    intro j
    have hik : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
        (0 : ChartMetricPerturbation E) i k j y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_zero]
    have hij : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
        (0 : ChartMetricPerturbation E) i j j y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_zero]
    rw [hik, hij, partialDeriv_const, partialDeriv_const, sub_zero]
  rw [Finset.sum_congr rfl (fun j _ => hzero j), Finset.sum_const_zero]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α (h₁ + h₂) i k y =
      chartRicciSecondOrderPart (I := I) g α h₁ i k y +
        chartRicciSecondOrderPart (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciSecondOrderPart_def, chartRicciSecondOrderPart_def,
    chartRicciSecondOrderPart_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hadd_ik : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) i k j y')
        y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y') y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y') y := by
    have heq : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
          (h₁ + h₂) i k j y') =
        fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y' +
          chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y' := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_add]
    rw [heq, partialDeriv_add (E := E)
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i k j y')
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₂ i k j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₁ i k j hy)
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₂ i k j hy)]
  have hadd_ij : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) i j j y')
        y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y') y +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y') y := by
    have heq : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
          (h₁ + h₂) i j j y') =
        fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y' +
          chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y' := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_add]
    rw [heq, partialDeriv_add (E := E)
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₁ i j j y')
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h₂ i j j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₁ i j j hy)
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h₂ i j j hy)]
  rw [hadd_ik, hadd_ij]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPart_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartRicciSecondOrderPart (I := I) g α (c • h) i k y =
      c • chartRicciSecondOrderPart (I := I) g α h i k y := by
  classical
  rw [chartRicciSecondOrderPart_def, chartRicciSecondOrderPart_def, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hsmul_ik : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α (c • h) i k j y')
        y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i k j y') y := by
    have heq : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
          (c • h) i k j y') =
        fun y' => c • chartLinearizedChristoffelPrincipal (I := I) g α h i k j y' := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_smul]
    rw [heq, partialDeriv_const_smul (E := E) c
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i k j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h i k j hy),
      smul_eq_mul]
  have hsmul_ij : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α (c • h) i j j y')
        y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j j y') y := by
    have heq : (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α
          (c • h) i j j y') =
        fun y' => c • chartLinearizedChristoffelPrincipal (I := I) g α h i j j y' := by
      funext y'; rw [chartLinearizedChristoffelPrincipal_smul]
    rw [heq, partialDeriv_const_smul (E := E) c
          (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h i j j y')
          (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h i j j hy),
      smul_eq_mul]
  rw [hsmul_ik, hsmul_ij]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciSecondOrderPrincipalSymbol_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α
      (0 : ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def]
  have hiter : ∀ p q a b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((0 : ChartMetricPerturbation E) a b)) y = 0 := by
    intro p q a b
    have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((0 : ChartMetricPerturbation E) a b) =
        fun _ : E => (0 : ℝ) := by
      funext y'
      have hconst : ((0 : ChartMetricPerturbation E) a b) = fun _ : E => (0 : ℝ) := rfl
      rw [hconst, partialDeriv_const]
    rw [hinner, partialDeriv_const]
  have hzero : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            ((0 : ChartMetricPerturbation E) l k)) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            ((0 : ChartMetricPerturbation E) i j)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            ((0 : ChartMetricPerturbation E) i k)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            ((0 : ChartMetricPerturbation E) l j)) y) = 0 := by
    intro j l
    rw [hiter j i l k, hiter k l i j, hiter j l i k, hiter k i l j]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero j l))]
  rw [Finset.sum_const_zero, Finset.sum_const_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_partialDeriv_add_apply
    (h₁ h₂ : ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b)) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b)) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b)) y := by
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b) =
      fun y' => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b) y' +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b) y' := by
    funext y'
    have heq : ((h₁ + h₂) a b) = fun y'' => h₁ a b y'' + h₂ a b y'' := rfl
    rw [heq, partialDeriv_add (E := E) (h₁ a b) (h₂ a b)
          (h₁.differentiableAt a b y') (h₂.differentiableAt a b y')]
  rw [hinner, partialDeriv_add (E := E)
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b)) (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b))
        (partialDeriv_perturbation_differentiableAt h₁ q a b y)
        (partialDeriv_perturbation_differentiableAt h₂ q a b y)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_partialDeriv_smul_apply
    (c : ℝ) (h : ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((c • h) a b)) y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b)) y := by
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((c • h) a b) =
      fun y' => c • DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b) y' := by
    funext y'
    have heq : ((c • h) a b) = fun y'' => c • h a b y'' := rfl
    rw [heq, partialDeriv_const_smul (E := E) c (h a b) (h.differentiableAt a b y')]
  rw [hinner, partialDeriv_const_smul (E := E) c
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b))
        (partialDeriv_perturbation_differentiableAt h q a b y), smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciSecondOrderPrincipalSymbol_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α (h₁ + h₂) i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h₁ i k y +
        chartRicciSecondOrderPrincipalSymbol (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def,
    chartRicciSecondOrderPrincipalSymbol_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_partialDeriv_add_apply h₁ h₂ j i l k y,
    partialDeriv_partialDeriv_add_apply h₁ h₂ k l i j y,
    partialDeriv_partialDeriv_add_apply h₁ h₂ j l i k y,
    partialDeriv_partialDeriv_add_apply h₁ h₂ k i l j y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciSecondOrderPrincipalSymbol_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α (c • h) i k y =
      c • chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def,
    smul_eq_mul]
  have hsummand : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l k)) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i j)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i k)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l j)) y) =
      c * (chartInvGramOnE (I := I) g α j l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y)) := by
    intro j l
    rw [partialDeriv_partialDeriv_smul_apply c h j i l k y,
      partialDeriv_partialDeriv_smul_apply c h k l i j y,
      partialDeriv_partialDeriv_smul_apply c h j l i k y,
      partialDeriv_partialDeriv_smul_apply c h k i l j y]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hsummand j l))]
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        c * (chartInvGramOnE (I := I) g α j l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y))) =
      c * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α j l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y) :=
    fun j => by rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartRicciFirstOrderRemainder_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α
      (0 : ChartMetricPerturbation E) i k y = 0 := by
  classical
  rw [chartRicciFirstOrderRemainder_def]
  have hzero1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((0 : ChartMetricPerturbation E) l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k ((0 : ChartMetricPerturbation E) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((0 : ChartMetricPerturbation E) i k) y) = 0 := by
    intro j l
    have e1 : ((0 : ChartMetricPerturbation E) l k) = fun _ : E => (0 : ℝ) := rfl
    have e2 : ((0 : ChartMetricPerturbation E) l i) = fun _ : E => (0 : ℝ) := rfl
    have e3 : ((0 : ChartMetricPerturbation E) i k) = fun _ : E => (0 : ℝ) := rfl
    rw [e1, e2, e3]
    simp only [partialDeriv_const]
    ring
  have hzero2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((0 : ChartMetricPerturbation E) l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j ((0 : ChartMetricPerturbation E) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((0 : ChartMetricPerturbation E) i j) y) = 0 := by
    intro j l
    have e1 : ((0 : ChartMetricPerturbation E) l j) = fun _ : E => (0 : ℝ) := rfl
    have e2 : ((0 : ChartMetricPerturbation E) l i) = fun _ : E => (0 : ℝ) := rfl
    have e3 : ((0 : ChartMetricPerturbation E) i j) = fun _ : E => (0 : ℝ) := rfl
    rw [e1, e2, e3]
    simp only [partialDeriv_const]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero1 j l))]
  rw [Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => hzero2 j l))]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α (h₁ + h₂) i k y =
      chartRicciFirstOrderRemainder (I := I) g α h₁ i k y +
        chartRicciFirstOrderRemainder (I := I) g α h₂ i k y := by
  classical
  rw [chartRicciFirstOrderRemainder_def, chartRicciFirstOrderRemainder_def,
    chartRicciFirstOrderRemainder_def]
  have hsummand1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k ((h₁ + h₂) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i k) y) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₁ l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h₁ l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₁ i k) y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₂ l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h₂ l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₂ i k) y) := by
    intro j l
    have ea : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l k) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₁ l k) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₂ l k) y := by
      have heq : ((h₁ + h₂) l k) = fun y'' => h₁ l k y'' + h₂ l k y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ l k) (h₂ l k)
            (h₁.differentiableAt l k y) (h₂.differentiableAt l k y)]
    have eb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k ((h₁ + h₂) l i) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h₁ l i) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h₂ l i) y := by
      have heq : ((h₁ + h₂) l i) = fun y'' => h₁ l i y'' + h₂ l i y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ l i) (h₂ l i)
            (h₁.differentiableAt l i y) (h₂.differentiableAt l i y)]
    have ec : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i k) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₁ i k) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₂ i k) y := by
      have heq : ((h₁ + h₂) i k) = fun y'' => h₁ i k y'' + h₂ i k y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ i k) (h₂ i k)
            (h₁.differentiableAt i k y) (h₂.differentiableAt i k y)]
    rw [ea, eb, ec]
    ring
  have hsummand2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j ((h₁ + h₂) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i j) y) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₁ l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h₁ l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₁ i j) y) +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₂ l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h₂ l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₂ i j) y) := by
    intro j l
    have ea : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((h₁ + h₂) l j) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₁ l j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h₂ l j) y := by
      have heq : ((h₁ + h₂) l j) = fun y'' => h₁ l j y'' + h₂ l j y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ l j) (h₂ l j)
            (h₁.differentiableAt l j y) (h₂.differentiableAt l j y)]
    have eb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j ((h₁ + h₂) l i) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h₁ l i) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h₂ l i) y := by
      have heq : ((h₁ + h₂) l i) = fun y'' => h₁ l i y'' + h₂ l i y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ l i) (h₂ l i)
            (h₁.differentiableAt l i y) (h₂.differentiableAt l i y)]
    have ec : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((h₁ + h₂) i j) y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₁ i j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h₂ i j) y := by
      have heq : ((h₁ + h₂) i j) = fun y'' => h₁ i j y'' + h₂ i j y'' := rfl
      rw [heq, partialDeriv_add (E := E) (h₁ i j) (h₂ i j)
            (h₁.differentiableAt i j y) (h₂.differentiableAt i j y)]
    rw [ea, eb, ec]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand1 j l)),
    Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand2 j l))]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib),
    Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib),
    Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartRicciFirstOrderRemainder_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciFirstOrderRemainder (I := I) g α (c • h) i k y =
      c • chartRicciFirstOrderRemainder (I := I) g α h i k y := by
  classical
  rw [chartRicciFirstOrderRemainder_def, chartRicciFirstOrderRemainder_def, smul_eq_mul]
  have hsummand1 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k ((c • h) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i k) y) =
      c * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y)) := by
    intro j l
    have ea : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l k) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k) y := by
      have heq : ((c • h) l k) = fun y'' => c • h l k y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h l k) (h.differentiableAt l k y),
        smul_eq_mul]
    have eb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k ((c • h) l i) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i) y := by
      have heq : ((c • h) l i) = fun y'' => c • h l i y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h l i) (h.differentiableAt l i y),
        smul_eq_mul]
    have ec : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i k) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k) y := by
      have heq : ((c • h) i k) = fun y'' => c • h i k y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h i k) (h.differentiableAt i k y),
        smul_eq_mul]
    rw [ea, eb, ec]
    ring
  have hsummand2 : ∀ j l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j ((c • h) l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i j) y) =
      c * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartInvGramOnE (I := I) g α j l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y)) := by
    intro j l
    have ea : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i ((c • h) l j) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y := by
      have heq : ((c • h) l j) = fun y'' => c • h l j y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h l j) (h.differentiableAt l j y),
        smul_eq_mul]
    have eb : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j ((c • h) l i) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y := by
      have heq : ((c • h) l i) = fun y'' => c • h l i y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h l i) (h.differentiableAt l i y),
        smul_eq_mul]
    have ec : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) i j) y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y := by
      have heq : ((c • h) i j) = fun y'' => c • h i j y'' := rfl
      rw [heq, partialDeriv_const_smul (E := E) c (h i j) (h.differentiableAt i j y),
        smul_eq_mul]
    rw [ea, eb, ec]
    ring
  rw [Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand1 j l)),
    Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun l _ => hsummand2 j l))]
  rw [Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ c).symm),
    Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ c).symm),
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartRicciSecondOrderPrincipalSymbol_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartRicciSecondOrderPrincipalSymbol (I := I) g α h i k y =
      chartRicciSecondOrderPrincipalSymbol (I := I) g α h k i y := by
  classical
  rw [chartRicciSecondOrderPrincipalSymbol_def, chartRicciSecondOrderPrincipalSymbol_def]
  congr 1
  have hsplit : ∀ p q : Fin (Module.finrank ℝ E),
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y) +
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y) -
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y) -
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y) := by
    intro p q
    have hinner : ∀ j : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y) +
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y) -
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y) -
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y) := by
      intro j
      rw [show (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α j l y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y +
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y -
                 DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y)) =
            (∑ l : Fin (Module.finrank ℝ E),
              (chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l q)) y +
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p j)) y -
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h p q)) y -
                chartInvGramOnE (I := I) g α j l y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h l j)) y)) from
        Finset.sum_congr rfl (fun l _ => by ring)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ => hinner j)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit i k, hsplit k i]
  have hA : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l i)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [chartInvGramOnE_symm (I := I) g α l j y, h.symm_fun j i,
      partialDeriv_partialDeriv_perturbation_swap h i j l k y]
  have hB : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h k j)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l k)) y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [chartInvGramOnE_symm (I := I) g α l j y, h.symm_fun k l,
      partialDeriv_partialDeriv_perturbation_swap h l k i j y]
  have hC : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h k i)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i k)) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [h.symm_fun k i]
  have hD : (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h l j)) y) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α j l y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [partialDeriv_partialDeriv_perturbation_swap h l j i k y]
  rw [hA, hB, hC, hD]
  ring

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/SecondOrderPart.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Formula.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section InvGramBridge

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_extChartAt_self (g : SmoothRiemannianMetric I M) (x : M)
    (j l : Fin (Module.finrank ℝ E)) :
    chartInvGramOnE (I := I) g x j l (extChartAt I x x) =
      chartInvGramMatrix (I := I) g x x j l := by
  rw [chartInvGramOnE_def, extChartAt_to_inv]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartInvGramMatrix_self_symm (g : SmoothRiemannianMetric I M) (x : M)
    (j l : Fin (Module.finrank ℝ E)) :
    chartInvGramMatrix (I := I) g x x j l =
      chartInvGramMatrix (I := I) g x x l j := by
  have hHerm : (chartInvGramMatrix (I := I) g x x).IsHermitian := by
    unfold chartInvGramMatrix
    exact (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g x x).inv
  have hentry := hHerm.apply l j
  rwa [star_trivial] at hentry

end InvGramBridge

section FibreForm

def formComp (x : M)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (c d : Fin (Module.finrank ℝ E)) : ℝ :=
  t (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x c)
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x d)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
@[simp] lemma formComp_def (x : M)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (c d : Fin (Module.finrank ℝ E)) :
    formComp (I := I) x t c d =
      t (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x c)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x d) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
@[simp] lemma formComp_zero (x : M) (c d : Fin (Module.finrank ℝ E)) :
    formComp (I := I) x
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) c d = 0 := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma formComp_add (x : M)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (c d : Fin (Module.finrank ℝ E)) :
    formComp (I := I) x (t + t') c d =
      formComp (I := I) x t c d + formComp (I := I) x t' c d := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma formComp_smul (x : M) (a : ℝ)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (c d : Fin (Module.finrank ℝ E)) :
    formComp (I := I) x (a • t) c d = a * formComp (I := I) x t c d := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
lemma formComp_symm (x : M)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (c d : Fin (Module.finrank ℝ E)) :
    formComp (I := I) x t c d = formComp (I := I) x t d c := by
  rw [formComp_def, formComp_def, ht]

def formMetricTrace (g : SmoothRiemannianMetric I M) (x : M)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    ∑ n : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x m n * formComp (I := I) x t m n

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma formMetricTrace_def (g : SmoothRiemannianMetric I M) (x : M)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    formMetricTrace (I := I) g x t =
      ∑ m : Fin (Module.finrank ℝ E),
        ∑ n : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x m n * formComp (I := I) x t m n := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma formMetricTrace_zero (g : SmoothRiemannianMetric I M) (x : M) :
    formMetricTrace (I := I) g x
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) = 0 := by
  rw [formMetricTrace_def]
  exact Finset.sum_eq_zero fun m _ =>
    Finset.sum_eq_zero fun n _ => by rw [formComp_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma formMetricTrace_add (g : SmoothRiemannianMetric I M) (x : M)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    formMetricTrace (I := I) g x (t + t') =
      formMetricTrace (I := I) g x t + formMetricTrace (I := I) g x t' := by
  rw [formMetricTrace_def, formMetricTrace_def, formMetricTrace_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [formComp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma formMetricTrace_smul (g : SmoothRiemannianMetric I M) (x : M) (a : ℝ)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    formMetricTrace (I := I) g x (a • t) = a * formMetricTrace (I := I) g x t := by
  rw [formMetricTrace_def, formMetricTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [formComp_smul]
  ring

def raisedFormContraction (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (k : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ l : Fin (Module.finrank ℝ E),
    raisedCovectorComp (I := I) g x ξ l * formComp (I := I) x t l k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma raisedFormContraction_def (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    raisedFormContraction (I := I) g x ξ t k =
      ∑ l : Fin (Module.finrank ℝ E),
        raisedCovectorComp (I := I) g x ξ l * formComp (I := I) x t l k := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContraction_zero (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (k : Fin (Module.finrank ℝ E)) :
    raisedFormContraction (I := I) g x ξ
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) k = 0 := by
  rw [raisedFormContraction_def]
  exact Finset.sum_eq_zero fun l _ => by rw [formComp_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContraction_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    raisedFormContraction (I := I) g x ξ (t + t') k =
      raisedFormContraction (I := I) g x ξ t k +
        raisedFormContraction (I := I) g x ξ t' k := by
  rw [raisedFormContraction_def, raisedFormContraction_def, raisedFormContraction_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [formComp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContraction_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) (a : ℝ)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (k : Fin (Module.finrank ℝ E)) :
    raisedFormContraction (I := I) g x ξ (a • t) k =
      a * raisedFormContraction (I := I) g x ξ t k := by
  rw [raisedFormContraction_def, raisedFormContraction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [formComp_smul]
  ring

def raisedFormContractionSnd (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E),
    raisedCovectorComp (I := I) g x ξ j * formComp (I := I) x t i j

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma raisedFormContractionSnd_def (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    raisedFormContractionSnd (I := I) g x ξ t i =
      ∑ j : Fin (Module.finrank ℝ E),
        raisedCovectorComp (I := I) g x ξ j * formComp (I := I) x t i j := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContractionSnd_zero (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (i : Fin (Module.finrank ℝ E)) :
    raisedFormContractionSnd (I := I) g x ξ
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) i = 0 := by
  rw [raisedFormContractionSnd_def]
  exact Finset.sum_eq_zero fun j _ => by rw [formComp_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContractionSnd_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    raisedFormContractionSnd (I := I) g x ξ (t + t') i =
      raisedFormContractionSnd (I := I) g x ξ t i +
        raisedFormContractionSnd (I := I) g x ξ t' i := by
  rw [raisedFormContractionSnd_def, raisedFormContractionSnd_def,
    raisedFormContractionSnd_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [formComp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContractionSnd_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (a : ℝ) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    raisedFormContractionSnd (I := I) g x ξ (a • t) i =
      a * raisedFormContractionSnd (I := I) g x ξ t i := by
  rw [raisedFormContractionSnd_def, raisedFormContractionSnd_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [formComp_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma raisedFormContractionSnd_eq_of_symm (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (i : Fin (Module.finrank ℝ E)) :
    raisedFormContractionSnd (I := I) g x ξ t i =
      raisedFormContraction (I := I) g x ξ t i := by
  rw [raisedFormContractionSnd_def, raisedFormContraction_def]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [formComp_symm (I := I) x t ht i j]

end FibreForm

section SymbolComponent

def ricciSymbolComp (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
    ∑ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g x j l (extChartAt I x x) *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
            formComp (I := I) x t l k +
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
            formComp (I := I) x t i j -
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
            formComp (I := I) x t i k -
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
            formComp (I := I) x t l j)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma ricciSymbolComp_def (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ t i k =
      (1 / 2 : ℝ) * ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g x j l (extChartAt I x x) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j) := rfl

end SymbolComponent

section ClosedForm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_term_one (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l k) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
        raisedFormContraction (I := I) g x ξ t k := by
  calc
    ∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k)
      = ∑ l : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k) := Finset.sum_comm
    _ = ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
            (raisedCovectorComp (I := I) g x ξ l * formComp (I := I) x t l k) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [raisedCovectorComp_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [chartInvGramMatrix_self_symm (I := I) g x j l]
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          raisedFormContraction (I := I) g x ξ t k := by
        rw [raisedFormContraction_def, Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_term_two (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i j) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k *
        raisedFormContractionSnd (I := I) g x ξ t i := by
  calc
    ∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j)
      = ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k *
            (raisedCovectorComp (I := I) g x ξ j * formComp (I := I) x t i j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [raisedCovectorComp_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k *
          raisedFormContractionSnd (I := I) g x ξ t i := by
        rw [raisedFormContractionSnd_def, Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_term_three (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i k) =
      metricCovectorNormSq (I := I) g x ξ * formComp (I := I) x t i k := by
  rw [metricCovectorNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma sum_term_four (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l j) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
        formMetricTrace (I := I) g x t := by
  calc
    ∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j)
      = ∑ m : Fin (Module.finrank ℝ E),
          ∑ n : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              (chartInvGramMatrix (I := I) g x x m n *
                formComp (I := I) x t m n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [chartInvGramMatrix_self_symm (I := I) g x n m]
        ring
    _ = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          formMetricTrace (I := I) g x t := by
        rw [formMetricTrace_def, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma ricciSymbol_doubleSum_split (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j) =
      (∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k)) +
      (∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j)) -
      (∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k)) -
      (∑ j : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j)) := by
  have hdist : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x j l *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l k +
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i j -
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i k -
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l j) =
        chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l k) +
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i j) -
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
              formComp (I := I) x t i k) -
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
              formComp (I := I) x t l j) := fun j l => by ring
  have hrow : ∀ j : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j)) =
        (∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g x x j l *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k)) +
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x j l *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                  formComp (I := I) x t i j)) -
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x j l *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                  formComp (I := I) x t i k)) -
          (∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g x x j l *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                  formComp (I := I) x t l j)) := by
    intro j
    rw [Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hdist j l),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrow j),
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbolComp_eq_closedForm (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ t i k =
      (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          raisedFormContraction (I := I) g x ξ t k) +
        (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k *
          raisedFormContractionSnd (I := I) g x ξ t i) -
        (1 / 2 : ℝ) * (metricCovectorNormSq (I := I) g x ξ *
          formComp (I := I) x t i k) -
        (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * formMetricTrace (I := I) g x t) := by
  rw [ricciSymbolComp_def]
  have hgram : ∀ j l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g x j l (extChartAt I x x) =
        chartInvGramMatrix (I := I) g x x j l :=
    fun j l => chartInvGramOnE_extChartAt_self (I := I) g x j l
  rw [show (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g x j l (extChartAt I x x) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j)) =
      (∑ j : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g x x j l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l k +
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i j -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ j * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ l *
                formComp (I := I) x t i k -
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
                formComp (I := I) x t l j)) from by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hgram j l]]
  rw [ricciSymbol_doubleSum_split (I := I) g x ξ t i k,
    sum_term_one (I := I) g x ξ t i k, sum_term_two (I := I) g x ξ t i k,
    sum_term_three (I := I) g x ξ t i k, sum_term_four (I := I) g x ξ t i k]
  ring

end ClosedForm

section Linearity

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbolComp_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ (t + t') i k =
      ricciSymbolComp (I := I) g x ξ t i k +
        ricciSymbolComp (I := I) g x ξ t' i k := by
  rw [ricciSymbolComp_eq_closedForm (I := I) g x ξ (t + t') i k,
    ricciSymbolComp_eq_closedForm (I := I) g x ξ t i k,
    ricciSymbolComp_eq_closedForm (I := I) g x ξ t' i k,
    raisedFormContraction_add, raisedFormContractionSnd_add, formComp_add,
    formMetricTrace_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbolComp_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) (a : ℝ)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ (a • t) i k =
      a * ricciSymbolComp (I := I) g x ξ t i k := by
  rw [ricciSymbolComp_eq_closedForm (I := I) g x ξ (a • t) i k,
    ricciSymbolComp_eq_closedForm (I := I) g x ξ t i k,
    raisedFormContraction_smul, raisedFormContractionSnd_smul, formComp_smul,
    formMetricTrace_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbolComp_zero (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ
      (0 : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) i k = 0 := by
  rw [ricciSymbolComp_eq_closedForm, raisedFormContraction_zero,
    raisedFormContractionSnd_zero, formComp_zero, formMetricTrace_zero]
  ring

end Linearity

section Symmetry

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbolComp_symm (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (i k : Fin (Module.finrank ℝ E)) :
    ricciSymbolComp (I := I) g x ξ t i k =
      ricciSymbolComp (I := I) g x ξ t k i := by
  rw [ricciSymbolComp_eq_closedForm (I := I) g x ξ t i k,
    ricciSymbolComp_eq_closedForm (I := I) g x ξ t k i]
  rw [raisedFormContractionSnd_eq_of_symm (I := I) g x ξ t ht i,
    raisedFormContractionSnd_eq_of_symm (I := I) g x ξ t ht k,
    formComp_symm (I := I) x t ht i k]
  ring

end Symmetry

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Formula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

section Output

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
private lemma centeredChartTangentBasis_repr_apply_add (x : M)
    (v₁ v₂ : TangentSpace I x)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (v₁ + v₂) i =
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₁ i +
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v₂ i := by
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, ← Module.Basis.coord_apply,
    map_add]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
private lemma centeredChartTangentBasis_repr_apply_smul (x : M) (a : ℝ)
    (v : TangentSpace I x)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr (a • v) i =
      a * (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i := by
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_smul, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
def ricciSymbolOutput (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun v w : TangentSpace I x =>
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
            ricciSymbolComp (I := I) g x ξ t i k)
    (fun v₁ v₂ w => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_add]
      ring)
    (fun a v w => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_smul]
      ring)
    (fun v w₁ w₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_add]
      ring)
    (fun a v w => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [centeredChartTangentBasis_repr_apply_smul]
      ring) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma ricciSymbolOutput_apply_apply (g : SmoothRiemannianMetric I M) (x : M)
    (ξ : E) (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (v w : TangentSpace I x) :
    ricciSymbolOutput (I := I) g x ξ t v w =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v i *
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w k *
            ricciSymbolComp (I := I) g x ξ t i k := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma ricciSymbolOutput_add (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t t' : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    ricciSymbolOutput (I := I) g x ξ (t + t') =
      ricciSymbolOutput (I := I) g x ξ t + ricciSymbolOutput (I := I) g x ξ t' := by
  ext v w
  rw [LinearMap.add_apply, LinearMap.add_apply, ricciSymbolOutput_apply_apply,
    ricciSymbolOutput_apply_apply, ricciSymbolOutput_apply_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ricciSymbolComp_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma ricciSymbolOutput_smul (g : SmoothRiemannianMetric I M) (x : M) (ξ : E) (a : ℝ)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    ricciSymbolOutput (I := I) g x ξ (a • t) =
      a • ricciSymbolOutput (I := I) g x ξ t := by
  ext v w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    ricciSymbolOutput_apply_apply, ricciSymbolOutput_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ricciSymbolComp_smul]
  ring

end Output

section Bundle

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] in
def ricciSymbol (g : SmoothRiemannianMetric I M) : TensorSymbol (E := E) I M :=
  fun x ξ =>
    { toFun := fun t => ricciSymbolOutput (I := I) g x ξ t
      map_add' := fun t t' => ricciSymbolOutput_add (I := I) g x ξ t t'
      map_smul' := fun a t => by
        simpa using ricciSymbolOutput_smul (I := I) g x ξ a t }

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma ricciSymbol_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    ricciSymbol (I := I) g x ξ t = ricciSymbolOutput (I := I) g x ξ t := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbol_apply_apply (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    (ricciSymbol (I := I) g x ξ t)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) =
      ricciSymbolComp (I := I) g x ξ t i k := by
  classical
  rw [ricciSymbol_apply, ricciSymbolOutput_apply_apply]
  rw [(DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr_self,
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr_self]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      ring
    · intro k' _ hk'
      rw [Finsupp.single_eq_of_ne hk']
      ring
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro i' _ hi'
    rw [Finsupp.single_eq_of_ne hi']
    simp
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbol_apply_eq_closedForm (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (i k : Fin (Module.finrank ℝ E)) :
    (ricciSymbol (I := I) g x ξ t)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) =
      (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          raisedFormContraction (I := I) g x ξ t k) +
        (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k *
          raisedFormContractionSnd (I := I) g x ξ t i) -
        (1 / 2 : ℝ) * (metricCovectorNormSq (I := I) g x ξ *
          formComp (I := I) x t i k) -
        (1 / 2 : ℝ) * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ i *
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ξ k * formMetricTrace (I := I) g x t) := by
  rw [ricciSymbol_apply_apply, ricciSymbolComp_eq_closedForm]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem ricciSymbol_apply_symm (g : SmoothRiemannianMetric I M) (x : M) (ξ : E)
    (t : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (ht : ∀ v w, t v w = t w v) (v w : TangentSpace I x) :
    (ricciSymbol (I := I) g x ξ t) v w = (ricciSymbol (I := I) g x ξ t) w v := by
  rw [ricciSymbol_apply, ricciSymbolOutput_apply_apply,
    ricciSymbolOutput_apply_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ricciSymbolComp_symm (I := I) g x ξ t ht k i]
  ring

end Bundle

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Symbol/Basic.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/VectorField/Linearization.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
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


def chartLinearizedDeTurckVFPrincipal (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α a b y *
      chartLinearizedChristoffelPrincipal (I := I) g α h a b k y

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartLinearizedDeTurckVFPrincipal_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α h k y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b y *
          chartLinearizedChristoffelPrincipal (I := I) g α h a b k y := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α
      (0 : ChartMetricPerturbation E) k y = 0 := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def]
  calc
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b y *
          chartLinearizedChristoffelPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) a b k y
        = ∑ _a : Fin (Module.finrank ℝ E), ∑ _b : Fin (Module.finrank ℝ E),
            (0 : ℝ) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [chartLinearizedChristoffelPrincipal_zero, mul_zero]
    _ = 0 := by simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y =
      chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y +
        chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def, chartLinearizedDeTurckVFPrincipal_def,
    chartLinearizedDeTurckVFPrincipal_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartLinearizedChristoffelPrincipal_add]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartLinearizedDeTurckVFPrincipal_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y =
      c • chartLinearizedDeTurckVFPrincipal (I := I) g α h k y := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def, chartLinearizedDeTurckVFPrincipal_def,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartLinearizedChristoffelPrincipal_smul, smul_eq_mul]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_contDiffOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) := by
  classical
  have hrewrite : chartLinearizedDeTurckVFPrincipal (I := I) g α h k =
      fun y : E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y := by
    funext y
    rw [chartLinearizedDeTurckVFPrincipal_def]
  rw [hrewrite]
  refine ContDiffOn.sum (fun a _ => ?_)
  refine ContDiffOn.sum (fun b _ => ?_)
  refine ContDiffOn.mul ?_ ?_
  · exact (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  · exact (chartLinearizedChristoffelPrincipal_contDiffOn (I := I) g α h a b k).mono
      interior_subset

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_differentiableOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) :
    DifferentiableOn ℝ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) :=
  (chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k).differentiableOn
    (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartLinearizedDeTurckVFPrincipal_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k) y := by
  have hcd : ContDiffOn ℝ ∞ (chartLinearizedDeTurckVFPrincipal (I := I) g α h k)
      (interior (extChartAt I α).target) :=
    chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k
  exact (hcd.differentiableOn (by simp)).differentiableAt
    (isOpen_interior.mem_nhds hy)

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/VectorField/Linearization.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/SecondOrder.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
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

section Differentiability

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartGramOnE (I := I) g α i j) y := by
  have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (extChartAt I α).target := chartGramOnE_contDiffOn (I := I) g α i j
  have hcd_int : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hat : ContDiffAt ℝ ∞ (chartGramOnE (I := I) g α i j) y :=
    hcd_int.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y := by
  have hcd : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α a b)
      (extChartAt I α).target := chartInvGramOnE_contDiffOn (I := I) g α a b
  have hcd_int : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α a b)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hat : ContDiffAt ℝ ∞ (chartInvGramOnE (I := I) g α a b) y :=
    hcd_int.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLinearizedDeTurckVFPrincipal_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
  have hcd : ContDiffOn ℝ ∞
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y')
      (interior (extChartAt I α).target) :=
    chartLinearizedDeTurckVFPrincipal_contDiffOn_interior (I := I) g α h k
  have hat : ContDiffAt ℝ ∞
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartLinearizedChristoffelPrincipal_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (a b k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y') y := by
  have hcd : ContDiffOn ℝ ∞
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y')
      (interior (extChartAt I α).target) :=
    (chartLinearizedChristoffelPrincipal_contDiffOn (I := I) g α h a b k).mono
      interior_subset
  have hat : ContDiffAt ℝ ∞
      (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y') y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  exact hat.differentiableAt (by simp)

end Differentiability

def chartDeTurckCorrectionSecondOrderPart (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α k j y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) +
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α i k y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionSecondOrderPart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α k j y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) :=
  rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedDeTurckVFPrincipal
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y +
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y')
              y) := by
  classical
  set Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ :=
    fun a b y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y' with hΓ
  have hΓ_diff : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (Γ a b) y :=
    fun a b => chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g α h a b k hy
  have hG_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y :=
    fun a b => chartInvGramOnE_differentiableAt_interior (I := I) g α a b hy
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ
        (fun y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y') y :=
    fun a b => (hG_diff a b).mul (hΓ_diff a b)
  have hrewrite :
      (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') =
        fun y' => ∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y' * Γ a b y' := by
    funext y'
    rw [chartLinearizedDeTurckVFPrincipal_def]
  rw [hrewrite]
  rw [partialDeriv_sum Finset.univ
        (fun a y' => ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun a _ => DifferentiableAt.fun_sum (fun b _ => hsummand_diff a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_sum Finset.univ
        (fun b y' => chartInvGramOnE (I := I) g α a b y' * Γ a b y')
        (fun b _ => hsummand_diff a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_mul (chartInvGramOnE (I := I) g α a b) (Γ a b)
        (hG_diff a b) (hΓ_diff a b)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionSecondOrderPart_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α
      (0 : ChartMetricPerturbation E) i j y = 0 := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def]
  have hpd : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (0 : ChartMetricPerturbation E) k y') y = 0 := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
        (0 : ChartMetricPerturbation E) k y') = fun _ : E => (0 : ℝ) := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_zero]
    rw [heq, partialDeriv_const]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α k j y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) k y') y) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hpd i k, mul_zero]
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α i k y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
            (0 : ChartMetricPerturbation E) k y') y) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hpd j k, mul_zero]
  rw [hsum1, hsum2, add_zero]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α (h₁ + h₂) i j y =
      chartDeTurckCorrectionSecondOrderPart (I := I) g α h₁ i j y +
        chartDeTurckCorrectionSecondOrderPart (I := I) g α h₂ i j y := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def, chartDeTurckCorrectionSecondOrderPart_def,
    chartDeTurckCorrectionSecondOrderPart_def]
  have hadd : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
          y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (h₁ + h₂) k y') =
        fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y' +
          chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y' := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_add]
    rw [heq, partialDeriv_add (E := E)
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y')
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y')
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h₁ k hy)
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h₂ k hy)]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
            y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hadd i k]; ring
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (h₁ + h₂) k y')
            y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₁ k y') y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h₂ k y') y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hadd j k]; ring
  rw [hsum1, hsum2]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α (c • h) i j y =
      c • chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j y := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def, chartDeTurckCorrectionSecondOrderPart_def,
    smul_eq_mul]
  have hsmul : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y') y =
        c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    intro d k
    have heq : (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α
          (c • h) k y') =
        fun y' => c • chartLinearizedDeTurckVFPrincipal (I := I) g α h k y' := by
      funext y'; rw [chartLinearizedDeTurckVFPrincipal_smul]
    rw [heq, partialDeriv_const_smul (E := E) c
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y')
          (chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g α h k hy),
      smul_eq_mul]
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y')
            y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsmul i k]; ring
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α (c • h) k y')
            y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsmul j k]; ring
  rw [hsum1, hsum2]
  ring

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/SecondOrder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Remainder.lean ======
section

open DifferentialGeometry.Geometry.Curvature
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


def chartDeTurckCorrectionHessBlock (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α k l y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
       DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
       DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionHessBlock_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionHessBlock (I := I) g α h d a b k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y) := rfl


def chartDeTurckCorrectionGramDerivBlock (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
       DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
       DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionGramDerivBlock_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionGramDerivBlock (I := I) g α h d a b k y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y) := rfl

def chartDeTurckCorrectionPrincipalSymbolExpr (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α k j y *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α h i a b k y) +
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α i k y *
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α h j a b k y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionPrincipalSymbolExpr_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α k j y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionHessBlock (I := I) g α h i a b k y) +
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i k y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionHessBlock (I := I) g α h j a b k y) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionPrincipalSymbolExpr_eq_explicit
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α k j y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g α k l y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
                     DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
                     DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y))) +
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i k y *
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g α k l y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
                     DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
                     DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y))) := by
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_def]
  simp only [chartDeTurckCorrectionHessBlock_def]

def chartDeTurckCorrectionFirstOrderRemainder (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α k j y *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlock (I := I) g α h i a b k y))) +
  (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α i k y *
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
          (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlock (I := I) g α h j a b k y)))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckCorrectionFirstOrderRemainder_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α k j y *
            ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                  chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
              (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g α a b y *
                  chartDeTurckCorrectionGramDerivBlock (I := I) g α h i a b k y))) +
      (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i k y *
            ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                  chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
              (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g α a b y *
                  chartDeTurckCorrectionGramDerivBlock (I := I) g α h j a b k y))) := rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartLinearizedDeTurckVFPrincipal_expanded
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k d : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
      ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlock (I := I) g α h d a b k y) +
       (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α h d a b k y)) := by
  classical
  rw [partialDeriv_chartLinearizedDeTurckVFPrincipal (I := I) g α h k d hy]
  rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y +
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y')
              y)) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (fun y' => chartLinearizedChristoffelPrincipal (I := I) g α h a b k y')
              y) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_chartLinearizedChristoffelPrincipal (I := I) g α h a b k d hy,
    chartDeTurckCorrectionGramDerivBlock_def, chartDeTurckCorrectionHessBlock_def]
  rw [show ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y) +
            chartInvGramOnE (I := I) g α k l y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y))) =
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)) +
        ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α k l y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y)) from by
    rw [Finset.sum_add_distrib, mul_add]]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_eq_principalSymbol_add_remainder
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j y =
      chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j y +
        chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h i j y := by
  classical
  rw [chartDeTurckCorrectionSecondOrderPart_def, chartDeTurckCorrectionPrincipalSymbolExpr_def,
    chartDeTurckCorrectionFirstOrderRemainder_def]
  have hexp : ∀ (d k : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y =
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
        ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlock (I := I) g α h d a b k y) +
         (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h d a b k y)) :=
    fun d k => partialDeriv_chartLinearizedDeTurckVFPrincipal_expanded
      (I := I) g α h k d hy
  have hsum1 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h i a b k y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h i a b k y))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hexp i k]
    ring
  have hsum2 : (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g α h k y') y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h j a b k y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h j a b k y))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hexp j k]
    ring
  rw [hsum1, hsum2]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckCorrectionSecondOrderPart_eq_principalSymbol_add_remainder_of_mem_source
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (chartAt H α).source) :
    chartDeTurckCorrectionSecondOrderPart (I := I) g α h i j (extChartAt I α x) =
      chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j (extChartAt I α x) +
        chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h i j (extChartAt I α x) := by
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  have hx_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  exact chartDeTurckCorrectionSecondOrderPart_eq_principalSymbol_add_remainder
    (I := I) g α h i j hx_int

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionFirstOrderRemainder_eq_first_order_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h i j y =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                (((1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
                  ((1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y +
                  (-(1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                (((1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
                  ((1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y +
                  (-(1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)))) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                (((1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
                  ((1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y +
                  (-(1 / 2 : ℝ) * (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                      (chartInvGramOnE (I := I) g α a b) y *
                    chartInvGramOnE (I := I) g α k l y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                (((1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
                  ((1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y +
                  (-(1 / 2 : ℝ) * (chartInvGramOnE (I := I) g α a b y *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α k l) y)) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y)))) := by
  classical
  rw [chartDeTurckCorrectionFirstOrderRemainder_def]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [chartLinearizedChristoffelPrincipal_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [chartDeTurckCorrectionGramDerivBlock_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    congr 1
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [chartLinearizedChristoffelPrincipal_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [chartDeTurckCorrectionGramDerivBlock_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring

section BlockLinearity

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_partialDeriv_zero
    (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((0 : ChartMetricPerturbation E) a b)) y = 0 := by
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((0 : ChartMetricPerturbation E) a b) =
      fun _ : E => (0 : ℝ) := by
    funext y'
    have hconst : ((0 : ChartMetricPerturbation E) a b) = fun _ : E => (0 : ℝ) := rfl
    rw [hconst, partialDeriv_const]
  rw [hinner, partialDeriv_const]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_zero_apply
    (p a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p ((0 : ChartMetricPerturbation E) a b) y = 0 := by
  have hconst : ((0 : ChartMetricPerturbation E) a b) = fun _ : E => (0 : ℝ) := rfl
  rw [hconst, partialDeriv_const]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_partialDeriv_add_apply
    (h₁ h₂ : ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b)) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b)) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b)) y := by
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((h₁ + h₂) a b) =
      fun y' => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b) y' +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b) y' := by
    funext y'
    have heq : ((h₁ + h₂) a b) = fun y'' => h₁ a b y'' + h₂ a b y'' := rfl
    rw [heq, partialDeriv_add (E := E) (h₁ a b) (h₂ a b)
          (h₁.differentiableAt a b y') (h₂.differentiableAt a b y')]
  rw [hinner, partialDeriv_add (E := E)
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₁ a b)) (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h₂ a b))
        (partialDeriv_perturbation_differentiableAt h₁ q a b y)
        (partialDeriv_perturbation_differentiableAt h₂ q a b y)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_add_apply
    (h₁ h₂ : ChartMetricPerturbation E) (p a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p ((h₁ + h₂) a b) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h₁ a b) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h₂ a b) y := by
  have heq : ((h₁ + h₂) a b) = fun y'' => h₁ a b y'' + h₂ a b y'' := rfl
  rw [heq, partialDeriv_add (E := E) (h₁ a b) (h₂ a b)
        (h₁.differentiableAt a b y) (h₂.differentiableAt a b y)]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_partialDeriv_smul_apply
    (c : ℝ) (h : ChartMetricPerturbation E) (p q a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((c • h) a b)) y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b)) y := by
  have hinner : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q ((c • h) a b) =
      fun y' => c • DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b) y' := by
    funext y'
    have heq : ((c • h) a b) = fun y'' => c • h a b y'' := rfl
    rw [heq, partialDeriv_const_smul (E := E) c (h a b) (h.differentiableAt a b y')]
  rw [hinner, partialDeriv_const_smul (E := E) c
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h a b))
        (partialDeriv_perturbation_differentiableAt h q a b y), smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_smul_apply
    (c : ℝ) (h : ChartMetricPerturbation E) (p a b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p ((c • h) a b) y =
      c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h a b) y := by
  have heq : ((c • h) a b) = fun y'' => c • h a b y'' := rfl
  rw [heq, partialDeriv_const_smul (E := E) c (h a b) (h.differentiableAt a b y),
    smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionHessBlock_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionHessBlock (I := I) g α
      (0 : ChartMetricPerturbation E) d a b k y = 0 := by
  classical
  rw [chartDeTurckCorrectionHessBlock_def]
  have hzero : (∑ l : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g α k l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a ((0 : ChartMetricPerturbation E) l b)) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b ((0 : ChartMetricPerturbation E) l a)) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((0 : ChartMetricPerturbation E) a b)) y)) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [partialDeriv_partialDeriv_zero d a l b y,
      partialDeriv_partialDeriv_zero d b l a y,
      partialDeriv_partialDeriv_zero d l a b y]
    ring
  rw [hzero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionHessBlock_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionHessBlock (I := I) g α (h₁ + h₂) d a b k y =
      chartDeTurckCorrectionHessBlock (I := I) g α h₁ d a b k y +
        chartDeTurckCorrectionHessBlock (I := I) g α h₂ d a b k y := by
  classical
  rw [chartDeTurckCorrectionHessBlock_def, chartDeTurckCorrectionHessBlock_def,
    chartDeTurckCorrectionHessBlock_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_partialDeriv_add_apply h₁ h₂ d a l b y,
    partialDeriv_partialDeriv_add_apply h₁ h₂ d b l a y,
    partialDeriv_partialDeriv_add_apply h₁ h₂ d l a b y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionHessBlock_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionHessBlock (I := I) g α (c • h) d a b k y =
      c * chartDeTurckCorrectionHessBlock (I := I) g α h d a b k y := by
  classical
  rw [chartDeTurckCorrectionHessBlock_def, chartDeTurckCorrectionHessBlock_def]
  rw [show (∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a ((c • h) l b)) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b ((c • h) l a)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) a b)) y)) =
      c * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b)) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a)) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b)) y) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [partialDeriv_partialDeriv_smul_apply c h d a l b y,
      partialDeriv_partialDeriv_smul_apply c h d b l a y,
      partialDeriv_partialDeriv_smul_apply c h d l a b y]
    ring]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionGramDerivBlock_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionGramDerivBlock (I := I) g α
      (0 : ChartMetricPerturbation E) d a b k y = 0 := by
  classical
  rw [chartDeTurckCorrectionGramDerivBlock_def]
  have hzero : (∑ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a ((0 : ChartMetricPerturbation E) l b) y +
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b ((0 : ChartMetricPerturbation E) l a) y -
         DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((0 : ChartMetricPerturbation E) a b) y)) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [partialDeriv_zero_apply a l b y, partialDeriv_zero_apply b l a y,
      partialDeriv_zero_apply l a b y]
    ring
  rw [hzero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionGramDerivBlock_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionGramDerivBlock (I := I) g α (h₁ + h₂) d a b k y =
      chartDeTurckCorrectionGramDerivBlock (I := I) g α h₁ d a b k y +
        chartDeTurckCorrectionGramDerivBlock (I := I) g α h₂ d a b k y := by
  classical
  rw [chartDeTurckCorrectionGramDerivBlock_def, chartDeTurckCorrectionGramDerivBlock_def,
    chartDeTurckCorrectionGramDerivBlock_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_add_apply h₁ h₂ a l b y, partialDeriv_add_apply h₁ h₂ b l a y,
    partialDeriv_add_apply h₁ h₂ l a b y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionGramDerivBlock_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (d a b k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionGramDerivBlock (I := I) g α (c • h) d a b k y =
      c * chartDeTurckCorrectionGramDerivBlock (I := I) g α h d a b k y := by
  classical
  rw [chartDeTurckCorrectionGramDerivBlock_def, chartDeTurckCorrectionGramDerivBlock_def]
  rw [show (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a ((c • h) l b) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b ((c • h) l a) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l ((c • h) a b) y)) =
      c * ∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (h l b) y +
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (h l a) y -
           DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h a b) y) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [partialDeriv_smul_apply c h a l b y, partialDeriv_smul_apply c h b l a y,
      partialDeriv_smul_apply c h l a b y]
    ring]
  ring

end BlockLinearity

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionPrincipalSymbolExpr_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α
      (0 : ChartMetricPerturbation E) i j y = 0 := by
  classical
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_def]
  have hzero : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α
              (0 : ChartMetricPerturbation E) d a b k y) = 0 := by
    intro d k
    refine Finset.sum_eq_zero (fun a _ => ?_)
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [chartDeTurckCorrectionHessBlock_zero, mul_zero]
  rw [Finset.sum_eq_zero (fun k _ => by rw [hzero i k, mul_zero]),
    Finset.sum_eq_zero (fun k _ => by rw [hzero j k, mul_zero]), add_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionPrincipalSymbolExpr_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α (h₁ + h₂) i j y =
      chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h₁ i j y +
        chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h₂ i j y := by
  classical
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_def, chartDeTurckCorrectionPrincipalSymbolExpr_def,
    chartDeTurckCorrectionPrincipalSymbolExpr_def]
  have hsplit : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α (h₁ + h₂) d a b k y) =
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₁ d a b k y) +
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₂ d a b k y) := by
    intro d k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartDeTurckCorrectionHessBlock_add]
    ring
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α (h₁ + h₂) i a b k y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₁ i a b k y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₂ i a b k y) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsplit i k, mul_add]]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α (h₁ + h₂) j a b k y) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₁ j a b k y) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h₂ j a b k y) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hsplit j k, mul_add]]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionPrincipalSymbolExpr_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α (c • h) i j y =
      c • chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j y := by
  classical
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_def, chartDeTurckCorrectionPrincipalSymbolExpr_def,
    smul_eq_mul]
  have hscale : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α (c • h) d a b k y) =
        c * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionHessBlock (I := I) g α h d a b k y := by
    intro d k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartDeTurckCorrectionHessBlock_smul]
    ring
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α (c • h) i a b k y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h i a b k y from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hscale i k]; ring]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α (c • h) j a b k y) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionHessBlock (I := I) g α h j a b k y from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hscale j k]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartDeTurckCorrectionFirstOrderRemainder_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionFirstOrderRemainder (I := I) g α
      (0 : ChartMetricPerturbation E) i j y = 0 := by
  classical
  rw [chartDeTurckCorrectionFirstOrderRemainder_def]
  have hbranchA : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α
              (0 : ChartMetricPerturbation E) a b k y) = 0 := by
    intro d k
    refine Finset.sum_eq_zero (fun a _ => ?_)
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [chartLinearizedChristoffelPrincipal_zero, mul_zero]
  have hbranchB : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlock (I := I) g α
              (0 : ChartMetricPerturbation E) d a b k y) = 0 := by
    intro d k
    refine Finset.sum_eq_zero (fun a _ => ?_)
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [chartDeTurckCorrectionGramDerivBlock_zero, mul_zero]
  rw [Finset.sum_eq_zero (fun k _ => by rw [hbranchA i k, hbranchB i k]; ring),
    Finset.sum_eq_zero (fun k _ => by rw [hbranchA j k, hbranchB j k]; ring), add_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionFirstOrderRemainder_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (h₁ h₂ : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionFirstOrderRemainder (I := I) g α (h₁ + h₂) i j y =
      chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h₁ i j y +
        chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h₂ i j y := by
  classical
  rw [chartDeTurckCorrectionFirstOrderRemainder_def, chartDeTurckCorrectionFirstOrderRemainder_def,
    chartDeTurckCorrectionFirstOrderRemainder_def]
  have hA : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) a b k y) =
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipal (I := I) g α h₁ a b k y) +
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
              chartLinearizedChristoffelPrincipal (I := I) g α h₂ a b k y) := by
    intro d k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartLinearizedChristoffelPrincipal_add]
    ring
  have hB : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlock (I := I) g α (h₁ + h₂) d a b k y) =
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlock (I := I) g α h₁ d a b k y) +
        (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g α a b y *
              chartDeTurckCorrectionGramDerivBlock (I := I) g α h₂ d a b k y) := by
    intro d k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartDeTurckCorrectionGramDerivBlock_add]
    ring
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α (h₁ + h₂) i a b k y))) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h₁ a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h₁ i a b k y))) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h₂ a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h₂ i a b k y))) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hA i k, hB i k]; ring]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α (h₁ + h₂) a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α (h₁ + h₂) j a b k y))) =
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h₁ a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h₁ j a b k y))) +
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h₂ a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h₂ j a b k y))) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hA j k, hB j k]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionFirstOrderRemainder_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionFirstOrderRemainder (I := I) g α (c • h) i j y =
      c • chartDeTurckCorrectionFirstOrderRemainder (I := I) g α h i j y := by
  classical
  rw [chartDeTurckCorrectionFirstOrderRemainder_def, chartDeTurckCorrectionFirstOrderRemainder_def,
    smul_eq_mul]
  have hA : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α (c • h) a b k y) =
        c * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α a b) y *
            chartLinearizedChristoffelPrincipal (I := I) g α h a b k y := by
    intro d k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartLinearizedChristoffelPrincipal_smul, smul_eq_mul]
    ring
  have hB : ∀ (d k : Fin (Module.finrank ℝ E)),
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlock (I := I) g α (c • h) d a b k y) =
        c * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g α a b y *
            chartDeTurckCorrectionGramDerivBlock (I := I) g α h d a b k y := by
    intro d k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [chartDeTurckCorrectionGramDerivBlock_smul]
    ring
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α (c • h) a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α (c • h) i a b k y))) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α k j y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h i a b k y)) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hA i k, hB i k]; ring]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α (c • h) a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α (c • h) j a b k y))) =
      c * ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g α i k y *
          ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartInvGramOnE (I := I) g α a b) y *
                chartLinearizedChristoffelPrincipal (I := I) g α h a b k y) +
            (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g α a b y *
                chartDeTurckCorrectionGramDerivBlock (I := I) g α h j a b k y)) from by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hA j k, hB j k]; ring]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckCorrectionPrincipalSymbolExpr_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h i j y =
      chartDeTurckCorrectionPrincipalSymbolExpr (I := I) g α h j i y := by
  classical
  rw [chartDeTurckCorrectionPrincipalSymbolExpr_def, chartDeTurckCorrectionPrincipalSymbolExpr_def]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartGramOnE_symm (I := I) g α i k y]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartGramOnE_symm (I := I) g α k j y]

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/PrincipalSymbol/Remainder.lean ======
