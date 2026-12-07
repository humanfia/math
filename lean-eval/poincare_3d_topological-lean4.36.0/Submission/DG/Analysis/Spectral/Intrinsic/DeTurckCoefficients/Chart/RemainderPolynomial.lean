-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/LieDerivative/ChartFrame.lean, DifferentialGeometry/Geometry/Metric/DeTurck/Coordinates/Formula.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/LieCorrection/MatrixChartIdentification.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/LieDerivativeStructuralDifference.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/RemainderPolynomial.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.LieDerivative.Cartan
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Geometry.Metric.DeTurck.Coordinates.Components
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartLeviCivitaParallelExtend
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.SummandLipschitz
import Submission.DG.Geometry.Metric.LieDerivative.Basic
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciStructuralDifference
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/LieDerivative/ChartFrame.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open Bundle Manifold Set
open scoped Manifold Topology ContDiff


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartCoeffOnE_alpha_eq_basis_comp_pullback_eventuallyEq
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i : Fin (Module.finrank ℝ E)) :
    (chartCoeffOnE (I := I) α W i) =ᶠ[nhds (extChartAt I α x)]
      ((((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap : E →L[ℝ] ℝ) ∘
        chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x) ∘
        (extChartAt I α).symm) := by
  classical
  have hint : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
  refine Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨interior ((extChartAt I α).target : Set E),
      isOpen_interior.mem_nhds hint, ?_⟩
  intro y hy_int
  have hy_target : y ∈ (extChartAt I α).target := interior_subset hy_int
  have hy_base : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy_target
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsource
  change chartCoeffOnE (I := I) α W i y =
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
      (chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x)
        ((extChartAt I α).symm y))
  change (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      ((trivializationAt E (TangentSpace I) α)
        ⟨((extChartAt I α).symm y), W ((extChartAt I α).symm y)⟩).2 i = _
  rw [← chartE_section_repr_eq_trivialization_snd (I := I) α
        (W : ∀ x : M, TangentSpace I x) hy_base]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma differentiableAt_chartE_pullback_W_alpha
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    DifferentiableAt ℝ
      (chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x) ∘
        (extChartAt I α).symm) (extChartAt I α x) := by
  classical
  have hW_at : MDiffAt (T% fun y => W y) x := W.mdifferentiableAt
  exact differentiableAt_chartE_pullback_of_MDiff (I := I) α hx hW_at

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma chart_christoffel_expansion_nabla_W_alpha_chartBasis
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (trivToE (I := I) α x
          ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)))) k =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x)
      + (∑ l : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α j l k (extChartAt I α x) *
            chartCoeff (I := I) α W l x) := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hW_at : MDiffAt (T% fun y => W y) x := W.mdifferentiableAt
  set v : TangentSpace I x := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x with hv_def
  have h_trivToE_v : trivToE (I := I) α x v = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
    rw [hv_def]
    have heq : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x =
        trivFromE (I := I) α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := rfl
    rw [heq, trivToE_trivFromE (I := I) α hx_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)]
  have hLC_apply :
      (LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x v =
        chartLeviCivita (I := I) g α (W : ∀ x : M, TangentSpace I x) x v :=
    LeviCivita_chart_apply (I := I) g α hx hW_at v
  rw [hLC_apply]
  rw [chartLeviCivita_apply (I := I) g α (W : ∀ x : M, TangentSpace I x) hx v]
  rw [show trivToE (I := I) α x (trivFromE (I := I) α x
        (fderiv ℝ (chartESectionRepr (I := I) α
            (W : ∀ x : M, TangentSpace I x) ∘ (extChartAt I α).symm)
            (extChartAt I α x) (trivToE (I := I) α x v) +
          christoffelCorrection (I := I) g α x
            (chartESectionRepr (I := I) α
              (W : ∀ x : M, TangentSpace I x) x) v)) =
        fderiv ℝ (chartESectionRepr (I := I) α
            (W : ∀ x : M, TangentSpace I x) ∘ (extChartAt I α).symm)
            (extChartAt I α x) (trivToE (I := I) α x v) +
          christoffelCorrection (I := I) g α x
            (chartESectionRepr (I := I) α
              (W : ∀ x : M, TangentSpace I x) x) v from
      trivToE_trivFromE (I := I) α hx_base _]
  rw [map_add, Finsupp.add_apply]
  congr 1
  · rw [h_trivToE_v]
    rw [show ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (fderiv ℝ (chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x) ∘
            (extChartAt I α).symm) (extChartAt I α x) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))) k =
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord k).toContinuousLinearMap)
          (fderiv ℝ (chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x) ∘
            (extChartAt I α).symm) (extChartAt I α x) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) from by
      rw [← Module.Basis.coord_apply]; rfl]
    rw [← ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.fderiv (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord k).toContinuousLinearMap)]
    rw [← fderiv_comp (x := extChartAt I α x)
          (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord k).toContinuousLinearMap).differentiableAt
          (differentiableAt_chartE_pullback_W_alpha (I := I) W α hx)]
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hev := chartCoeffOnE_alpha_eq_basis_comp_pullback_eventuallyEq (I := I) W α hx k
    rw [hev.fderiv_eq]
  · rw [christoffelCorrection_apply (I := I) g α x
          (chartESectionRepr (I := I) α (W : ∀ x : M, TangentSpace I x) x) v]
    rw [h_trivToE_v]
    rw [show ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (∑ i' : Fin (Module.finrank ℝ E),
            ∑ j' : Fin (Module.finrank ℝ E),
              ∑ k' : Fin (Module.finrank ℝ E),
                (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                      (chartESectionRepr (I := I) α
                        (W : ∀ x : M, TangentSpace I x) x)) j' *
                    chartChristoffel (I := I) g α i' j' k' (extChartAt I α x)) •
                  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k')) k =
        ∑ i' : Fin (Module.finrank ℝ E),
          ∑ j' : Fin (Module.finrank ℝ E),
            ∑ k' : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                    (chartESectionRepr (I := I) α
                      (W : ∀ x : M, TangentSpace I x) x)) j' *
                  chartChristoffel (I := I) g α i' j' k' (extChartAt I α x)) *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k')) k from by
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]]
    have hrepr_basis : ∀ (r s : Fin (Module.finrank ℝ E)),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r)) s =
          if r = s then (1 : ℝ) else 0 := by
      intro r s
      rw [Module.Basis.repr_self]
      by_cases h : r = s
      · subst h; simp
      · simp [h]
    have hkc : ∀ (i' j' : Fin (Module.finrank ℝ E)),
        (∑ k' : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                  (chartESectionRepr (I := I) α
                    (W : ∀ x : M, TangentSpace I x) x)) j' *
                chartChristoffel (I := I) g α i' j' k' (extChartAt I α x)) *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k')) k) =
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
          chartChristoffel (I := I) g α i' j' k (extChartAt I α x) *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (chartESectionRepr (I := I) α
              (W : ∀ x : M, TangentSpace I x) x)) j' := by
      intro i' j'
      rw [Finset.sum_eq_single k
        (fun k' _ hne => by
          rw [hrepr_basis k' k, ite_eq_right hne]; ring)
        (fun hm => (hm (Finset.mem_univ k)).elim)]
      rw [hrepr_basis k k, ite_eq_left rfl]
      ring
    rw [show
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ∑ k' : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                  (chartESectionRepr (I := I) α
                    (W : ∀ x : M, TangentSpace I x) x)) j' *
                chartChristoffel (I := I) g α i' j' k' (extChartAt I α x)) *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k')) k =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
            chartChristoffel (I := I) g α i' j' k (extChartAt I α x) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (chartESectionRepr (I := I) α
                (W : ∀ x : M, TangentSpace I x) x)) j'
      from Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => hkc i' j'))]
    rw [show
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' *
            chartChristoffel (I := I) g α i' j' k (extChartAt I α x) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (chartESectionRepr (I := I) α
                (W : ∀ x : M, TangentSpace I x) x)) j' =
      ∑ j' : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α j j' k (extChartAt I α x) *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (chartESectionRepr (I := I) α
                (W : ∀ x : M, TangentSpace I x) x)) j' from by
      rw [Finset.sum_eq_single j
        (fun i' _ hne => by
          refine Finset.sum_eq_zero (fun j' _ => ?_)
          have : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) i' = 0 := by
            rw [hrepr_basis j i', ite_eq_right (fun h => hne h.symm)]
          rw [this]; ring)
        (fun hm => (hm (Finset.mem_univ j)).elim)]
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      have hjj : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) j = 1 := by
        rw [hrepr_basis j j, ite_eq_left rfl]
      rw [hjj]; ring]
    have hrepr_chartCoeff : ∀ (j' : Fin (Module.finrank ℝ E)),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (chartESectionRepr (I := I) α
            (W : ∀ x : M, TangentSpace I x) x)) j' =
        chartCoeff (I := I) α W j' x := by
      intro j'
      rw [chartE_section_repr_eq_trivialization_snd (I := I) α
            (W : ∀ x : M, TangentSpace I x) hx_base]
      rfl
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    rw [hrepr_chartCoeff j']

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma metric_compat_coord_identity_alpha
    (g : SmoothRiemannianMetric I M)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) (extChartAt I α x) =
      (∑ l : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α k i l (extChartAt I α x) *
            chartGramOnE (I := I) g α l j (extChartAt I α x))
      + (∑ l : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g α k j l (extChartAt I α x) *
            chartGramOnE (I := I) g α l i (extChartAt I α x)) := by
  have hint : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
  exact
    partialDeriv_chartGramOnE_eq_chartChristoffel_sum (I := I) g α i j k hint

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLieDerivMetricMatrix_alpha_algebraic
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) :
    chartLieDerivMetricMatrix (I := I) g W α i j x =
      (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
            ((∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k)
                    (extChartAt I α x) *
                    (if l = k then (1 : ℝ) else 0))
              + (∑ l : Fin (Module.finrank ℝ E),
                  chartChristoffel (I := I) g α i l k (extChartAt I α x) *
                    chartCoeff (I := I) α W l x)))
      + (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
            ((∑ l : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k)
                    (extChartAt I α x) *
                    (if l = k then (1 : ℝ) else 0))
              + (∑ l : Fin (Module.finrank ℝ E),
                  chartChristoffel (I := I) g α j l k (extChartAt I α x) *
                    chartCoeff (I := I) α W l x))) := by
  classical
  have hx_source : x ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  rw [chartLieDerivMetricMatrix_def (I := I) g W α i j x]
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α a b (extChartAt I α x) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x a b := by
    intro a b
    unfold chartGramOnE
    rw [(extChartAt I α).left_inv hx_source]
  have hmc : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) (extChartAt I α x) =
        (∑ l, chartChristoffel (I := I) g α k i l (extChartAt I α x) *
            chartGramOnE (I := I) g α l j (extChartAt I α x))
        + (∑ l, chartChristoffel (I := I) g α k j l (extChartAt I α x) *
            chartGramOnE (I := I) g α l i (extChartAt I α x)) := fun k =>
    metric_compat_coord_identity_alpha (I := I) g α hx i j k
  have hcoll1 : ∀ k : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k) (extChartAt I α x) *
          (if l = k then (1 : ℝ) else 0)) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k) (extChartAt I α x) := by
    intro k
    rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl]; ring)
      (fun hm => (hm (Finset.mem_univ k)).elim)]
    simp
  have hcoll2 : ∀ k : Fin (Module.finrank ℝ E),
      (∑ l : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x) *
          (if l = k then (1 : ℝ) else 0)) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x) := by
    intro k
    rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl]; ring)
      (fun hm => (hm (Finset.mem_univ k)).elim)]
    simp
  conv_rhs =>
    rw [show
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
          ((∑ l, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k)
              (extChartAt I α x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, chartChristoffel (I := I) g α i l k (extChartAt I α x) *
                  chartCoeff (I := I) α W l x))) =
        (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k) (extChartAt I α x))
        + (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
          (∑ l, chartChristoffel (I := I) g α i l k (extChartAt I α x) *
              chartCoeff (I := I) α W l x))
      from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcoll1 k, mul_add]]
    rw [show
      (∑ k : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
          ((∑ l, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k)
              (extChartAt I α x) * (if l = k then (1 : ℝ) else 0))
            + (∑ l, chartChristoffel (I := I) g α j l k (extChartAt I α x) *
                  chartCoeff (I := I) α W l x))) =
        (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x))
        + (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
          (∑ l, chartChristoffel (I := I) g α j l k (extChartAt I α x) *
              chartCoeff (I := I) α W l x))
      from by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hcoll2 k, mul_add]]
  rw [show
    (∑ k : Fin (Module.finrank ℝ E),
      chartCoeff (I := I) α W k x *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g α i j) (extChartAt I α x))
    = (∑ k, chartCoeff (I := I) α W k x *
      (∑ l, chartChristoffel (I := I) g α k i l (extChartAt I α x) *
          chartGramOnE (I := I) g α l j (extChartAt I α x)))
      + (∑ k, chartCoeff (I := I) α W k x *
      (∑ l, chartChristoffel (I := I) g α k j l (extChartAt I α x) *
          chartGramOnE (I := I) g α l i (extChartAt I α x))) from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hmc k, mul_add]]
  have hreshape_H1 :
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) α W k x *
          (∑ l, chartChristoffel (I := I) g α k i l (extChartAt I α x) *
              chartGramOnE (I := I) g α l j (extChartAt I α x))) =
      (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
        (∑ l, chartChristoffel (I := I) g α i l k (extChartAt I α x) *
            chartCoeff (I := I) α W l x)) := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) α W k x *
            (∑ l, chartChristoffel (I := I) g α k i l (extChartAt I α x) *
                chartGramOnE (I := I) g α l j (extChartAt I α x))) =
        ∑ k, ∑ l,
          chartCoeff (I := I) α W k x *
            chartChristoffel (I := I) g α k i l (extChartAt I α x) *
            chartGramOnE (I := I) g α l j (extChartAt I α x) from
      Finset.sum_congr rfl (fun k _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hgram l j]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) α W k x *
            chartChristoffel (I := I) g α k i l (extChartAt I α x) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x l j) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x l j *
          ∑ k, chartChristoffel (I := I) g α i k l (extChartAt I α x) *
            chartCoeff (I := I) α W k x from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [chartChristoffel_symm (I := I) g α k i l (extChartAt I α x)]
        ring)]
  have hreshape_H2 :
      (∑ k : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) α W k x *
          (∑ l, chartChristoffel (I := I) g α k j l (extChartAt I α x) *
              chartGramOnE (I := I) g α l i (extChartAt I α x))) =
      (∑ k, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
        (∑ l, chartChristoffel (I := I) g α j l k (extChartAt I α x) *
            chartCoeff (I := I) α W l x)) := by
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) α W k x *
            (∑ l, chartChristoffel (I := I) g α k j l (extChartAt I α x) *
                chartGramOnE (I := I) g α l i (extChartAt I α x))) =
        ∑ k, ∑ l,
          chartCoeff (I := I) α W k x *
            chartChristoffel (I := I) g α k j l (extChartAt I α x) *
            chartGramOnE (I := I) g α l i (extChartAt I α x) from
      Finset.sum_congr rfl (fun k _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hgram l i]
    rw [show DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x l i =
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i l from by
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
      exact g.symm x _ _]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
          chartCoeff (I := I) α W k x *
            chartChristoffel (I := I) g α k j l (extChartAt I α x) *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i l) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i l *
          ∑ k, chartChristoffel (I := I) g α j k l (extChartAt I α x) *
            chartCoeff (I := I) α W k x from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by
        rw [chartChristoffel_symm (I := I) g α k j l (extChartAt I α x)]
        ring)]
  rw [hreshape_H1, hreshape_H2]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartLieDerivMetricMatrix_eq_lieDerivMetric_chartBasis
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ∀ x ∈ chartLeviCivitaGoodSet (I := I) α,
      chartLieDerivMetricMatrix (I := I) g W α i j x =
        lieDerivMetric (I := I) g W x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) := by
  intro x hx
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  have hx_source : x ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  set vα : TangentSpace I x := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x with hvα_def
  set wα : TangentSpace I x := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x with hwα_def
  rw [cartan_formula_for_lie_deriv_metric (I := I) g W x vα wα]
  have hRHS1 :
      g.inner x ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα) wα =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (trivToE (I := I) α x
                ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα))) i' *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x wα)) j' *
            chartGramOnE (I := I) g α i' j' (extChartAt I α x) :=
    g_inner_eq_chart_sum (I := I) g α hx_base hx_source
      ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα) wα
  have hRHS2 :
      g.inner x vα ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα) =
      ∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x vα)) i' *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (trivToE (I := I) α x
                ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα))) j' *
            chartGramOnE (I := I) g α i' j' (extChartAt I α x) :=
    g_inner_eq_chart_sum (I := I) g α hx_base hx_source vα
      ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα)
  rw [hRHS1, hRHS2]
  have h_trivToE_vα : trivToE (I := I) α x vα = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i := by
    rw [hvα_def]
    have heq : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x =
        trivFromE (I := I) α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) := rfl
    rw [heq, trivToE_trivFromE (I := I) α hx_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)]
  have h_trivToE_wα : trivToE (I := I) α x wα = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
    rw [hwα_def]
    have heq : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x =
        trivFromE (I := I) α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := rfl
    rw [heq, trivToE_trivFromE (I := I) α hx_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)]
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α a b (extChartAt I α x) =
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x a b := by
    intro a b
    unfold chartGramOnE
    rw [(extChartAt I α).left_inv hx_source]
  have hrepr_basis : ∀ (r s : Fin (Module.finrank ℝ E)),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) r)) s =
        if r = s then (1 : ℝ) else 0 := by
    intro r s
    rw [Module.Basis.repr_self]
    by_cases h : r = s
    · subst h; simp
    · simp [h]
  rw [show
    (∑ i' : Fin (Module.finrank ℝ E),
      ∑ j' : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (trivToE (I := I) α x
              ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα))) i' *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x wα)) j' *
          chartGramOnE (I := I) g α i' j' (extChartAt I α x)) =
    (∑ i' : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α x
            ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα))) i' *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i' j)
    from by
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      rw [Finset.sum_eq_single j
        (fun j' _ hne => by
          rw [h_trivToE_wα, hrepr_basis j j', ite_eq_right (fun h => hne h.symm)]
          ring)
        (fun hm => (hm (Finset.mem_univ j)).elim)]
      rw [h_trivToE_wα, hrepr_basis j j, ite_eq_left rfl, hgram i' j]
      ring]
  rw [show
    (∑ i' : Fin (Module.finrank ℝ E),
      ∑ j' : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x vα)) i' *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (trivToE (I := I) α x
              ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα))) j' *
          chartGramOnE (I := I) g α i' j' (extChartAt I α x)) =
    (∑ j' : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α x
            ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα))) j' *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j')
    from by
      rw [Finset.sum_eq_single i
        (fun i' _ hne => by
          refine Finset.sum_eq_zero (fun j' _ => ?_)
          rw [h_trivToE_vα, hrepr_basis i i', ite_eq_right (fun h => hne h.symm)]
          ring)
        (fun hm => (hm (Finset.mem_univ i)).elim)]
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      rw [h_trivToE_vα, hrepr_basis i i, ite_eq_left rfl, hgram i j']
      ring]
  have hLC_vα : ∀ (i' : Fin (Module.finrank ℝ E)),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (trivToE (I := I) α x
          ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα))) i' =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W i') (extChartAt I α x)
        + (∑ l : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g α i l i' (extChartAt I α x) *
              chartCoeff (I := I) α W l x) := by
    intro i'
    rw [hvα_def]
    exact chart_christoffel_expansion_nabla_W_alpha_chartBasis (I := I) g W α hx i i'
  have hLC_wα : ∀ (j' : Fin (Module.finrank ℝ E)),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (trivToE (I := I) α x
          ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα))) j' =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W j') (extChartAt I α x)
        + (∑ l : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g α j l j' (extChartAt I α x) *
              chartCoeff (I := I) α W l x) := by
    intro j'
    rw [hwα_def]
    exact chart_christoffel_expansion_nabla_W_alpha_chartBasis (I := I) g W α hx j j'
  rw [show
    (∑ i' : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α x
            ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x vα))) i' *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i' j) =
    (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x k j *
        ((∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k)
              (extChartAt I α x) *
              (if l = k then (1 : ℝ) else 0))
          + (∑ l : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g α i l k (extChartAt I α x) *
                chartCoeff (I := I) α W l x)))
    from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hLC_vα k]
      have hpd_collapse :
          (∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k) (extChartAt I α x) *
              (if l = k then (1 : ℝ) else 0)) =
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartCoeffOnE (I := I) α W k) (extChartAt I α x) := by
        rw [Finset.sum_eq_single k
          (fun l _ hl => by rw [ite_eq_right hl]; ring)
          (fun hm => (hm (Finset.mem_univ k)).elim)]
        simp
      rw [hpd_collapse]
      ring]
  rw [show
    (∑ j' : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (trivToE (I := I) α x
            ((LeviCivita (I := I) g) (W : ∀ x : M, TangentSpace I x) x wα))) j' *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j') =
    (∑ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i k *
        ((∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k)
              (extChartAt I α x) *
              (if l = k then (1 : ℝ) else 0))
          + (∑ l : Fin (Module.finrank ℝ E),
              chartChristoffel (I := I) g α j l k (extChartAt I α x) *
                chartCoeff (I := I) α W l x)))
    from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hLC_wα k]
      have hpd_collapse :
          (∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x) *
              (if l = k then (1 : ℝ) else 0)) =
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartCoeffOnE (I := I) α W k) (extChartAt I α x) := by
        rw [Finset.sum_eq_single k
          (fun l _ hl => by rw [ite_eq_right hl]; ring)
          (fun hm => (hm (Finset.mem_univ k)).elim)]
        simp
      rw [hpd_collapse]
      ring]
  exact chartLieDerivMetricMatrix_alpha_algebraic (I := I) g W α hx i j

end DeTurck
end PDE
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckLinearization/LieDerivative/ChartFrame.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/Coordinates/Formula.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace PDE
namespace DeTurck


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_eq_chartParallelExtend_on_baseSet
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (j : Fin (Module.finrank ℝ E)) :
    ∀ b',
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b' =
        chartParallelExtend (I := I) α b
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b' := by
  intro b'
  unfold chartParallelExtend
  have hcoe : ∀ z, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j z =
      trivFromE (I := I) α z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
    intro z
    unfold DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber trivFromE
    rfl
  have hround : trivToE (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
    rw [hcoe b]
    exact trivToE_trivFromE (I := I) α hb ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
  rw [hround]
  exact hcoe b'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_eventuallyEq_chartParallelExtend
    (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (j : Fin (Module.finrank ℝ E)) :
    (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b') =ᶠ[𝓝 b]
      fun b' : M =>
        chartParallelExtend (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b' := by
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hbase_nhds : (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 b :=
    hopen.mem_nhds hb_base
  refine Filter.eventually_of_mem hbase_nhds ?_
  intro b' hb'
  exact chartBasisVecFiber_eq_chartParallelExtend_on_baseSet (I := I) α hb_base j b'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma chartBasisVecFiber_mdifferentiableAt
    (α : M) (j : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    MDiffAt (T% (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b')) b := by
  classical
  have hcontMDiff_on := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α j
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hcontMDiff_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) α j) b :=
    (hcontMDiff_on b hb).contMDiffAt (hopen.mem_nhds hb)
  exact hcontMDiff_at.mdifferentiableAt (by norm_num)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma LeviCivita_chartBasisVecFiber_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (j : Fin (Module.finrank ℝ E)) (v : TangentSpace I b) :
    (LeviCivita (I := I) g).toFun
        (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b') b v =
      trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) v) := by
  classical
  have _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsection_diff : MDiffAt
      (T% (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b')) b :=
    chartBasisVecFiber_mdifferentiableAt (I := I) α j
      (chartLeviCivitaGoodSet_mem_baseSet (I := I) hb)
  have hparallel_diff : MDiffAt
      (T% (fun b' : M => chartParallelExtend (I := I) α b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b')) b :=
    chartParallelExtend_mdifferentiableAt (I := I) α hb
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b)
  have heq : (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b') =ᶠ[𝓝 b]
      fun b' : M =>
        chartParallelExtend (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b' :=
    chartBasisVecFiber_eventuallyEq_chartParallelExtend (I := I) α hb j
  have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  have hgood_nhds : chartLeviCivitaGoodSet (I := I) α ∈ 𝓝 b :=
    hgood_open.mem_nhds hb
  have hcov_eq :
      (LeviCivita (I := I) g).toFun
          (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b') b =
        (LeviCivita (I := I) g).toFun
          (fun b' : M =>
            chartParallelExtend (I := I) α b (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b') b := by
    have hLC := (LeviCivita (I := I) g).isCovariantDerivativeOnUniv
    exact hLC.congr_of_eventuallyEq hsection_diff hparallel_diff
      (Filter.univ_mem) heq
  rw [show
        (LeviCivita (I := I) g).toFun
            (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b') b v
          = (LeviCivita (I := I) g).toFun
              (fun b' : M =>
                chartParallelExtend (I := I) α b
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) b') b v from by
          rw [hcov_eq]]
  rw [LeviCivita_chart_apply (I := I) g α hb hparallel_diff v]
  have hcompute := chartLeviCivita_chartParallelExtend_symm (I := I) g α hb
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) (fun _ : M => v)
  rw [hcompute]
  congr 1
  have hcancel := christoffelCorrection_symm_cancel (I := I) g α b
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) v
  rw [hcancel]
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have htriv : trivToE (I := I) α b
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
    change trivToE (I := I) α b
        (trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j
    exact trivToE_trivFromE (I := I) α hb_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
  rw [htriv]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_chartBasis_pair_eq
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    connectionDifference (I := I) g g' x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      trivFromE (I := I) α x
        (christoffelCorrection (I := I) g α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) -
      trivFromE (I := I) α x
        (christoffelCorrection (I := I) g' α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) := by
  classical
  have hsection_diff : MDiffAt
      (T% (fun b' : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b')) x :=
    chartBasisVecFiber_mdifferentiableAt (I := I) α j
      (chartLeviCivitaGoodSet_mem_baseSet (I := I) hx)
  rw [connectionDifference_apply (I := I) g g' hsection_diff
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)]
  rw [LeviCivita_chartBasisVecFiber_eq (I := I) g α hx j
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)]
  rw [LeviCivita_chartBasisVecFiber_eq (I := I) g' α hx j
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
lemma coord_christoffelCorrection_chartBasis_pair
    (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k p : Fin (Module.finrank ℝ E)) :
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p)
        (christoffelCorrection (I := I) g α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)) =
      chartChristoffel (I := I) g α k j p (extChartAt I α x) := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [christoffelCorrection_apply (I := I) g α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)]
  have htriv : trivToE (I := I) α x
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    change trivToE (I := I) α x
        (trivFromE (I := I) α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k
    exact trivToE_trivFromE (I := I) α hx_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)
  rw [htriv]
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · rw [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_sum]
      rw [Finset.sum_eq_single p]
      · rw [LinearMap.map_smul, smul_eq_mul]
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ↓reduceIte]
        ring
      · intro k' _ hk'
        rw [LinearMap.map_smul, smul_eq_mul]
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, ite_eq_right hk', mul_zero]
      · intro h
        exact absurd (Finset.mem_univ p) h
    · intro j' _ hj'
      rw [map_sum]
      refine Finset.sum_eq_zero (fun p' _ => ?_)
      rw [LinearMap.map_smul, smul_eq_mul]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right (Ne.symm hj')]
      ring
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k' _ hk'
    rw [map_sum]
    refine Finset.sum_eq_zero (fun j' _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero (fun p' _ => ?_)
    rw [LinearMap.map_smul, smul_eq_mul]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right (Ne.symm hk')]
    ring
  · intro h
    exact absurd (Finset.mem_univ k) h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma tangent_vector_eq_chartBasisVecFiber_sum
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (w : TangentSpace I x) :
    w =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x w)) p •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  classical
  have hround : trivFromE (I := I) α x (trivToE (I := I) α x w) = w :=
    trivFromE_trivToE (I := I) α hx w
  conv_lhs => rw [← hround]
  set u : E := trivToE (I := I) α x w with hu_def
  have hexp : u =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr u) p • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
    exact ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_equivFun u).symm
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [ContinuousLinearMap.map_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma trivFromE_eq_chartBasisVecFiber_sum
    (α : M) (x : M) (y : E) :
    trivFromE (I := I) α x y =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  classical
  have hexp : y =
      ∑ p : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
    exact ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_equivFun y).symm
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [ContinuousLinearMap.map_smul]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_chartBasis_pair_eq_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    connectionDifference (I := I) g g' x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      ∑ p : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
          chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  classical
  rw [connectionDifference_chartBasis_pair_eq (I := I) g g' α hx j k]
  set Cg : E := christoffelCorrection (I := I) g α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) with hCg_def
  set Cg' : E := christoffelCorrection (I := I) g' α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) with hCg'_def
  rw [trivFromE_eq_chartBasisVecFiber_sum (I := I) α x Cg]
  rw [trivFromE_eq_chartBasisVecFiber_sum (I := I) α x Cg']
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← sub_smul]
  congr 1
  have hcoord_g : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Cg) p =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p) Cg := rfl
  have hcoord_g' : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Cg') p =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord p) Cg' := rfl
  rw [hcoord_g, hcoord_g']
  rw [hCg_def, hCg'_def]
  rw [coord_christoffelCorrection_chartBasis_pair (I := I) g α hx j k p]
  rw [coord_christoffelCorrection_chartBasis_pair (I := I) g' α hx j k p]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckChartLocal_eq_chartDeTurckVFComp_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    deTurckChartLocal (I := I) g g' α x =
      ∑ p : Fin (Module.finrank ℝ E),
        DeTurckLinearization.chartDeTurckVFComp (I := I) g g' α p (extChartAt I α x) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [deTurckChartLocal_def]
  have hreplace :
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          connectionDifference (I := I) g g' x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          ∑ p : Fin (Module.finrank ℝ E),
            (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [connectionDifference_chartBasis_pair_eq_sum (I := I) g g' α hx j k]
  rw [hreplace]
  have hpush :
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          ∑ p : Fin (Module.finrank ℝ E),
            (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              chartChristoffel (I := I) g' α k j p (extChartAt I α x)) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ∑ p : Fin (Module.finrank ℝ E),
          (chartInvGramMatrix (I := I) g α x j k *
            (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
              chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [smul_smul]
  rw [hpush]
  have hcomm1 :
      ∀ j : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ p : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x =
        ∑ p : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
    intro j
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun j _ => hcomm1 j)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  have hinner_pull :
      ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (chartInvGramMatrix (I := I) g α x j k *
              (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x =
        ∑ j : Fin (Module.finrank ℝ E),
          (∑ k : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x j k *
                (chartChristoffel (I := I) g α k j p (extChartAt I α x) -
                  chartChristoffel (I := I) g' α k j p (extChartAt I α x))) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_smul]
  rw [hinner_pull]
  rw [← Finset.sum_smul]
  congr 1
  rw [DeTurckLinearization.chartDeTurckVFComp_def]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  have hinv_eq : chartInvGramMatrix (I := I) g α x a b =
      chartInvGramOnE (I := I) g α a b (extChartAt I α x) := by
    rw [chartInvGramOnE_def]
    have hsrc : x ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
    have hinv : (extChartAt I α).symm ((extChartAt I α) x) = x :=
      (extChartAt I α).left_inv hsrc
    rw [hinv]
  rw [hinv_eq]
  congr 1
  rw [chartChristoffel_symm (I := I) g α b a p (extChartAt I α x)]
  rw [chartChristoffel_symm (I := I) g' α b a p (extChartAt I α x)]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_apply_eq_chartDeTurckVFComp_sum
    (g g' : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    (deTurckVF (I := I) g g' :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ p : Fin (Module.finrank ℝ E),
        DeTurckLinearization.chartDeTurckVFComp (I := I) g g' α p (extChartAt I α x) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x := by
  rw [deTurckVF_apply (I := I) g g' x]
  have hxα_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [← deTurckChartLocal_eq_deTurckFun (I := I) g g' α hxα_base]
  exact deTurckChartLocal_eq_chartDeTurckVFComp_sum (I := I) g g' α hx

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_apply_eq_chartDeTurckVFComp_sum_self
    (g g' : SmoothRiemannianMetric I M) (x : M) :
    (deTurckVF (I := I) g g' :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ p : Fin (Module.finrank ℝ E),
        DeTurckLinearization.chartDeTurckVFComp (I := I) g g' x p (extChartAt I x x) •
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x) p := by
  rw [deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g g' x
    (self_mem_chartLeviCivitaGoodSet (I := I) (α := x))]
  exact Finset.sum_congr rfl (fun p _ ↦ congrArg _ (chartBasisVecFiber_self (I := I) x p))

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/Coordinates/Formula.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/LieCorrection/MatrixChartIdentification.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff Matrix BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
lemma chartCoeff_eq_repr_trivToE (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartCoeff (I := I) α X k x =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x (X x))) k := by
  rw [chartCoeff_def]
  congr 1
  rw [trivToE,
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply ℝ,
    (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem hx]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartCoeff_deTurckVF_eq_chartDeTurckVFComp
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartCoeff (I := I) α (deTurckVF (I := I) g g_bg) k x =
      chartDeTurckVFComp (I := I) g g_bg α k (extChartAt I α x) := by
  classical
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  rw [chartCoeff_eq_repr_trivToE (I := I) α (deTurckVF (I := I) g g_bg) k hx_base]
  rw [deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g g_bg α hx]
  rw [map_sum]
  rw [map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hbasis : ∀ p : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x
          (chartDeTurckVFComp (I := I) g g_bg α p (extChartAt I α x) •
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x))) k =
        (if p = k then chartDeTurckVFComp (I := I) g g_bg α p (extChartAt I α x)
          else 0) := by
    intro p
    rw [map_smul]
    have htriv : trivToE (I := I) α x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x) =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
      have : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x =
          trivFromE (I := I) α x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p) := rfl
      rw [this, trivToE_trivFromE (I := I) α hx_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)]
    rw [htriv, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    by_cases hpk : p = k
    · rw [ite_eq_left hpk, ite_eq_left hpk, mul_one]
    · rw [ite_eq_right hpk, ite_eq_right hpk, mul_zero]
  rw [Finset.sum_congr rfl (fun p _ => hbasis p)]
  rw [Finset.sum_ite_eq' Finset.univ k
    (fun p => chartDeTurckVFComp (I := I) g g_bg α p (extChartAt I α x))]
  rw [ite_eq_left (Finset.mem_univ k)]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartCoeffOnE_deTurckVF_eqOn_goodSet_image
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) :
    Set.EqOn (chartCoeffOnE (I := I) α (deTurckVF (I := I) g g_bg) k)
      (chartDeTurckVFComp (I := I) g g_bg α k)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  rintro y ⟨b, hb_good, rfl⟩
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb_good
  rw [chartCoeffOnE, (extChartAt I α).left_inv hb_source]
  exact chartCoeff_deTurckVF_eq_chartDeTurckVFComp (I := I) g g_bg α k hb_good

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem partialDeriv_chartCoeffOnE_deTurckVF_eq
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartCoeffOnE (I := I) α (deTurckVF (I := I) g g_bg) k) (extChartAt I α x) =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) g g_bg α k) (extChartAt I α x) := by
  have hU_open : IsOpen ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_image_isOpen (I := I) α
  have hx_mem : extChartAt I α x ∈
      (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α := ⟨x, hx, rfl⟩
  have heqOn := chartCoeffOnE_deTurckVF_eqOn_goodSet_image (I := I) g g_bg α k
  have heventually :
      chartCoeffOnE (I := I) α (deTurckVF (I := I) g g_bg) k =ᶠ[𝓝 (extChartAt I α x)]
        chartDeTurckVFComp (I := I) g g_bg α k :=
    heqOn.eventuallyEq_of_mem (hU_open.mem_nhds hx_mem)
  rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv, DifferentialGeometry.Tensor.Coordinates.partialDeriv, heventually.fderiv_eq]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartLieDerivMetricMatrix (I := I) g (deTurckVF (I := I) g g_bg) α i j x =
      chartLieDeTurckComp (I := I) g g_bg α i j (extChartAt I α x) := by
  classical
  have hx_source : x ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x a b =
        chartGramOnE (I := I) g α a b (extChartAt I α x) := by
    intro a b
    rw [chartGramOnE, (extChartAt I α).left_inv hx_source]
  rw [chartLieDerivMetricMatrix_def, chartLieDeTurckComp_def]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [chartCoeff_deTurckVF_eq_chartDeTurckVFComp (I := I) g g_bg α k hx]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hgram k j,
      partialDeriv_chartCoeffOnE_deTurckVF_eq (I := I) g g_bg α i k hx]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hgram i k,
      partialDeriv_chartCoeffOnE_deTurckVF_eq (I := I) g g_bg α j k hx]

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/LieCorrection/MatrixChartIdentification.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/LieDerivativeStructuralDifference.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckVFComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckVFComp (I := I) g₁ g_bg α k y -
        chartDeTurckVFComp (I := I) g₂ g_bg α k y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y) *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          chartInvGramOnE (I := I) g₂ α a b y *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g₂ α a b k y)) := by
  classical
  rw [chartDeTurckVFComp_def, chartDeTurckVFComp_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_chartDeTurckVFComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) g₂ g_bg α k) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₁ α a b) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y) *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g₂ α a b) y *
            (chartChristoffel (I := I) g₁ α a b k y -
              chartChristoffel (I := I) g₂ α a b k y) +
          ((chartInvGramOnE (I := I) g₁ α a b y - chartInvGramOnE (I := I) g₂ α a b y) *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y) +
            chartInvGramOnE (I := I) g₂ α a b y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α a b k) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α a b k) y))) := by
  classical
  rw [partialDeriv_chartDeTurckVFComp_eq (I := I) g₁ g_bg α m k hy,
    partialDeriv_chartDeTurckVFComp_eq (I := I) g₂ g_bg α m k hy,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompAdvectionTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g₁ g_bg α k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) g₂ g_bg α k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartDeTurckVFComp (I := I) g₁ g_bg α k y -
              chartDeTurckVFComp (I := I) g₂ g_bg α k y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y +
          chartDeTurckVFComp (I := I) g₂ g_bg α k y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompIDerivTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₂ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartGramOnE (I := I) g₁ α k j y - chartGramOnE (I := I) g₂ α k j y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
          chartGramOnE (I := I) g₂ α k j y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartLieDeTurckCompJDerivTerm_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₁ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
      (∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) g₂ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) =
      ∑ k : Fin (Module.finrank ℝ E),
        ((chartGramOnE (I := I) g₁ α i k y - chartGramOnE (I := I) g₂ α i k y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
          chartGramOnE (I := I) g₂ α i k y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem chartLieDeTurckComp_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartLieDeTurckComp (I := I) g₁ g_bg α i j y -
        chartLieDeTurckComp (I := I) g₂ g_bg α i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          ((chartDeTurckVFComp (I := I) g₁ g_bg α k y -
                chartDeTurckVFComp (I := I) g₂ g_bg α k y) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y +
            chartDeTurckVFComp (I := I) g₂ g_bg α k y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y))) +
        (∑ k : Fin (Module.finrank ℝ E),
            ((chartGramOnE (I := I) g₁ α k j y - chartGramOnE (I := I) g₂ α k j y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
              chartGramOnE (I := I) g₂ α k j y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) +
          (∑ k : Fin (Module.finrank ℝ E),
            ((chartGramOnE (I := I) g₁ α i k y - chartGramOnE (I := I) g₂ α i k y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y +
              chartGramOnE (I := I) g₂ α i k y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) := by
  classical
  rw [chartLieDeTurckComp_def, chartLieDeTurckComp_def]
  rw [show ((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) +
            (∑ k, chartGramOnE (I := I) g₁ α k j y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) +
            (∑ k, chartGramOnE (I := I) g₁ α i k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y)) -
          ((∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y) +
            (∑ k, chartGramOnE (I := I) g₂ α k j y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y) +
            (∑ k, chartGramOnE (I := I) g₂ α i k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) =
        ((∑ k, chartDeTurckVFComp (I := I) g₁ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₁ α i j) y) -
            (∑ k, chartDeTurckVFComp (I := I) g₂ g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₂ α i j) y)) +
          (((∑ k, chartGramOnE (I := I) g₁ α k j y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
              (∑ k, chartGramOnE (I := I) g₂ α k j y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α k) y)) +
            ((∑ k, chartGramOnE (I := I) g₁ α i k y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₁ g_bg α k) y) -
              (∑ k, chartGramOnE (I := I) g₂ α i k y *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartDeTurckVFComp (I := I) g₂ g_bg α k) y))) from by
        ring]
  rw [chartLieDeTurckCompAdvectionTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y,
    chartLieDeTurckCompIDerivTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y,
    chartLieDeTurckCompJDerivTerm_sub_eq (I := I) g₁ g₂ g_bg α i j y]
  ring

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/LieDerivativeStructuralDifference.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/RemainderPolynomial.lean ======
section

open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Set Matrix
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Spectral
namespace DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

def chartDeTurckRicciRHS (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  -2 * chartRicciTensor (I := I) g α i k y +
    chartLieDeTurckComp (I := I) g g_bg α i k y

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless] in
theorem chartDeTurckRicciRHS_def (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g g_bg α i k y =
      -2 * chartRicciTensor (I := I) g α i k y +
        chartLieDeTurckComp (I := I) g g_bg α i k y := rfl

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet (I := I) α) :
    DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
      chartDeTurckRicciRHS (I := I) g g_bg α i k (extChartAt I α x) := by
  classical
  rw [DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS_apply]
  rw [DifferentialGeometry.Geometry.Connection.ricciTensor_chartBasisVec_alpha_eq
      (I := I) g α i k hx]
  rw [← DifferentialGeometry.PDE.DeTurck.chartLieDerivMetricMatrix_eq_lieDerivMetric_chartBasis
      (I := I) g (DifferentialGeometry.PDE.DeTurck.deTurckVF (I := I) g g_bg) α i k x hx]
  rw [chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp (I := I) g g_bg α i k hx]
  rw [chartDeTurckRicciRHS_def]

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckRicciRHS_sub_eq
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g₁ g_bg α i k y -
        chartDeTurckRicciRHS (I := I) g₂ g_bg α i k y =
      -2 *
          ((∑ j : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₁ α i k j) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) g₂ α i k j) y) -
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₁ α i j j) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) g₂ α i j j) y))) +
            (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
              (((chartChristoffel (I := I) g₁ α j m j y -
                      chartChristoffel (I := I) g₂ α j m j y) *
                    chartChristoffel (I := I) g₁ α i k m y +
                  chartChristoffel (I := I) g₂ α j m j y *
                    (chartChristoffel (I := I) g₁ α i k m y -
                      chartChristoffel (I := I) g₂ α i k m y)) -
                ((chartChristoffel (I := I) g₁ α k m j y -
                      chartChristoffel (I := I) g₂ α k m j y) *
                    chartChristoffel (I := I) g₁ α i j m y +
                  chartChristoffel (I := I) g₂ α k m j y *
                    (chartChristoffel (I := I) g₁ α i j m y -
                      chartChristoffel (I := I) g₂ α i j m y))))) +
        ((∑ kk : Fin (Module.finrank ℝ E),
            ((chartDeTurckVFComp (I := I) g₁ g_bg α kk y -
                  chartDeTurckVFComp (I := I) g₂ g_bg α kk y) *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y +
              chartDeTurckVFComp (I := I) g₂ g_bg α kk y *
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y -
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₂ α i k) y))) +
          (∑ kk : Fin (Module.finrank ℝ E),
              ((chartGramOnE (I := I) g₁ α kk k y - chartGramOnE (I := I) g₂ α kk k y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                chartGramOnE (I := I) g₂ α kk k y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y))) +
            (∑ kk : Fin (Module.finrank ℝ E),
              ((chartGramOnE (I := I) g₁ α i kk y - chartGramOnE (I := I) g₂ α i kk y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                chartGramOnE (I := I) g₂ α i kk y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y)))) := by
  classical
  rw [chartDeTurckRicciRHS_def, chartDeTurckRicciRHS_def]
  rw [show -2 * chartRicciTensor (I := I) g₁ α i k y +
            chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
          (-2 * chartRicciTensor (I := I) g₂ α i k y +
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) =
        -2 * (chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y) +
          (chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) from by ring]
  rw [chartRicciTensor_sub_eq_christoffelDiff (I := I) g₁ g₂ α i k y,
    chartLieDeTurckComp_sub_eq (I := I) g₁ g₂ g_bg α i k y]

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckRicciRHS_sub_eq_principalSymbol_add_lowerOrder
    (g₁ g₂ g_bg : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckRicciRHS (I := I) g₁ g_bg α i k y -
        chartDeTurckRicciRHS (I := I) g₂ g_bg α i k y =
      -2 * ricciDiffPrincipalSymbol (I := I) g₁ g₂ α i k y +
        (-2 *
            (chartRicciDiffFirstOrderRemainder (I := I) g₁ g₂ α i k y +
              (chartRicciFirstOrderTerm (I := I) g₁ α i k y -
                chartRicciFirstOrderTerm (I := I) g₂ α i k y)) +
          ((∑ kk : Fin (Module.finrank ℝ E),
              ((chartDeTurckVFComp (I := I) g₁ g_bg α kk y -
                    chartDeTurckVFComp (I := I) g₂ g_bg α kk y) *
                  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y +
                chartDeTurckVFComp (I := I) g₂ g_bg α kk y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₁ α i k) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) kk (chartGramOnE (I := I) g₂ α i k) y))) +
            (∑ kk : Fin (Module.finrank ℝ E),
                ((chartGramOnE (I := I) g₁ α kk k y - chartGramOnE (I := I) g₂ α kk k y) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                  chartGramOnE (I := I) g₂ α kk k y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartDeTurckVFComp (I := I) g₂ g_bg α kk) y))) +
              (∑ kk : Fin (Module.finrank ℝ E),
                ((chartGramOnE (I := I) g₁ α i kk y - chartGramOnE (I := I) g₂ α i kk y) *
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y +
                  chartGramOnE (I := I) g₂ α i kk y *
                    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₁ g_bg α kk) y -
                      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartDeTurckVFComp (I := I) g₂ g_bg α kk)
                        y))))) := by
  classical
  rw [chartDeTurckRicciRHS_def, chartDeTurckRicciRHS_def]
  rw [show -2 * chartRicciTensor (I := I) g₁ α i k y +
            chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
          (-2 * chartRicciTensor (I := I) g₂ α i k y +
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) =
        -2 * (chartRicciTensor (I := I) g₁ α i k y - chartRicciTensor (I := I) g₂ α i k y) +
          (chartLieDeTurckComp (I := I) g₁ g_bg α i k y -
            chartLieDeTurckComp (I := I) g₂ g_bg α i k y) from by ring]
  rw [chartRicciTensor_sub_eq_principalSymbol_add_lowerOrder (I := I) g₁ g₂ α i k y,
    chartLieDeTurckComp_sub_eq (I := I) g₁ g₂ g_bg α i k y]
  ring

end InnerProductSpaceModel

end DeTurckCoefficients
end Spectral
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/DeTurckCoefficients/Chart/RemainderPolynomial.lean ======
