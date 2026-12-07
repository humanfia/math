-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/DeTurck/Trace.lean, DifferentialGeometry/Geometry/Metric/DeTurck/Smoothness.lean, DifferentialGeometry/Geometry/Metric/DeTurck/VectorField.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Basic
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/Trace.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set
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

def deTurckChartLocal (g g' : SmoothRiemannianMetric I M) (α : M) (x : M) :
    TangentSpace I x :=
  ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
    chartInvGramMatrix (I := I) g α x j k •
      connectionDifference (I := I) g g' x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
lemma deTurckChartLocal_def (g g' : SmoothRiemannianMetric I M) (α : M) (x : M) :
    deTurckChartLocal (I := I) g g' α x =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x j k •
          connectionDifference (I := I) g g' x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma clm_bilinear_expand_two_sums_vector
    {x : M}
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    {n : ℕ} (a b : Fin n → ℝ) (u w : Fin n → TangentSpace I x) :
    B (∑ p : Fin n, a p • u p) (∑ q : Fin n, b q • w q) =
      ∑ p : Fin n, ∑ q : Fin n, (a p * b q) • B (u p) (w q) := by
  classical
  have houter : B (∑ p : Fin n, a p • u p) = ∑ p : Fin n, a p • B (u p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [map_smul]
  rw [houter, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [smul_apply]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [map_smul, smul_smul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma clm_bilinear_expand_two_sums_scalar
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (a b : Fin n → ℝ) (u w : Fin n → TangentSpace I x) :
    g.inner x (∑ p : Fin n, a p • u p) (∑ q : Fin n, b q • w q) =
      ∑ p : Fin n, ∑ q : Fin n, (a p * b q) * g.inner x (u p) (w q) := by
  classical
  have houter : g.inner x (∑ p : Fin n, a p • u p) =
      ∑ p : Fin n, a p • g.inner x (u p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [map_smul]
  rw [houter, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [smul_apply, smul_eq_mul]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [map_smul, smul_eq_mul]
  ring

private def deTurckCobMatrix (α : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i k =>
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
      ((DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x)) k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartBasisVecFiber_eq_sum_model (α : M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x) =
      ∑ k : Fin (Module.finrank ℝ E),
        deTurckCobMatrix (I := I) α x i k •
          DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k := by
  classical
  unfold deTurckCobMatrix
  simp only [Matrix.of_apply]
  exact ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).sum_repr
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x)).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma deTurckCobMatrix_eq_toMatrix_transpose (α : M) (x : M) :
    deTurckCobMatrix (I := I) α x =
      ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).toMatrix
        (fun i : Fin (Module.finrank ℝ E) =>
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))ᵀ := by
  classical
  unfold deTurckCobMatrix
  ext i k
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma deTurckCobMatrix_isUnit (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    IsUnit (deTurckCobMatrix (I := I) α x) := by
  classical
  rw [deTurckCobMatrix_eq_toMatrix_transpose]
  set chartBasis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hx with hCB_def
  have hfam_eq : (fun i : Fin (Module.finrank ℝ E) =>
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
      = (chartBasis : Fin (Module.finrank ℝ E) → TangentSpace I x) := by
    funext i
    rw [hCB_def]
    exact (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hx i).symm
  rw [hfam_eq]
  have hbase_unit : IsUnit ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).toMatrix
      (chartBasis : Fin (Module.finrank ℝ E) → TangentSpace I x)) :=
    ⟨⟨_, chartBasis.toMatrix (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x),
        Module.Basis.toMatrix_mul_toMatrix_flip _ _,
        Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩, rfl⟩
  rw [Matrix.isUnit_iff_isUnit_det] at hbase_unit ⊢
  rwa [Matrix.det_transpose]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartGramMatrix_self_eq_model (g : SmoothRiemannianMetric I M) (x : M)
    (k l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k l =
      g.inner x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l) := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, chartBasisVecFiber_self (I := I) x k,
    chartBasisVecFiber_self (I := I) x l]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartGramMatrix_eq_cob_conj (g : SmoothRiemannianMetric I M)
    (α : M) (x : M) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x =
      deTurckCobMatrix (I := I) α x *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x *
        (deTurckCobMatrix (I := I) α x)ᵀ := by
  classical
  set P := deTurckCobMatrix (I := I) α x with hP_def
  ext i j
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  have hbilinear :
      g.inner x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
        = ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            (P i k * P j l) *
              g.inner x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
                (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l) := by
    rw [chartBasisVecFiber_eq_sum_model (I := I) α x i,
        chartBasisVecFiber_eq_sum_model (I := I) α x j]
    exact clm_bilinear_expand_two_sums_scalar (n := Module.finrank ℝ E) g x
      (fun k => P i k) (fun l => P j l)
      (fun k => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
      (fun l => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)
  rw [hbilinear]
  rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.transpose_apply, chartGramMatrix_self_eq_model (I := I) g x k l]
  ring

private def deTurckModelTrace (g g' : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x :=
  ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x)⁻¹ p q •
      connectionDifference (I := I) g g' x
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x p)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x q)

private lemma transpose_mul_conj_inv_mul
    {n : ℕ} (P Gx : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P) :
    Pᵀ * (P * Gx * Pᵀ)⁻¹ * P = Gx⁻¹ := by
  classical
  have hPdet : IsUnit P.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hP
  have hPtdet : IsUnit (Pᵀ).det := by rwa [Matrix.det_transpose]
  have hinv : (P * Gx * Pᵀ)⁻¹ = (Pᵀ)⁻¹ * (Gx⁻¹ * P⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [hinv]
  rw [show Pᵀ * ((Pᵀ)⁻¹ * (Gx⁻¹ * P⁻¹)) * P
        = (Pᵀ * (Pᵀ)⁻¹) * Gx⁻¹ * (P⁻¹ * P) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_nonsing_inv _ hPtdet, Matrix.nonsing_inv_mul _ hPdet,
    Matrix.one_mul, Matrix.mul_one]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
private lemma deTurckChartLocal_eq_modelTrace (g g' : SmoothRiemannianMetric I M)
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    deTurckChartLocal (I := I) g g' α x = deTurckModelTrace (I := I) g g' x := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set P := deTurckCobMatrix (I := I) α x with hP_def
  set Gx := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x with hGx_def
  set Gα := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x with hGα_def
  set A := connectionDifference (I := I) g g' x with hA_def
  set e := fun k : Fin n => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k with he_def
  have hP_unit : IsUnit P := deTurckCobMatrix_isUnit (I := I) α hx
  have hGα_eq : Gα = P * Gx * Pᵀ := chartGramMatrix_eq_cob_conj (I := I) g α x
  have hframe : ∀ j : Fin n,
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x : TangentSpace I x) =
        ∑ p : Fin n, P j p • e p := fun j =>
    chartBasisVecFiber_eq_sum_model (I := I) α x j
  rw [deTurckChartLocal_def]
  have hstep1 : ∀ j k : Fin n,
      A (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x) =
        ∑ p : Fin n, ∑ q : Fin n, (P j p * P k q) • A (e p) (e q) := by
    intro j k
    rw [hframe j, hframe k]
    exact clm_bilinear_expand_two_sums_vector A
      (fun p => P j p) (fun q => P k q) e e
  have hcoeff : ∀ j k : Fin n,
      chartInvGramMatrix (I := I) g α x j k = Gα⁻¹ j k := fun _ _ => rfl
  calc
    ∑ j : Fin n, ∑ k : Fin n,
        chartInvGramMatrix (I := I) g α x j k •
          A (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
        = ∑ j : Fin n, ∑ k : Fin n,
            Gα⁻¹ j k •
              ∑ p : Fin n, ∑ q : Fin n, (P j p * P k q) • A (e p) (e q) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [hcoeff j k, hstep1 j k]
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (Gα⁻¹ j k * (P j p * P k q)) • A (e p) (e q) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          rw [smul_smul]
    _ = ∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (Gα⁻¹ j k * (P j p * P k q)) • A (e p) (e q) := by
          rw [show (∑ j : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ q : Fin n,
                (Gα⁻¹ j k * (P j p * P k q)) • A (e p) (e q))
              = ∑ jk : Fin n × Fin n, ∑ pq : Fin n × Fin n,
                  (Gα⁻¹ jk.1 jk.2 * (P jk.1 pq.1 * P jk.2 pq.2)) •
                    A (e pq.1) (e pq.2) by
            rw [← Finset.sum_product', Finset.univ_product_univ]
            refine Finset.sum_congr rfl (fun jk _ => ?_)
            rw [← Finset.sum_product', Finset.univ_product_univ]]
          rw [show (∑ p : Fin n, ∑ q : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                (Gα⁻¹ j k * (P j p * P k q)) • A (e p) (e q))
              = ∑ pq : Fin n × Fin n, ∑ jk : Fin n × Fin n,
                  (Gα⁻¹ jk.1 jk.2 * (P jk.1 pq.1 * P jk.2 pq.2)) •
                    A (e pq.1) (e pq.2) by
            rw [← Finset.sum_product', Finset.univ_product_univ]
            refine Finset.sum_congr rfl (fun pq _ => ?_)
            rw [← Finset.sum_product', Finset.univ_product_univ]]
          rw [Finset.sum_comm]
    _ = ∑ p : Fin n, ∑ q : Fin n,
            (Pᵀ * Gα⁻¹ * P) p q • A (e p) (e q) := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
          have hpull : ∑ j : Fin n, ∑ k : Fin n,
                (Gα⁻¹ j k * (P j p * P k q)) • A (e p) (e q)
              = (∑ j : Fin n, ∑ k : Fin n, Gα⁻¹ j k * (P j p * P k q)) •
                  A (e p) (e q) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_smul]
          rw [hpull]
          congr 1
          rw [Matrix.mul_apply]
          rw [show (∑ a : Fin n, (Pᵀ * Gα⁻¹) p a * P a q)
                = ∑ a : Fin n, ∑ b : Fin n,
                    P b p * Gα⁻¹ b a * P a q from ?_]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            refine Finset.sum_congr rfl (fun k _ => ?_)
            ring
          · refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Matrix.transpose_apply]
    _ = ∑ p : Fin n, ∑ q : Fin n, Gx⁻¹ p q • A (e p) (e q) := by
          have hconj : Pᵀ * Gα⁻¹ * P = Gx⁻¹ := by
            rw [hGα_eq]
            exact transpose_mul_conj_inv_mul P Gx hP_unit
          rw [hconj]
    _ = deTurckModelTrace (I := I) g g' x := rfl

def deTurckFun (g g' : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x :=
  deTurckChartLocal (I := I) g g' x x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
lemma deTurckFun_def (g g' : SmoothRiemannianMetric I M) (x : M) :
    deTurckFun (I := I) g g' x = deTurckChartLocal (I := I) g g' x x := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem deTurckChartLocal_eq_deTurckFun (g g' : SmoothRiemannianMetric I M)
    (α : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    deTurckChartLocal (I := I) g g' α x = deTurckFun (I := I) g g' x := by
  have hbase_x : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  rw [deTurckFun_def]
  rw [deTurckChartLocal_eq_modelTrace (I := I) g g' α hx,
    deTurckChartLocal_eq_modelTrace (I := I) g g' x hbase_x]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
theorem deTurckChartLocal_eq_deTurckFun_of_mem_source
    (g g' : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    deTurckChartLocal (I := I) g g' α x = deTurckFun (I := I) g g' x := by
  refine deTurckChartLocal_eq_deTurckFun (I := I) g g' α ?_
  rwa [trivializationAt_baseSet_eq_chartAt_source]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
lemma deTurckChartLocal_self (g : SmoothRiemannianMetric I M) (α : M) (x : M) :
    deTurckChartLocal (I := I) g g α x = (0 : TangentSpace I x) := by
  classical
  rw [deTurckChartLocal_def]
  refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => ?_))
  rw [connectionDifference_self (I := I) g]
  simp

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
@[simp]
theorem deTurckFun_self (g : SmoothRiemannianMetric I M) :
    deTurckFun (I := I) g g = fun x => (0 : TangentSpace I x) := by
  funext x
  rw [deTurckFun_def]
  exact deTurckChartLocal_self (I := I) g x x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem deTurckFun_self_apply (g : SmoothRiemannianMetric I M) (x : M) :
    deTurckFun (I := I) g g x = (0 : TangentSpace I x) := by
  rw [deTurckFun_self]

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/Trace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/Smoothness.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set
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

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] in
private lemma exists_bump_tsupport_subset {U : Set M} (hU : IsOpen U) {x₀ : M}
    (hx₀ : x₀ ∈ U) :
    ∃ χ : SmoothBumpFunction I x₀, tsupport (χ : M → ℝ) ⊆ U := by
  have hUnhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  exact (SmoothBumpFunction.nhds_basis_support (I := I) (c := x₀) hUnhds).ex_mem

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_contMDiffOn_local (g g' : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ : Π x : M, TangentSpace I x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% τ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) U := by
  classical
  intro x₀ hx₀
  obtain ⟨χ, hχ_tsupport⟩ := exists_bump_tsupport_subset (I := I) hU hx₀
  set ψ : M → ℝ := (χ : M → ℝ) with hψ_def
  have hψ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ ψ U :=
    χ.contMDiff.contMDiffOn
  have hcut : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (ψ • σ)) :=
    ContMDiffOn.smul_section_of_tsupport (𝕜 := ℝ) (n := ∞)
      (V := fun x : M => TangentSpace I x) hψ_smooth hU hχ_tsupport hσ
  have hConn : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x ((ψ • σ) x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) U :=
    connectionDifference_contMDiffOn (I := I) g g' hcut hτ
  have hConnAt : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x ((ψ • σ) x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) x₀ :=
    (hConn x₀ hx₀).contMDiffAt (hU.mem_nhds hx₀)
  have hψ_one : ψ =ᶠ[𝓝 x₀] (1 : M → ℝ) := χ.eventuallyEq_one
  have heventuallyEq :
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) =ᶠ[𝓝 x₀]
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x ((ψ • σ) x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) := by
    refine hψ_one.mono (fun x hx => ?_)
    have hx1 : ψ x = 1 := by simpa using hx
    have hσx : (ψ • σ) x = σ x := by
      change ψ x • σ x = σ x
      rw [hx1, one_smul]
    change (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ : TotalSpace E (TangentSpace I)) =
      ⟨x, connectionDifference (I := I) g g' x ((ψ • σ) x) (τ x)⟩
    rw [hσx]
  have hGoalAt : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x (σ x) (τ x)⟩ :
          TotalSpace E (TangentSpace I))) x₀ :=
    hConnAt.congr_of_eventuallyEq heventuallyEq
  exact hGoalAt.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma connectionDifference_chartBasis_contMDiffOn (g g' : SmoothRiemannianMetric I M)
    (α : M) (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, connectionDifference (I := I) g g' x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)⟩ :
          TotalSpace E (TangentSpace I)))
      (chartAt H α).source := by
  have hopen : IsOpen ((chartAt H α).source) := (chartAt H α).open_source
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    trivializationAt_baseSet_eq_chartAt_source α
  have hframe : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (T% (fun x : M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x))
        (chartAt H α).source := by
    intro i
    have h := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α i
    rw [hbase] at h
    exact h
  exact connectionDifference_contMDiffOn_local (I := I) g g' hopen (hframe j) (hframe k)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma chartInvGramMatrix_entry_contMDiffOn_source
    (g : SmoothRiemannianMetric I M) (α : M)
    (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M => chartInvGramMatrix (I := I) g α x j k)
      (chartAt H α).source := by
  have h := chartInvGramMatrix_entry_contMDiffOn (I := I) g α j k
  rwa [trivializationAt_baseSet_eq_chartAt_source] at h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckChartLocal_contMDiffOn (g g' : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (deTurckChartLocal (I := I) g g' α x))
      (chartAt H α).source := by
  classical
  have hcoeff : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun x : M => chartInvGramMatrix (I := I) g α x j k)
        (chartAt H α).source :=
    fun j k => chartInvGramMatrix_entry_contMDiffOn_source (I := I) g α j k
  have hterm : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M =>
          (⟨x, connectionDifference (I := I) g g' x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)⟩ :
            TotalSpace E (TangentSpace I)))
        (chartAt H α).source :=
    fun j k => connectionDifference_chartBasis_contMDiffOn (I := I) g g' α j k
  have hsmul : ∀ j k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E x
          (chartInvGramMatrix (I := I) g α x j k •
            connectionDifference (I := I) g g' x
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)))
        (chartAt H α).source :=
    fun j k => (hcoeff j k).smul_section (hterm j k)
  have hinner : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E x
          (∑ k : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α x j k •
              connectionDifference (I := I) g g' x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)))
        (chartAt H α).source :=
    fun j => ContMDiffOn.sum_section (fun k _ => hsmul j k)
  have houter : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x
        (∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α x j k •
              connectionDifference (I := I) g g' x
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x)
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)))
      (chartAt H α).source :=
    ContMDiffOn.sum_section (fun j _ => hinner j)
  refine houter.congr (fun x _hx => ?_)
  rw [deTurckChartLocal_def]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckFun_contMDiff_total (g g' : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E x (deTurckFun (I := I) g g' x)) := by
  intro x
  have hx_source : x ∈ (chartAt H x).source := mem_chart_source H x
  have hsrc_open : IsOpen ((chartAt H x).source) := (chartAt H x).open_source
  have hsmooth_local : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (deTurckChartLocal (I := I) g g' x y))
      (chartAt H x).source :=
    deTurckChartLocal_contMDiffOn (I := I) g g' x
  have hsmooth_local2 : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (deTurckFun (I := I) g g' y))
      (chartAt H x).source := by
    refine hsmooth_local.congr (fun y hy => ?_)
    have h := deTurckChartLocal_eq_deTurckFun_of_mem_source (I := I) g g' x hy
    change TotalSpace.mk' E y (deTurckFun (I := I) g g' y) =
      TotalSpace.mk' E y (deTurckChartLocal (I := I) g g' x y)
    rw [h]
  exact (hsmooth_local2 x hx_source).contMDiffAt (hsrc_open.mem_nhds hx_source)

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/Smoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/VectorField.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set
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

def deTurckVF (g g' : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x : M => deTurckFun (I := I) g g' x, deTurckFun_contMDiff_total (I := I) g g'⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp]
theorem deTurckVF_apply (g g' : SmoothRiemannianMetric I M) (x : M) :
    (deTurckVF (I := I) g g' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      deTurckFun (I := I) g g' x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_self (g : SmoothRiemannianMetric I M) :
    deTurckVF (I := I) g g = 0 := by
  ext x
  rw [deTurckVF_apply, deTurckFun_self_apply (I := I) g x]
  rw [ContMDiffSection.coe_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_apply_eq (g g' : SmoothRiemannianMetric I M) (x : M) :
    (deTurckVF (I := I) g g' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
      ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x j k •
          connectionDifference (I := I) g g' x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x k x) := by
  rw [deTurckVF_apply, deTurckFun_def, deTurckChartLocal_def]

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/VectorField.lean ======
