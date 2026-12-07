-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/SectionalContraction.lean, DifferentialGeometry/Geometry/Metric/OrthogonalPlaneNormal.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalSecondPartial.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantCommutation.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBochner.lean, DifferentialGeometry/Geometry/Curvature/DiskGauss.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Riemann.SectionalCurvature
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Metric.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskCovariantCoordinates
import Submission.DG.Geometry.Comparison.Variation.Covariant.TwoParameterFields
import Submission.DG.Analysis.Elliptic.ComplexPlane.LaplacianCalculus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/SectionalContraction.lean ======
section




noncomputable section

open Set Bundle Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



theorem sectionalCurvatureNumerator_eq_inner_chartRiemann
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    sectionalCurvatureNumerator g p v w = g.inner p v (chartRiemannCLM g p v w w) := by
  classical
  let b := DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) p
  have hrepr (X : TangentSpace I p) : b.repr X =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr X := by
    simp [b, tangentSpaceModelContinuousLinearEquiv_apply]
  have hgram (l m : Fin (Module.finrank ℝ E)) :
      chartGramOnE g p l m (extChartAt I p p) = g.inner p (b l) (b m) := by
    rw [chartGramOnE_def, (extChartAt I p).left_inv (mem_extChartAt_source p),
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
      chartBasisVecFiber_self, chartBasisVecFiber_self]
  have hin (m : Fin (Module.finrank ℝ E)) :
      g.inner p v (b m) = ∑ l, b.repr v l * g.inner p (b l) (b m) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  rw [chartRiemannCLM_apply]
  change sectionalCurvatureNumerator g p v w = g.inner p v
    (∑ i, ∑ j, ∑ k, ∑ m, (b.repr w i * b.repr v j * b.repr w k *
      chartRiemannTensor g p i j k m (extChartAt I p p)) • b m)
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hin, Finset.mul_sum]
  rw [sectionalCurvatureNumerator_def]
  simp only [chartRiemannLower, Finset.mul_sum, hrepr]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [hgram]
  ring




theorem sectionalCurvature_eq_riemann [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    sectionalCurvature g p v w =
      g.inner p v (riemannOp (LeviCivita g) p v w w) /
        (g.inner p v v * g.inner p w w - (g.inner p v w) ^ 2) := by
  rw [sectionalCurvature_def, sectionalCurvatureNumerator_eq_inner_chartRiemann,
    sectionalCurvatureDenominator_def, riemannOp_eq_chartRiemannCLM_apply]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SectionalContraction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/OrthogonalPlaneNormal.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]



def orthogonalPlaneNormal (g : SmoothRiemannianMetric I M) (x : M)
    (p q X : TangentSpace I x) : TangentSpace I x :=
  X - (g.inner x X p / g.inner x p p) • p - (g.inner x X q / g.inner x q q) • q



theorem orthogonalPlaneNormal_inner_self (g : SmoothRiemannianMetric I M) (x : M)
    (p q X : TangentSpace I x) (hpq : g.inner x p q = 0)
    (hp : g.inner x p p ≠ 0) (hq : g.inner x q q ≠ 0) :
    g.inner x (orthogonalPlaneNormal g x p q X) (orthogonalPlaneNormal g x p q X) =
      g.inner x X X - (g.inner x X p) ^ 2 / g.inner x p p -
        (g.inner x X q) ^ 2 / g.inner x q q := by
  simp only [orthogonalPlaneNormal, map_sub, map_smul, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul, g.symm x p X, g.symm x q X, g.symm x q p, hpq,
    mul_zero, sub_zero]
  field_simp
  ring


theorem orthogonalPlaneNormal_orthogonal (g : SmoothRiemannianMetric I M) (x : M)
    (p q X : TangentSpace I x) (hpq : g.inner x p q = 0)
    (hp : g.inner x p p ≠ 0) (hq : g.inner x q q ≠ 0) :
    g.inner x (orthogonalPlaneNormal g x p q X) p = 0 ∧
      g.inner x (orthogonalPlaneNormal g x p q X) q = 0 := by
  constructor <;>
    simp only [orthogonalPlaneNormal, map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, g.symm x q p, hpq, mul_zero, sub_zero]
  · rw [div_mul_cancel₀ _ hp, sub_self]
  · rw [div_mul_cancel₀ _ hq, sub_self]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/OrthogonalPlaneNormal.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalSecondPartial.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem diskMapCovariantPartial_tangent_components
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    {z : ℂ} (hz : z ∈ s) :
    g.inner (U z) (diskMapCovariantPartial g U z 1 1) (diskMapPartial U z 1) =
        fderiv ℝ (diskMapConformalCoefficient g U) z 1 / 2 ∧
    g.inner (U z) (diskMapCovariantPartial g U z 1 1) (diskMapPartial U z Complex.I) =
        -fderiv ℝ (diskMapConformalCoefficient g U) z Complex.I / 2 ∧
    g.inner (U z) (diskMapCovariantPartial g U z Complex.I 1) (diskMapPartial U z 1) =
        fderiv ℝ (diskMapConformalCoefficient g U) z Complex.I / 2 ∧
    g.inner (U z) (diskMapCovariantPartial g U z Complex.I 1) (diskMapPartial U z Complex.I) =
        fderiv ℝ (diskMapConformalCoefficient g U) z 1 / 2 := by
  have hx := fderiv_diskMapConformalCoefficient g hs hU hz 1
  have hy := fderiv_diskMapConformalCoefficient g hs hU hz Complex.I
  have horth : (fun q => g.inner (U q) (diskMapPartial U q 1) (diskMapPartial U q Complex.I)) =ᶠ[𝓝 z]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hs.mem_nhds hz] with q hq
    exact (hconf q hq).1
  have hdiag : (fun q => g.inner (U q) (diskMapPartial U q Complex.I) (diskMapPartial U q Complex.I)) =ᶠ[𝓝 z]
      diskMapConformalCoefficient g U := by
    filter_upwards [hs.mem_nhds hz] with q hq
    exact (hconf q hq).2.symm
  have horthd := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) horth.fderiv_eq
  rw [fderiv_diskMapMetricPairing g hs hU hz] at horthd
  have hdiagD := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hdiag.fderiv_eq
  rw [fderiv_diskMapMetricPairing g hs hU hz] at hdiagD
  rw [diskMapCovariantPartial_symm g hs hU hz 1 Complex.I] at horthd hdiagD
  rw [g.symm (U z) (diskMapPartial U z 1)] at horthd
  rw [g.symm (U z) (diskMapPartial U z Complex.I)] at hdiagD
  have hzero : fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z (1 : ℂ) = 0 := by simp
  rw [hzero] at horthd
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ConformalSecondPartial.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantCommutation.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



def diskMapCovariantThirdPartial (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z v w x : ℂ) : TangentSpace 𝓘(ℝ, E) (U z) :=
  covDerivAlong g (fun t : ℝ => U (z + t • v))
    (fun t : ℝ => diskMapCovariantPartial g U (z + t • v) w x) 0

omit [FiniteDimensional ℝ E] in
private theorem diskPartial_plane_smooth {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w x : ℂ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 2
      (fun q : ℝ × ℝ => TotalSpace.mk' E (U ((z + q.1 • v) + q.2 • w))
        (diskMapPartial (E := E) U ((z + q.1 • v) + q.2 • w) x)) (0, 0) := by
  let plane : ℝ × ℝ → ℂ := fun q => (z + q.1 • v) + q.2 • w
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ plane :=
    contMDiff_const.add (contMDiff_fst.smul contMDiff_const) |>.add
      (contMDiff_snd.smul contMDiff_const)
  have hp0 : plane (0, 0) = z := by simp [plane]
  have h := ((contMDiffOn_source_partial hs hU (m := ∞) (by simp) x) z hz).contMDiffAt
    (hs.mem_nhds hz)
  have hcomp := h.comp_of_eq (hp.contMDiffAt (x := (0, 0))) hp0
  exact hcomp.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)



theorem contMDiffAt_diskMapCovariantPartial_line
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w x : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 1
      (fun t : ℝ => TotalSpace.mk' E (U (z + t • v))
        (diskMapCovariantPartial g U (z + t • v) w x)) 0 := by
  let plane : ℝ × ℝ → ℂ := fun q => (z + q.1 • v) + q.2 • w
  have hV := diskPartial_plane_smooth hs hU hz v w x
  have hcov := cov_snd_mdiff_at g (fun a b => U (plane (a, b)))
    (fun a b => diskMapPartial U (plane (a, b)) x) 0 0 hV
  have hi : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 1
      (fun a : ℝ => (a, (0 : ℝ))) 0 := contMDiffAt_id.prodMk contMDiffAt_const
  have hh := hcov.comp (f := fun a : ℝ => (a, (0 : ℝ))) 0 hi
  convert hh using 1
  funext a
  dsimp only [Function.comp_apply, plane]
  congr 1
  simp




theorem diskMapCovariantThirdPartial_commute [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w x : ℂ) :
    diskMapCovariantThirdPartial g U z v w x - diskMapCovariantThirdPartial g U z w v x =
      riemannOp (LeviCivita g) (U z)
        (diskMapPartial U z v) (diskMapPartial U z w) (diskMapPartial U z x) := by
  let plane : ℝ × ℝ → ℂ := fun q => (z + q.1 • v) + q.2 • w
  have hV := diskPartial_plane_smooth hs hU hz v w x
  have hc := cov_commute_at g (fun a b => U (plane (a, b)))
    (fun a b => diskMapPartial U (plane (a, b)) x) 0 0 hV
  have hswap (b : ℝ) :
      covDerivAlong g (fun a : ℝ => U ((z + a • v) + b • w))
        (fun a : ℝ => diskMapPartial U ((z + a • v) + b • w) x) 0 =
      diskMapCovariantPartial g U (z + b • w) v x := by
    unfold diskMapCovariantPartial
    congr 1 <;> funext a <;> congr 1 <;> abel
  dsimp only [plane] at hc
  have hleft :
      covDerivAlong g (fun a : ℝ => U ((z + a • v) + (0 : ℝ) • w))
        (fun a : ℝ => diskMapCovariantPartial g U (z + a • v) w x) 0 =
      diskMapCovariantThirdPartial g U z v w x := by
    unfold diskMapCovariantThirdPartial
    congr 1
    funext a
    simp
  have hright :
      covDerivAlong g (fun b : ℝ => U ((z + (0 : ℝ) • v) + b • w))
        (fun b : ℝ => diskMapCovariantPartial g U (z + b • w) v x) 0 =
      diskMapCovariantThirdPartial g U z w v x := by
    unfold diskMapCovariantThirdPartial
    congr 1
    funext b
    simp
  change (covDerivAlong g (fun a : ℝ => U ((z + a • v) + (0 : ℝ) • w))
    (fun a => diskMapCovariantPartial g U (z + a • v) w x) 0) - _ = _ at hc
  rw [hleft] at hc
  simp only [hswap] at hc
  rw [hright] at hc
  have hd := ((hU z hz).contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by simp)
  refine hc.trans ?_
  let R : M → E → E → E → E := fun p A B C => riemannOp (LeviCivita g) p A B C
  change R (U (z + (0 : ℝ) • v + (0 : ℝ) • w)) _ _ _ = R (U z) _ _ _
  congr 1
  · simp
  · have heq : (fun a : ℝ => U ((z + a • v) + (0 : ℝ) • w)) =
        (fun a : ℝ => U (z + a • v)) := by funext a; simp
    rw [heq]
    exact source_mfderiv_line hd v
  · have heq : (fun b : ℝ => U ((z + (0 : ℝ) • v) + b • w)) =
        (fun b : ℝ => U (z + b • w)) := by funext b; simp
    rw [heq]
    exact source_mfderiv_line hd w
  · congr 1
    simp

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskCovariantCommutation.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBochner.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem second_fderiv_diskMapConformalCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (diskMapConformalCoefficient g U)) z v w =
      2 * g.inner (U z) (diskMapCovariantThirdPartial g U z v w 1) (diskMapPartial U z 1) +
      2 * g.inner (U z) (diskMapCovariantPartial g U z w 1)
        (diskMapCovariantPartial g U z v 1) := by
  let line : ℝ → ℂ := fun t => z + t • v
  have hl : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hl0 : line 0 = z := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 z) := by
    have h := hl.continuous.continuousAt (x := 0)
    change Tendsto line (𝓝 0) (𝓝 (line 0)) at h
    rwa [hl0] at h
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (U ∘ line) 0 :=
    ((hU z hz).contMDiffAt (hs.mem_nhds hz)).comp_of_eq hl.contMDiff.contMDiffAt hl0
  have hV := contMDiffAt_diskMapCovariantPartial_line g hs hU hz v w 1
  have hW : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun t => TotalSpace.mk' E (U (line t)) (diskMapPartial (E := E) U (line t) 1)) 0 :=
    (((contMDiffOn_source_partial hs hU (m := ∞) (by simp) (1 : ℂ)) z hz).contMDiffAt
      (hs.mem_nhds hz)).comp_of_eq hl.contMDiff.contMDiffAt hl0
  have hinner := inner_deriv_at (by simp : (1 : WithTop ℕ∞) ≤ ∞) g (U ∘ line)
    (fun t => diskMapCovariantPartial g U (line t) w 1)
    (fun t => diskMapPartial U (line t) 1) 0 hγ
    ((contDiffAt_chartRepAt_of_section hV).differentiableAt (by norm_num))
    ((contDiffAt_chartRepAt_of_section hW).differentiableAt (by simp))
  have hnear : (fun t => fderiv ℝ (diskMapConformalCoefficient g U) (line t) w) =ᶠ[𝓝 0]
      (fun t => 2 * g.inner (U (line t)) (diskMapCovariantPartial g U (line t) w 1)
        (diskMapPartial U (line t) 1)) := by
    filter_upwards [ht.eventually (hs.mem_nhds hz)] with t ht
    exact fderiv_diskMapConformalCoefficient g hs hU ht w
  have ha : ContDiffAt ℝ 2 (diskMapConformalCoefficient g U) z :=
    ((contDiffOn_diskMapConformalCoefficient g hs hU z hz).contDiffAt
      (hs.mem_nhds hz)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hd := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdw := ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num) (f := fun q => fderiv ℝ (diskMapConformalCoefficient g U) q w)
  have hline : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hchain := hdw.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline hl0.symm
  have heq := hchain.unique ((hinner.const_mul (2 : ℝ)).congr_of_eventuallyEq hnear)
  have hpartial : fderiv ℝ (fun q => fderiv ℝ (diskMapConformalCoefficient g U) q w) z v =
      fderiv ℝ (fderiv ℝ (diskMapConformalCoefficient g U)) z v w := by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [hpartial] at heq
  simp only [Function.comp_apply] at heq
  erw [hl0] at heq
  rw [heq]
  exact mul_add _ _ _



theorem diskMapCovariantThirdPartial_symm_right
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {z : ℂ} (hz : z ∈ s) (v w x : ℂ) :
    diskMapCovariantThirdPartial g U z v w x = diskMapCovariantThirdPartial g U z v x w := by
  apply covDerivAlong_congr_of_eventuallyEq
  have hl : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [ContinuousAt, zero_smul, add_zero] using h.continuousAt (x := (0 : ℝ))
  filter_upwards [hl.eventually (hs.mem_nhds hz)] with t ht
  exact diskMapCovariantPartial_symm g hs hU ht w x



theorem diskMapCovariantThirdPartial_trace_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    diskMapCovariantThirdPartial g U z v 1 1 +
      diskMapCovariantThirdPartial g U z v Complex.I Complex.I = 0 := by
  let line : ℝ → ℂ := fun t => z + t • v
  have hl : Tendsto line (𝓝 0) (𝓝 z) := by
    have h : Continuous (fun t : ℝ => z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [ContinuousAt, zero_smul, add_zero, line] using h.continuousAt (x := (0 : ℝ))
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ),
      diskMapCovariantPartial g U (line t) 1 1 +
        diskMapCovariantPartial g U (line t) Complex.I Complex.I = 0 := by
    filter_upwards [hl.eventually (hs.mem_nhds hz)] with t ht
    exact hharm _ ht
  have hadd := covDerivAlong_add g (U ∘ line)
    (fun t => diskMapCovariantPartial g U (line t) 1 1)
    (fun t => diskMapCovariantPartial g U (line t) Complex.I Complex.I) 0
    ((contDiffAt_chartRepAt_of_section
      (contMDiffAt_diskMapCovariantPartial_line g hs hU hz v 1 1)).differentiableAt (by norm_num))
    ((contDiffAt_chartRepAt_of_section
      (contMDiffAt_diskMapCovariantPartial_line g hs hU hz v Complex.I Complex.I)).differentiableAt
        (by norm_num))
  rw [covDerivAlong_congr_of_eventuallyEq g (U ∘ line) hzero, covDerivAlong_zero] at hadd
  exact hadd.symm



theorem diskMapCovariantThirdPartial_harmonic_trace [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) :
    diskMapCovariantThirdPartial g U z 1 1 1 +
      diskMapCovariantThirdPartial g U z Complex.I Complex.I 1 =
      -riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
        (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I) := by
  have hc := diskMapCovariantThirdPartial_commute g hs hU hz 1 Complex.I Complex.I
  rw [diskMapCovariantThirdPartial_symm_right g hs hU hz Complex.I 1 Complex.I] at hc
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← hc]
  calc
    _ = diskMapCovariantThirdPartial g U z 1 1 1 +
        diskMapCovariantThirdPartial g U z 1 Complex.I Complex.I := by abel
    _ = 0 := diskMapCovariantThirdPartial_trace_eq_zero g hs hU hharm hz 1



theorem laplacian_diskMapConformalCoefficient_of_harmonic [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) :
    Laplacian.laplacian (diskMapConformalCoefficient g U) z =
      2 * (g.inner (U z) (diskMapCovariantPartial g U z 1 1) (diskMapCovariantPartial g U z 1 1) +
        g.inner (U z) (diskMapCovariantPartial g U z Complex.I 1)
          (diskMapCovariantPartial g U z Complex.I 1) -
        g.inner (U z) (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) (diskMapPartial U z 1)) := by
  rw [DifferentialGeometry.Analysis.laplacian_complex_eq_fderiv,
    second_fderiv_diskMapConformalCoefficient g hs hU hz,
    second_fderiv_diskMapConformalCoefficient g hs hU hz]
  have ht := congrArg (fun X : TangentSpace 𝓘(ℝ, E) (U z) => g.inner (U z) X (diskMapPartial U z 1))
    (diskMapCovariantThirdPartial_harmonic_trace g hs hU hharm hz)
  simp only [map_add, _root_.add_apply, map_neg, _root_.neg_apply] at ht
  linarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskBochner.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskGauss.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



def diskMapNormalPartial (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z v w : ℂ) : TangentSpace 𝓘(ℝ, E) (U z) :=
  orthogonalPlaneNormal g (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I)
    (diskMapCovariantPartial g U z v w)





theorem diskMap_gauss_identity [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) (ha : 0 < diskMapConformalCoefficient g U z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (diskMapConformalCoefficient g U q)) z =
      g.inner (U z) (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) (diskMapPartial U z 1) /
        diskMapConformalCoefficient g U z -
      (g.inner (U z) (diskMapNormalPartial g U z 1 1) (diskMapNormalPartial g U z 1 1) +
        g.inner (U z) (diskMapNormalPartial g U z Complex.I 1)
          (diskMapNormalPartial g U z Complex.I 1)) / diskMapConformalCoefficient g U z := by
  have hc := hconf z hz
  have hq : g.inner (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I) ≠ 0 := by
    rw [← hc.2]
    exact ha.ne'
  have hreg : ContDiffAt ℝ 2 (diskMapConformalCoefficient g U) z :=
    ((contDiffOn_diskMapConformalCoefficient g hs hU z hz).contDiffAt
      (hs.mem_nhds hz)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have ht := diskMapCovariantPartial_tangent_components g hs hU hconf hz
  rw [DifferentialGeometry.Analysis.laplacian_log hreg ha.ne',
    laplacian_diskMapConformalCoefficient_of_harmonic g hs hU hharm hz]
  unfold diskMapNormalPartial
  rw [orthogonalPlaneNormal_inner_self g (U z) _ _ _ hc.1 ha.ne' hq,
    orthogonalPlaneNormal_inner_self g (U z) _ _ _ hc.1 ha.ne' hq]
  rw [← hc.2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  change -(1 / 2 : ℝ) * (_ / diskMapConformalCoefficient g U z -
    _ / (diskMapConformalCoefficient g U z) ^ 2) = _
  change -(1 / 2 : ℝ) * (_ / diskMapConformalCoefficient g U z -
    _ / (diskMapConformalCoefficient g U z) ^ 2) =
    _ / diskMapConformalCoefficient g U z -
      ((_ - _ / diskMapConformalCoefficient g U z - _ / diskMapConformalCoefficient g U z) +
       (_ - _ / diskMapConformalCoefficient g U z - _ / diskMapConformalCoefficient g U z)) /
        diskMapConformalCoefficient g U z
  field_simp
  ring



theorem diskMap_curvature_density_le [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) (ha : 0 < diskMapConformalCoefficient g U z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (diskMapConformalCoefficient g U q)) z ≤
      g.inner (U z) (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) (diskMapPartial U z 1) /
        diskMapConformalCoefficient g U z := by
  rw [diskMap_gauss_identity g hs hU hconf hharm hz ha]
  have hnonneg (v w : ℂ) : 0 ≤
      g.inner (U z) (diskMapNormalPartial g U z v w) (diskMapNormalPartial g U z v w) :=
    (g.toRiemannianMetric.toCore (U z)).re_inner_nonneg (diskMapNormalPartial g U z v w)
  exact sub_le_self _ (div_nonneg (add_nonneg (hnonneg 1 1) (hnonneg Complex.I 1)) ha.le)



theorem DiskMapConformalAt.sectional_mul_coefficient [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {U : ℂ → M} {z : ℂ}
    (hc : DiskMapConformalAt g U z) :
    sectionalCurvature g (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) *
        diskMapConformalCoefficient g U z =
      g.inner (U z) (riemannOp (LeviCivita g) (U z) (diskMapPartial U z 1)
          (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) (diskMapPartial U z 1) /
        diskMapConformalCoefficient g U z := by
  by_cases ha : diskMapConformalCoefficient g U z = 0
  · simp only [ha, mul_zero, div_zero]
  · rw [sectionalCurvature_eq_riemann, hc.1, ← hc.2,
      g.symm (U z) (diskMapPartial U z 1)]
    change _ / (diskMapConformalCoefficient g U z * diskMapConformalCoefficient g U z - 0 ^ 2) *
      diskMapConformalCoefficient g U z = _ / diskMapConformalCoefficient g U z
    field_simp
    ring



theorem diskMap_curvature_density_le_sectional [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hconf : ∀ q ∈ s, DiskMapConformalAt g U q)
    (hharm : ∀ q ∈ s, diskMapTension g U q = 0)
    {z : ℂ} (hz : z ∈ s) (ha : 0 < diskMapConformalCoefficient g U z) :
    -(1 / 2 : ℝ) * Laplacian.laplacian (fun q => Real.log (diskMapConformalCoefficient g U q)) z ≤
      sectionalCurvature g (U z) (diskMapPartial U z 1) (diskMapPartial U z Complex.I) *
        diskMapConformalCoefficient g U z := by
  rw [(hconf z hz).sectional_mul_coefficient]
  exact diskMap_curvature_density_le g hs hU hconf hharm hz ha

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskGauss.lean ======
