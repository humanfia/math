import Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound.CoordinateData

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

noncomputable section

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance centeredNormedGroupBilinearE : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance centeredNormedSpaceBilinearE : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance centeredNormedGroupBilinear : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance centeredNormedSpaceBilinear : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance centeredNormedGroupTrilinear : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance centeredNormedSpaceTrilinear : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

lemma fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (z y : E) (hf : DifferentiableAt ℝ f (z + y)) :
    fderiv ℝ (fun v => f (z + v)) y = fderiv ℝ f (z + y) := by
  have hd := hf.hasFDerivAt.comp y ((hasFDerivAt_const z y).add (hasFDerivAt_id y))
  simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_id] using hd.fderiv

lemma fderiv_bilinear_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → E →L[ℝ] E →L[ℝ] F} {x : E} (hG : DifferentiableAt ℝ G x) (h a b : E) :
    fderiv ℝ (fun y => G y a b) x h = fderiv ℝ G x h a b := by
  have hd := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero] using
      congrArg (fun L : E →L[ℝ] F => L h) hd.fderiv

variable [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

def centeredMetric (x : M) (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  metricInChart (I := I) x (extChartAt I x x + v)

def centeredConnection (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : E) : E →L[ℝ] E →L[ℝ] E :=
  gammaInChart cov x (extChartAt I x x + v)

lemma centeredChart_eventually (x : M) :
    ∀ᶠ v in 𝓝 (0 : E), extChartAt I x x + v ∈ (extChartAt I x).target := by
  have hc : Continuous (fun v : E => extChartAt I x x + v) := continuous_const.add continuous_id
  apply hc.continuousAt.eventually
  simpa only [add_zero] using
    (show ∀ᶠ z in 𝓝 (extChartAt I x x), z ∈ (extChartAt I x).target from
      (isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))

lemma centeredMetric_contDiffAt (x : M) : ContDiffAt ℝ 2 (centeredMetric (I := I) x) 0 := by
  have hg := ((contDiffOn_metricInChart (I := I) x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  apply ContDiffAt.comp 0 _ (contDiffAt_const.add contDiffAt_id)
  simpa only [id_eq, add_zero] using hg

lemma centeredMetric_zero (x : M) : centeredMetric (I := I) x 0 = metric (I := I) x x := by
  simp only [centeredMetric, add_zero, metricInChart_apply x (mem_domain x)]

lemma centeredMetric_symmetric (x : M) (a b : E) :
    centeredMetric (I := I) x 0 a b = centeredMetric (I := I) x 0 b a := by
  rw [centeredMetric_zero]
  exact metric_symm x x a b

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

lemma centeredConnection_contDiffAt (x : M) : ContDiffAt ℝ 2 (centeredConnection cov x) 0 := by
  have hg := ((contDiffOn_gammaInChart cov x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  apply ContDiffAt.comp 0 _ (contDiffAt_const.add contDiffAt_id)
  simpa only [id_eq, add_zero] using hg

lemma centeredConnection_symmetric (htor : cov.torsion = 0) (x : M) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ a b, centeredConnection cov x v a b = centeredConnection cov x v b a := by
  filter_upwards [centeredChart_eventually (I := I) x] with v hv
  exact gammaInChart_symmetric cov htor x hv

lemma centeredMetric_compatible (hmet : IsMetricCompatible cov) (x : M) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ h a b,
      fderiv ℝ (centeredMetric (I := I) x) v h a b =
        centeredMetric (I := I) x v (centeredConnection cov x v h a) b +
          centeredMetric (I := I) x v a (centeredConnection cov x v h b) := by
  filter_upwards [centeredChart_eventually (I := I) x] with v hv
  intro h a b
  have hd : DifferentiableAt ℝ (metricInChart (I := I) x) (extChartAt I x x + v) :=
    ((contDiffOn_metricInChart (I := I) x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hv)).differentiableAt (by simp)
  unfold centeredMetric
  rw [fderiv_translate _ _ hd, ← fderiv_bilinear_eval hd]
  exact metricInChart_compatible cov hmet x hv h a b

lemma centeredConnection_curvature (x : M) (a b : E) :
    centeredMetric (I := I) x 0
      (fderiv ℝ (centeredConnection cov x) 0 a b b -
        fderiv ℝ (centeredConnection cov x) 0 b a b +
        centeredConnection cov x 0 a (centeredConnection cov x 0 b b) -
        centeredConnection cov x 0 b (centeredConnection cov x 0 a b)) a =
      inner ℝ (curv cov (lift x (fun _ => a)) (lift x (fun _ => b))
        (lift x (fun _ => b)) x) (lift x (fun _ => a) x) := by
  have hd : DifferentiableAt ℝ (gammaInChart cov x) (extChartAt I x x + 0) := by
    simpa only [add_zero] using ((contDiffOn_gammaInChart cov x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).differentiableAt (by simp)
  have hr := coord_curv_lift cov x (mem_domain x) a b b
  rw [centeredMetric_zero]
  unfold centeredConnection
  rw [fderiv_translate _ _ hd]
  simp only [add_zero, gammaInChart_apply cov x (mem_domain x)]
  simp only [add_zero] at hd
  rw [← fderiv_bilinear_eval hd, ← fderiv_bilinear_eval hd, ← hr, metric_apply]
  change inner ℝ ((triv (I := I) x).symmL ℝ x
      ((triv (I := I) x).continuousLinearMapAt ℝ x
        (curv cov (lift x (fun _ => a)) (lift x (fun _ => b)) (lift x (fun _ => b)) x))) _ = _
  rw [(triv (I := I) x).symmL_continuousLinearMapAt (mem_domain x)]

lemma curvature_local_lifts (htor : cov.torsion = 0)
    {X Y : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y)) (x : M) :
    curv cov (lift x (fun _ => coord x X x)) (lift x (fun _ => coord x Y x))
      (lift x (fun _ => coord x Y x)) x = curv cov X Y Y x := by
  let a := coord x X x
  let b := coord x Y x
  obtain ⟨A, hA, heA⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) x)
    (mem_domain x) (contMDiffOn_lift_const x a)
  obtain ⟨B, hB, heB⟩ := exists_contMDiff_section_eventuallyEq (open_domain (I := I) x)
    (mem_domain x) (contMDiffOn_lift_const x b)
  have hAx : A x = X x := by
    rw [heA.self_of_nhds]
    exact lift_coord x X (mem_domain x)
  have hBx : B x = Y x := by
    rw [heB.self_of_nhds]
    exact lift_coord x Y (mem_domain x)
  have hg := curv_congr_germ_on cov (open_domain (I := I) x) (mem_domain x)
    hA.contMDiffOn (contMDiffOn_lift_const x a) hB.contMDiffOn (contMDiffOn_lift_const x b)
    hB.contMDiffOn (contMDiffOn_lift_const x b) heA heB heB
  exact hg.symm.trans (curv_congr cov htor hA hX hB hY hB hY hAx hBx hBx)

end Submission.Obl.SphereFlow__IsoperimetricComparison__curvature_bound
