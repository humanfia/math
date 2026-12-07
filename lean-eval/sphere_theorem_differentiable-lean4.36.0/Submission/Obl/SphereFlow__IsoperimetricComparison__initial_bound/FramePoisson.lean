import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.HodgeDual
import Submission.Obl.constant_curvature_sphere.MetricCurvature

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem metricCurl_connectionDual (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {P Q : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    {x : M} (hx : x ∈ U) :
    metricCurl cov (connectionDual cov s) x (P x) (Q x) =
      inner ℝ (curv cov P Q s.first x) (s.second x) := by
  have hd (A : (z : M) → TangentSpace I z) :
      mvfderiv I (fun z => inner ℝ (connectionDual cov s z) (A z)) x =
        mvfderiv I (fun z => frameConnection cov s z (A z)) x := by
    apply mvfderiv_congr_germ
    filter_upwards [hU.mem_nhds hx] with z hz
    exact connectionDual_inner cov hdim s hz (A z)
  rw [← metricCurl_eq_exterior cov htor hmet hU (contMDiffOn_connectionDual cov hU s) hP hQ hx,
    hd Q, hd P, connectionDual_inner cov hdim s hx]
  exact frameConnection_curvature cov hdim hmet hU s hP hQ hx

theorem metricCurl_connectionDual_frame (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) :
    metricCurl cov (connectionDual cov s) x (s.first x) (s.second x) =
      -inner ℝ (curv cov s.first s.second s.second x) (s.first x) := by
  rw [metricCurl_connectionDual cov hdim htor hmet hU s s.smooth_first s.smooth_second hx]
  obtain ⟨X, hX, heX⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_first
  obtain ⟨Y, hY, heY⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_second
  have hRX := curv_congr_germ_on cov hU hx hX.contMDiffOn s.smooth_first
    hY.contMDiffOn s.smooth_second hX.contMDiffOn s.smooth_first heX heY heX
  have hRY := curv_congr_germ_on cov hU hx hX.contMDiffOn s.smooth_first
    hY.contMDiffOn s.smooth_second hY.contMDiffOn s.smooth_second heX heY heY
  rw [← hRX, ← heY.self_of_nhds, inner_curv_skew_last cov hmet htor hX hY hX hY x,
    hRY, heX.self_of_nhds]

/-- The frame equation in the frozen hypothesis, using the supplied metric
instance to write its inner products. -/
def PoissonFrameEquation (v : M → ℝ) (k : ℝ) : Prop :=
  ∀ (X Y : (x : M) → TangentSpace I x),
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
    ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 → inner ℝ (X x) (Y x) = 0 →
      (mvfderiv I (fun y => mvfderiv I v y (X y)) x (X x) -
        mvfderiv I v x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I v y (Y y)) x (Y x) -
        mvfderiv I v x (cov Y x (Y x))) = inner ℝ (curv cov X Y Y x) (X x) - k

theorem SurfaceFrame.poisson_equation {v : M → ℝ} {k : ℝ}
    (hP : PoissonFrameEquation cov v k) {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) :
    frameLaplacian cov s v x = inner ℝ (curv cov s.first s.second s.second x) (s.first x) - k := by
  obtain ⟨X, hX, heX⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_first
  obtain ⟨Y, hY, heY⟩ := exists_contMDiff_section_eventuallyEq hU hx s.smooth_second
  have hDX : (fun y => mvfderiv I v y (X y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv I v y (s.first y)) := heX.mono (fun y hy => congrArg (mvfderiv I v y) hy)
  have hDY : (fun y => mvfderiv I v y (Y y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv I v y (s.second y)) := heY.mono (fun y hy => congrArg (mvfderiv I v y) hy)
  have hcovX := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hX x).mdifferentiableAt (by simp))
    ((s.smooth_first.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem heX
  have hcovY := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY x).mdifferentiableAt (by simp))
    ((s.smooth_second.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem heY
  have hcurv := curv_congr_germ_on cov hU hx hX.contMDiffOn s.smooth_first
    hY.contMDiffOn s.smooth_second hY.contMDiffOn s.smooth_second heX heY heY
  have h := hP X Y hX hY x
    (by rw [heX.self_of_nhds]; exact (s.orthonormal x hx).1)
    (by rw [heY.self_of_nhds]; exact (s.orthonormal x hx).2.1)
    (by rw [heX.self_of_nhds, heY.self_of_nhds]; exact (s.orthonormal x hx).2.2)
  rw [mvfderiv_congr_germ hDX, mvfderiv_congr_germ hDY, hcovX, hcovY, hcurv,
    heX.self_of_nhds, heY.self_of_nhds] at h
  exact h

noncomputable def poissonDual {U : Set M} (s : SurfaceFrame (I := I) U) (v : M → ℝ) :
    (x : M) → TangentSpace I x := -connectionDual cov s - hodgeDual s v

theorem contMDiffOn_poissonDual {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (poissonDual cov s v x)) U :=
  (contMDiffOn_connectionDual cov hU s).neg_section.sub_section (contMDiffOn_hodgeDual hU s hv)

lemma metricCurl_neg_sub {Z W : (x : M) → TangentSpace I x} {x : M}
    (hZ : MDifferentiableAt I I.tangent (fun x => TotalSpace.mk' E x (Z x)) x)
    (hW : MDifferentiableAt I I.tangent (fun x => TotalSpace.mk' E x (W x)) x)
    (a b : TangentSpace I x) :
    metricCurl cov (-Z - W) x a b = -metricCurl cov Z x a b - metricCurl cov W x a b := by
  have hneg : cov (-Z) x = -cov Z x := by
    simpa only [neg_one_smul] using cov.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hZ
  unfold metricCurl
  rw [cov_sub cov (mdifferentiableAt_neg_section hZ) hW, hneg]
  simp only [sub_apply, neg_apply, inner_sub_left, inner_neg_left]
  ring

/-- The connection form corrected by the Poisson potential has constant
curvature density `k` in every positively oriented orthonormal frame. -/
theorem metricCurl_poissonDual (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hP : PoissonFrameEquation cov v k)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {x : M} (hx : x ∈ U) (a b : TangentSpace I x) :
    metricCurl cov (poissonDual cov s v) x a b = k * frameDet s x a b := by
  rw [metricCurl_frame cov hdim s hx]
  have hZ := ((contMDiffOn_connectionDual cov hU s).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hW := ((contMDiffOn_hodgeDual hU s hv).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [poissonDual, metricCurl_neg_sub cov hZ hW,
    metricCurl_connectionDual_frame cov hdim htor hmet hU s hx,
    metricCurl_hodgeDual cov hdim hmet hU s hv hx,
    s.poisson_equation cov hP hU hx]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
