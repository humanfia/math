import Submission.Obl.constant_curvature_sphere.LocalMetric
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg

open Set Filter Bundle VectorField CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- An orthonormal frame on one open region of the surface. -/
structure SurfaceFrame (U : Set M) where
  first : (x : M) → TangentSpace I x
  second : (x : M) → TangentSpace I x
  smooth_first : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (first x)) U
  smooth_second : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (second x)) U
  orthonormal : ∀ x ∈ U, inner ℝ (first x) (first x) = 1 ∧
    inner ℝ (second x) (second x) = 1 ∧ inner ℝ (first x) (second x) = 0

noncomputable def frameConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {U : Set M} (s : SurfaceFrame (I := I) U) (x : M) (w : TangentSpace I x) : ℝ :=
  inner ℝ (cov s.first x w) (s.second x)

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem SurfaceFrame.cov_first_second (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    cov s.first x w = frameConnection cov s x w • s.second x ∧
      cov s.second x w = -frameConnection cov s x w • s.first x := by
  have hd (X Y : (z : M) → TangentSpace I z) (c : ℝ)
      (hc : ∀ z ∈ U, inner ℝ (X z) (Y z) = c) :
      mvfderiv I (fun z => inner ℝ (X z) (Y z)) x w = 0 := by
    have he : (fun z => inner ℝ (X z) (Y z)) =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      exact hc z hz
    rw [mvfderiv_congr_germ he, mvfderiv_const, zero_apply]
  have h11 := metricCompatible_on cov hmet hU s.smooth_first s.smooth_first hx w
  have h22 := metricCompatible_on cov hmet hU s.smooth_second s.smooth_second hx w
  have h12 := metricCompatible_on cov hmet hU s.smooth_first s.smooth_second hx w
  rw [hd _ _ 1 (fun z hz => (s.orthonormal z hz).1)] at h11
  rw [hd _ _ 1 (fun z hz => (s.orthonormal z hz).2.1)] at h22
  rw [hd _ _ 0 (fun z hz => (s.orthonormal z hz).2.2)] at h12
  have hx11 : inner ℝ (cov s.first x w) (s.first x) = 0 := by
    rw [real_inner_comm (cov s.first x w) (s.first x)] at h11
    linarith
  have hx22 : inner ℝ (cov s.second x w) (s.second x) = 0 := by
    rw [real_inner_comm (cov s.second x w) (s.second x)] at h22
    linarith
  have hx21 : inner ℝ (cov s.second x w) (s.first x) = -frameConnection cov s x w := by
    rw [real_inner_comm (cov s.second x w) (s.first x)] at h12
    exact eq_neg_of_add_eq_zero_right h12.symm
  have hon : IsON (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (s.first x) (s.second x) := s.orthonormal x hx
  have hexp (v : TangentSpace I x) :
      v = inner ℝ v (s.first x) • s.first x + inner ℝ v (s.second x) • s.second x :=
    hon.expand (show Module.finrank ℝ (TangentSpace I x) = 2 from hdim)
      (fun a b => real_inner_comm b a) v
  constructor
  · simpa only [hx11, zero_smul, zero_add, frameConnection] using hexp (cov s.first x w)
  · simpa only [hx22, hx21, zero_smul, add_zero] using hexp (cov s.second x w)

theorem contMDiffOn_frameConnection_apply {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {P : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => frameConnection cov s x (P x)) U :=
  contMDiffOn_inner_fields hU (contMDiffOn_cov_apply cov hU hP s.smooth_first) s.smooth_second

/-- The curvature of an orthonormal surface frame is the exterior derivative
of its scalar connection form. -/
theorem frameConnection_curvature (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U)
    {P Q : (x : M) → TangentSpace I x}
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    {x : M} (hx : x ∈ U) :
    mvfderiv I (fun z => frameConnection cov s z (Q z)) x (P x) -
      mvfderiv I (fun z => frameConnection cov s z (P z)) x (Q x) -
      frameConnection cov s x (mlieBracket I P Q x) =
      inner ℝ (curv cov P Q s.first x) (s.second x) := by
  have hcross (a b : TangentSpace I x) :
      inner ℝ (cov s.first x a) (cov s.second x b) = 0 := by
    rw [(s.cov_first_second cov hdim hmet hU hx a).1,
      (s.cov_first_second cov hdim hmet hU hx b).2,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (s.first x) (s.second x), (s.orthonormal x hx).2.2]
    ring
  have hder (A B : (z : M) → TangentSpace I z)
      (hB : ContMDiffOn I I.tangent ∞ (fun z => TotalSpace.mk' E z (B z)) U) :
      mvfderiv I (fun z => frameConnection cov s z (B z)) x (A x) =
        inner ℝ (cov (fun z => cov s.first z (B z)) x (A x)) (s.second x) := by
    have h := metricCompatible_on cov hmet hU
      (contMDiffOn_cov_apply cov hU hB s.smooth_first) s.smooth_second hx (A x)
    rw [hcross, add_zero] at h
    exact h
  rw [hder P Q hQ, hder Q P hP]
  simp only [curv, inner_sub_left, frameConnection]

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
