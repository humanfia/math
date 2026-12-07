import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection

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

lemma SurfaceFrame.expand (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    w = inner ℝ w (s.first x) • s.first x + inner ℝ w (s.second x) • s.second x := by
  have hon : IsON (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (s.first x) (s.second x) := s.orthonormal x hx
  exact hon.expand (show Module.finrank ℝ (TangentSpace I x) = 2 from hdim)
    (fun a b => real_inner_comm b a) w

noncomputable def frameDet {U : Set M} (s : SurfaceFrame (I := I) U)
    (x : M) (a b : TangentSpace I x) : ℝ :=
  inner ℝ a (s.first x) * inner ℝ b (s.second x) -
    inner ℝ a (s.second x) * inner ℝ b (s.first x)

noncomputable def metricCurl
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (Z : (x : M) → TangentSpace I x) (x : M) (a b : TangentSpace I x) : ℝ :=
  inner ℝ (cov Z x a) b - inner ℝ (cov Z x b) a

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem metricCurl_frame (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U)
    (Z : (x : M) → TangentSpace I x) (a b : TangentSpace I x) :
    metricCurl cov Z x a b = frameDet s x a b *
      metricCurl cov Z x (s.first x) (s.second x) := by
  have ha := s.expand hdim hx a
  have hb := s.expand hdim hx b
  unfold metricCurl frameDet
  conv_lhs => rw [ha, hb]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem metricCurl_eq_exterior (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {U : Set M} (hU : IsOpen U) {Z P Q : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    (hP : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (P x)) U)
    (hQ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Q x)) U)
    {x : M} (hx : x ∈ U) :
    mvfderiv I (fun z => inner ℝ (Z z) (Q z)) x (P x) -
      mvfderiv I (fun z => inner ℝ (Z z) (P z)) x (Q x) -
      inner ℝ (Z x) (mlieBracket I P Q x) = metricCurl cov Z x (P x) (Q x) := by
  rw [metricCompatible_on cov hmet hU hZ hQ hx,
    metricCompatible_on cov hmet hU hZ hP hx]
  have hp := (hP.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq := (hQ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [← cov.torsion_eq_zero_iff.mp htor hp hq, inner_sub_right]
  unfold metricCurl
  ring

noncomputable def connectionDual {U : Set M} (s : SurfaceFrame (I := I) U)
    (x : M) : TangentSpace I x :=
  frameConnection cov s x (s.first x) • s.first x +
    frameConnection cov s x (s.second x) • s.second x

theorem contMDiffOn_connectionDual {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (connectionDual cov s x)) U :=
  ((contMDiffOn_frameConnection_apply cov hU s s.smooth_first).smul_section s.smooth_first).add_section
    ((contMDiffOn_frameConnection_apply cov hU s s.smooth_second).smul_section s.smooth_second)

theorem connectionDual_inner (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    inner ℝ (connectionDual cov s x) w = frameConnection cov s x w := by
  unfold connectionDual
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nth_rw 3 [s.expand hdim hx w]
  simp only [frameConnection, map_add, map_smul, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (s.first x) w, real_inner_comm (s.second x) w]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
