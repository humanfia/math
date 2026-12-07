import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FramePoisson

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

def SurfaceFrame.restrict {U V : Set M} (s : SurfaceFrame (I := I) U) (h : V ⊆ U) :
    SurfaceFrame (I := I) V where
  first := s.first
  second := s.second
  smooth_first := s.smooth_first.mono h
  smooth_second := s.smooth_second.mono h
  orthonormal x hx := s.orthonormal x (h hx)

theorem SurfaceFrame.inner_eq (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) (a b : TangentSpace I x) :
    inner ℝ a b = inner ℝ a (s.first x) * inner ℝ b (s.first x) +
      inner ℝ a (s.second x) * inner ℝ b (s.second x) := by
  calc
    _ = inner ℝ a (inner ℝ b (s.first x) • s.first x + inner ℝ b (s.second x) • s.second x) :=
      congrArg (fun v => inner ℝ a v) (s.expand hdim hx b)
    _ = _ := by simp only [inner_add_right, real_inner_smul_right]; ring

theorem frameDet_sq (hdim : Module.finrank ℝ E = 2) {U : Set M}
    (s : SurfaceFrame (I := I) U) {x : M} (hx : x ∈ U) (a b : TangentSpace I x) :
    frameDet s x a b ^ 2 = inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
  rw [s.inner_eq hdim hx a a, s.inner_eq hdim hx b b, s.inner_eq hdim hx a b]
  unfold frameDet
  ring

theorem frameDet_transform (hdim : Module.finrank ℝ E = 2) {U V : Set M}
    (s : SurfaceFrame (I := I) U) (t : SurfaceFrame (I := I) V)
    {x : M} (hx : x ∈ V) (a b : TangentSpace I x) :
    frameDet s x a b = frameDet s x (t.first x) (t.second x) * frameDet t x a b := by
  have ha := t.expand hdim hx a
  have hb := t.expand hdim hx b
  conv_lhs => rw [ha, hb]
  simp only [frameDet, inner_add_left, real_inner_smul_left]
  ring

theorem frameDet_frames_comm {U V : Set M}
    (s : SurfaceFrame (I := I) U) (t : SurfaceFrame (I := I) V) (x : M) :
    frameDet s x (t.first x) (t.second x) = frameDet t x (s.first x) (s.second x) := by
  unfold frameDet
  rw [real_inner_comm (s.first x) (t.first x), real_inner_comm (s.second x) (t.second x),
    real_inner_comm (s.second x) (t.first x), real_inner_comm (s.first x) (t.second x)]
  ring

theorem frameDet_frames_sq (hdim : Module.finrank ℝ E = 2) {U V : Set M}
    (s : SurfaceFrame (I := I) U) (t : SurfaceFrame (I := I) V)
    {x : M} (hx : x ∈ U) (hy : x ∈ V) :
    frameDet s x (t.first x) (t.second x) ^ 2 = 1 := by
  rw [frameDet_sq hdim s hx, (t.orthonormal x hy).1,
    (t.orthonormal x hy).2.1, (t.orthonormal x hy).2.2]
  norm_num

theorem hodgeDual_frame_change (hdim : Module.finrank ℝ E = 2) {U V : Set M}
    (s : SurfaceFrame (I := I) U) (t : SurfaceFrame (I := I) V)
    {x : M} (hy : x ∈ V) (v : M → ℝ) (w : TangentSpace I x) :
    inner ℝ (hodgeDual s v x) w =
      frameDet s x (t.first x) (t.second x) * inner ℝ (hodgeDual t v x) w := by
  rw [frameDet_frames_comm]
  have hX := t.expand hdim hy (s.first x)
  have hY := t.expand hdim hy (s.second x)
  simp only [hodgeDual, inner_sub_left, real_inner_smul_left]
  conv_lhs => rw [hX, hY]
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]
  unfold frameDet
  ring

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Angular velocity of the components of a vector field in an orthonormal frame. -/
noncomputable def frameAngularDerivative {U : Set M} (s : SurfaceFrame (I := I) U)
    (Z : (x : M) → TangentSpace I x) (x : M) (w : TangentSpace I x) : ℝ :=
  (inner ℝ (Z x) (s.first x) *
      mvfderiv I (fun y => inner ℝ (Z y) (s.second y)) x w -
    inner ℝ (Z x) (s.second x) *
      mvfderiv I (fun y => inner ℝ (Z y) (s.first y)) x w) / inner ℝ (Z x) (Z x)

theorem frameAngularDerivative_add_connection (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s : SurfaceFrame (I := I) U) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {x : M} (hx : x ∈ U) (hne : Z x ≠ 0) (w : TangentSpace I x) :
    frameAngularDerivative s Z x w + frameConnection cov s x w =
      frameDet s x (Z x) (cov Z x w) / inner ℝ (Z x) (Z x) := by
  have hnorm : inner ℝ (Z x) (Z x) ≠ 0 := (real_inner_self_pos.mpr hne).ne'
  unfold frameAngularDerivative
  rw [metricCompatible_on cov hmet hU hZ s.smooth_second hx,
    metricCompatible_on cov hmet hU hZ s.smooth_first hx,
    (s.cov_first_second cov hdim hmet hU hx w).1,
    (s.cov_first_second cov hdim hmet hU hx w).2,
    real_inner_smul_right, real_inner_smul_right]
  apply (eq_div_iff hnorm).mpr
  rw [add_mul, div_mul_cancel₀ _ hnorm, s.inner_eq hdim hx (Z x) (Z x)]
  unfold frameDet
  ring

theorem frameAngularDerivative_change (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s t : SurfaceFrame (I := I) U) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {x : M} (hx : x ∈ U) (hne : Z x ≠ 0) (w : TangentSpace I x) :
    frameAngularDerivative s Z x w + frameConnection cov s x w =
      frameDet s x (t.first x) (t.second x) *
        (frameAngularDerivative t Z x w + frameConnection cov t x w) := by
  rw [frameAngularDerivative_add_connection cov hdim hmet hU s hZ hx hne,
    frameAngularDerivative_add_connection cov hdim hmet hU t hZ hx hne,
    frameDet_transform hdim s t hx]
  ring

theorem poissonDual_frame_change (hdim : Module.finrank ℝ E = 2)
    (hmet : IsMetricCompatible cov) {U : Set M} (hU : IsOpen U)
    (s t : SurfaceFrame (I := I) U) {Z : (x : M) → TangentSpace I x}
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {x : M} (hx : x ∈ U) (hne : Z x ≠ 0) (v : M → ℝ) (w : TangentSpace I x) :
    inner ℝ (poissonDual cov s v x) w -
      frameDet s x (t.first x) (t.second x) * inner ℝ (poissonDual cov t v x) w =
      frameAngularDerivative s Z x w -
        frameDet s x (t.first x) (t.second x) * frameAngularDerivative t Z x w := by
  have h := frameAngularDerivative_change cov hdim hmet hU s t hZ hx hne w
  simp only [poissonDual, Pi.sub_apply, Pi.neg_apply, inner_sub_left, inner_neg_left,
    connectionDual_inner cov hdim s hx, connectionDual_inner cov hdim t hx]
  rw [hodgeDual_frame_change hdim s t hx]
  linarith

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
