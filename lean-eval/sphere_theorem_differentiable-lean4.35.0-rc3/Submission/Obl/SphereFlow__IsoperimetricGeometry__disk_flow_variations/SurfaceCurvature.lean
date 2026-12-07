import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.FrameConnection
import Submission.Obl.constant_curvature_sphere.CurvatureTensor

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (SurfaceFrame)

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.SphereFlow__PoissonSurface__green_identity

lemma alternating_pair_expansion {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = -B v u)
    (e f : V) (a b c d : ℝ) :
    B (a • e + b • f) (c • e + d • f) = (a * d - b * c) * B e f := by
  have he : B e e = 0 := by have := hB e e; linarith
  have hf : B f f = 0 := by have := hB f f; linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [he, hf, hB f e]
  ring

lemma alternating_curvature_expansion_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hR : ∀ u v w z, R u v w z = -R v u w z)
    (e f u v : V) (a b c d : ℝ) :
    R (a • e + b • f) (c • e + d • f) u v = (a * d - b * c) * R e f u v := by
  have he : R e e u v = 0 := by have := hR e e u v; linarith
  have hf : R f f u v = 0 := by have := hR f f u v; linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [he, hf, hR f e u v]
  ring

/-- In dimension two, the two skew symmetries leave one curvature component. -/
lemma curvature_tensor_surface_formula
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (e f : V) (he : inner ℝ e e = 1) (hf : inner ℝ f f = 1)
    (hef : inner ℝ e f = 0) (a b c d : V) :
    R a b c d = R e f f e *
      (inner ℝ b c * inner ℝ a d - inner ℝ a c * inner ℝ b d) := by
  have hon : IsON (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) e f := ⟨he, hf, hef⟩
  let p := fun v : V => inner ℝ v e
  let q := fun v : V => inner ℝ v f
  have hexp (v : V) : v = p v • e + q v • f :=
    hon.expand hdim (fun a b => real_inner_comm b a) v
  have hi (u v : V) : inner ℝ u v = p u * p v + q u * q v := by
    calc
      _ = inner ℝ (p u • e + q u • f) v := congrArg (fun w => inner ℝ w v) (hexp u)
      _ = _ := by
        simp only [inner_add_left, real_inner_smul_left]
        rw [real_inner_comm v e, real_inner_comm v f]
  have hab : R a b c d = (p a * q b - q a * p b) * R e f c d := by
    calc
      _ = R (p a • e + q a • f) (p b • e + q b • f) c d := by
        rw [← hexp a, ← hexp b]
      _ = _ := alternating_curvature_expansion_first R hfirst e f c d _ _ _ _
  have hcd : R e f c d = (p c * q d - q c * p d) * R e f e f := by
    calc
      _ = R e f (p c • e + q c • f) (p d • e + q d • f) := by
        rw [← hexp c, ← hexp d]
      _ = _ := alternating_pair_expansion (R e f) (hlast e f) e f _ _ _ _
  rw [hab, hcd, hlast e f e f, hi b c, hi a d, hi a c, hi b d]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem curvatureForm_apply_on (htor : cov.torsion = 0)
    {U : Set M} (hU : IsOpen U)
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) U)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) U)
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    curvatureForm cov htor x (X x) (Y x) (Z x) w = inner ℝ (curv cov X Y Z x) w := by
  obtain ⟨X', hX', heX⟩ := exists_contMDiff_section_eventuallyEq hU hx hX
  obtain ⟨Y', hY', heY⟩ := exists_contMDiff_section_eventuallyEq hU hx hY
  obtain ⟨Z', hZ', heZ⟩ := exists_contMDiff_section_eventuallyEq hU hx hZ
  rw [← heX.self_of_nhds, ← heY.self_of_nhds, ← heZ.self_of_nhds,
    curvatureForm_apply cov htor hX' hY' hZ']
  rw [curv_congr_germ_on cov hU hx hX'.contMDiffOn hX hY'.contMDiffOn hY
    hZ'.contMDiffOn hZ heX heY heZ]

theorem curvatureForm_skew_first (htor : cov.torsion = 0) (x : M)
    (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x b a c d := by
  change inner ℝ (curv cov (linearSmoothExtension x a) (linearSmoothExtension x b)
    (linearSmoothExtension x c) x) d =
    -inner ℝ (curv cov (linearSmoothExtension x b) (linearSmoothExtension x a)
      (linearSmoothExtension x c) x) d
  rw [curv_swap, inner_neg_left]

theorem curvatureForm_skew_last (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (x : M) (a b c d : TangentSpace I x) :
    curvatureForm cov htor x a b c d = -curvatureForm cov htor x a b d c := by
  change inner ℝ (curv cov (linearSmoothExtension x a) (linearSmoothExtension x b)
    (linearSmoothExtension x c) x) d =
    -inner ℝ (curv cov (linearSmoothExtension x a) (linearSmoothExtension x b)
      (linearSmoothExtension x d) x) c
  simpa only [linearSmoothExtension_self] using
    inner_curv_skew_last cov hmet htor (contMDiff_linearSmoothExtension x a)
      (contMDiff_linearSmoothExtension x b) (contMDiff_linearSmoothExtension x c)
      (contMDiff_linearSmoothExtension x d) x

/-- Gaussian curvature expressed in any smooth orthonormal frame. -/
noncomputable def SurfaceFrame.gaussianCurvature {U : Set M}
    (s : SurfaceFrame (I := I) U) (x : M) : ℝ :=
  inner ℝ (curv cov s.first s.second s.second x) (s.first x)

theorem SurfaceFrame.curvature_formula (htor : cov.torsion = 0)
    (hmet : IsMetricCompatible cov) (hdim : Module.finrank ℝ E = 2)
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U)
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) U)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) U)
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U)
    {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    inner ℝ (curv cov X Y Z x) w = SurfaceFrame.gaussianCurvature cov s x *
      (inner ℝ (Y x) (Z x) * inner ℝ (X x) w -
        inner ℝ (X x) (Z x) * inner ℝ (Y x) w) := by
  have hon := s.orthonormal x hx
  have h := curvature_tensor_surface_formula
    (show Module.finrank ℝ (TangentSpace I x) = 2 from hdim)
    (curvatureForm cov htor x) (curvatureForm_skew_first cov htor x)
    (curvatureForm_skew_last cov htor hmet x)
    (s.first x) (s.second x) hon.1 hon.2.1 hon.2.2 (X x) (Y x) (Z x) w
  rw [curvatureForm_apply_on cov htor hU hX hY hZ hx,
    curvatureForm_apply_on cov htor hU s.smooth_first s.smooth_second s.smooth_second hx] at h
  exact h

theorem contMDiffOn_curv_fields {U : Set M} (hU : IsOpen U)
    {X Y Z : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) U)
    (hY : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) U)
    (hZ : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) U) :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (curv cov X Y Z x)) U := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I ((↑(⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hbr : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x
      (VectorField.mlieBracket I X Y x)) U := by
    intro x hx
    exact ((hX.contMDiffAt (hU.mem_nhds hx)).mlieBracket_vectorField
      (hY.contMDiffAt (hU.mem_nhds hx)) (by simp)).contMDiffWithinAt
  exact ((contMDiffOn_cov_apply cov hU hX (contMDiffOn_cov_apply cov hU hY hZ)).sub_section
    (contMDiffOn_cov_apply cov hU hY (contMDiffOn_cov_apply cov hU hX hZ))).sub_section
    (contMDiffOn_cov_apply cov hU hbr hZ)

theorem SurfaceFrame.contMDiffOn_gaussianCurvature
    {U : Set M} (hU : IsOpen U) (s : SurfaceFrame (I := I) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (SurfaceFrame.gaussianCurvature cov s) U :=
  contMDiffOn_inner_fields hU
    (contMDiffOn_curv_fields cov hU s.smooth_first s.smooth_second s.smooth_second)
    s.smooth_first

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
