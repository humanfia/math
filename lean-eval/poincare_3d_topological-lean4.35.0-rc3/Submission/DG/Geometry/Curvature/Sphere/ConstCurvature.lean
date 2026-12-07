-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/Metric/ConstantRicci.lean, DifferentialGeometry/Geometry/Metric/Sphere/Round/Shape.lean, DifferentialGeometry/Geometry/Curvature/Sphere/ConstCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Metric.Sectional
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Geometry.Comparison.BonnetMyers.RicciBound
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Submission.DG.Geometry.Metric.Sphere.Round.ProjectedConnectionLeviCivita
import Submission.DG.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import Submission.DG.Geometry.Curvature.Naturality.Pullback.Basic
import Submission.DG.Geometry.Curvature.Sections.Connection

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/Metric/ConstantRicci.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem ricci_of_op
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (hOp : ∀ X Y Z : TangentSpace I x,
      riemannOp (LeviCivita (I := I) g) x X Y Z =
        c • (g.inner x Y Z • X - g.inner x X Z • Y))
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      ((Module.finrank ℝ E : ℝ) - 1) * c * g.inner x v w := by
  classical
  let B : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun i => smoothOrthoFrame (I := I) g x i x
  have hB : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    exact smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x v w B hB]
  have hparseval :
      g.inner x v w =
        ∑ i : Fin (Module.finrank ℝ E),
          g.inner x v (B i) * g.inner x (B i) w :=
    g_inner_eq_orthonormal_parseval_sum (I := I) g x v w B hB
  have hterm (i : Fin (Module.finrank ℝ E)) :
      g.inner x
          (riemannOp (LeviCivita (I := I) g) x (B i) v w)
          (B i) =
        c * g.inner x v w -
          c * (g.inner x v (B i) * g.inner x (B i) w) := by
    rw [hOp]
    simp only [map_smul, map_sub, smul_apply,
      sub_apply, smul_eq_mul, hB i i, ite_eq_left]
    rw [g.symm x (B i) w]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
  have hconst :
      (∑ _i : Fin (Module.finrank ℝ E), c * g.inner x v w) =
        (Module.finrank ℝ E : ℝ) * (c * g.inner x v w) := by
    simp
  rw [hconst, ← Finset.mul_sum, ← hparseval]
  ring

omit [SigmaCompactSpace M] in
theorem ricci_of_rm
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ)
    (hRm : ∀ X Y Z W : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Z W =
        c * (g.inner x Y Z * g.inner x X W -
          g.inner x X Z * g.inner x Y W))
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      ((Module.finrank ℝ E : ℝ) - 1) * c * g.inner x v w := by
  apply ricci_of_op (I := I) g x c
  · exact riemannOp_of_rm (I := I) (M := M) g x c hRm

omit [SigmaCompactSpace M] in
theorem ricci_of_sec
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y))
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      ((Module.finrank ℝ E : ℝ) - 1) * c * g.inner x v w := by
  apply ricci_of_rm (I := I) g x c
  exact metricRm_of_sec (I := I) (M := M) g x c (hsec x)

omit [SigmaCompactSpace M] in
theorem ricciBound_of_sec
    (g : SmoothRiemannianMetric I M) (c : ℝ)
    (hsec : ∀ x : M, ∀ X Y : TangentSpace I x,
      metricRm04StandardAt (I := I) (M := M) g x X Y Y X =
        c * (g.inner x X X * g.inner x Y Y -
          g.inner x X Y * g.inner x X Y)) :
    DifferentialGeometry.Geometry.Riemannian.BonnetMyers.RicciBoundedBelow
      (I := I) g (((Module.finrank ℝ E : ℝ) - 1) * c) := by
  intro x v
  rw [ricci_of_sec (I := I) g c hsec x v v]

end DifferentialGeometry.Geometry.Curvature

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Metric/ConstantRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Sphere/Round/Shape.lean ======
section



open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Metric Module VectorField
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
theorem ambDeriv_inner_normal {Y : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x}
    {x : sphere (0 : E) 1}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Y y))) x)
    (v : TangentSpace (𝓡 n) x) :
    ⟪ambDeriv (n := n) Y x v, (↑x : E)⟫ = - roundInner (n := n) x (Y x) v := by
  have hYd := dInclField_mdifferentiableAt (n := n) hY
  have hcoeC : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : sphere (0 : E) 1 → E) x :=
    contMDiff_coe_sphere.contMDiffAt
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
    hcoeC.mdifferentiableAt (by simp)
  have hf0 : (fun b => ⟪dInclField (n := n) Y b, (↑b : E)⟫) = fun _ => (0 : ℝ) := by
    funext b
    refine Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self (↑b : E)) ?_
    rw [dInclField_apply, ← range_mvfderiv_subtypeVal (n := n) b]
    exact ⟨Y b, rfl⟩
  have hmf := mfderiv_inner (n := n) hYd hcoe v
  have hf0' : mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun b => ⟪dInclField (n := n) Y b, (↑b : E)⟫) x v = 0 := by
    rw [hf0]; simp only [mfderiv_const]; rfl
  have hmf2 := hf0'.symm.trans hmf
  have hcoeval : mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x v = dIncl (n := n) x v := rfl
  have hroundeq : ⟪dInclField (n := n) Y x,
      mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x v⟫ = roundInner (n := n) x (Y x) v := by
    rw [hcoeval, dInclField_apply, roundInner_apply]
  rw [hroundeq] at hmf2
  exact eq_neg_of_add_eq_zero_left hmf2.symm

omit [FiniteDimensional ℝ E] in
theorem ambDeriv_gauss {Y : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x}
    {x : sphere (0 : E) 1}
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (Y y))) x)
    (v : TangentSpace (𝓡 n) x) :
    ambDeriv (n := n) Y x v
      = dIncl (n := n) x (projConn (n := n) Y x v) - roundInner (n := n) x (Y x) v • (↑x : E) := by
  have hnorm : ‖(↑x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hsing : (ℝ ∙ (↑x : E)).starProjection (ambDeriv (n := n) Y x v)
      = ⟪(↑x : E), ambDeriv (n := n) Y x v⟫ • (↑x : E) := by
    rw [Submodule.starProjection_singleton, hnorm]; norm_num
  have hproj : dIncl (n := n) x (projConn (n := n) Y x v)
      = ambDeriv (n := n) Y x v - ⟪(↑x : E), ambDeriv (n := n) Y x v⟫ • (↑x : E) := by
    rw [dIncl_projConn, Submodule.coe_orthogonalProjectionOnto_apply]
    have hsplit := (ℝ ∙ (↑x : E)).starProjection_add_starProjection_orthogonal
      (ambDeriv (n := n) Y x v)
    rw [hsing] at hsplit
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hsplit)
  have hcomm : ⟪(↑x : E), ambDeriv (n := n) Y x v⟫ = - roundInner (n := n) x (Y x) v := by
    rw [real_inner_comm]; exact ambDeriv_inner_normal (n := n) hY v
  rw [hproj, hcomm]
  module

noncomputable def ambDeriv2
    (Z W : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) : TangentSpace (𝓡 n) x →L[ℝ] E :=
  mvfderiv (𝓡 n) (fun p => ambDeriv (n := n) (⇑Z) p (W p)) x

omit [FiniteDimensional ℝ E] in
@[simp] theorem ambDeriv2_apply
    (Z W : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x) :
    ambDeriv2 (n := n) Z W x v
      = mvfderiv (𝓡 n) (fun p => ambDeriv (n := n) (⇑Z) p (W p)) x v := rfl

omit [FiniteDimensional ℝ E] in
theorem ambDeriv_bracket_symm
    (Z X Y : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1)
    (hDY : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun p => ambDeriv (n := n) (⇑Z) p (Y p)) x)
    (hDX : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun p => ambDeriv (n := n) (⇑Z) p (X p)) x) :
    ambDeriv2 (n := n) Z Y x (X x) - ambDeriv2 (n := n) Z X x (Y x)
      = ambDeriv (n := n) (⇑Z) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x) := by
  simp only [ambDeriv2_apply]
  refine ext_inner_left ℝ fun w => ?_
  have hZdiff : ∀ p : sphere (0 : E) 1,
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n) (⇑Z)) p := fun p =>
    dInclField_mdifferentiableAt (n := n) (Z.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  set gw := embedDeriv (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun (E := E) (n := n) w) with hgwdef
  have hgw : (⇑gw : sphere (0 : E) 1 → ℝ) = fun p => ⟪w, dInclField (n := n) (⇑Z) p⟫ := by
    funext p
    change vectorFieldAction (𝓡 n) (sphere (0 : E) 1) Z (innerCoordFun w) p = _
    simp only [vectorFieldAction]
    rw [show mvfderiv (I := 𝓡 n) (innerCoordFun w) p (Z p)
          = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (innerCoordFun (E := E) (n := n) w) p (Z p) from rfl,
      mfderiv_innerCoordFun, dInclField_apply]
  have hWlevel : ∀ (W : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯),
      (⇑(embedDeriv (𝓡 n) (sphere (0 : E) 1) W gw) : sphere (0 : E) 1 → ℝ)
        = fun p => ⟪w, ambDeriv (n := n) (⇑Z) p (W p)⟫ := by
    intro W
    funext p
    change vectorFieldAction (𝓡 n) (sphere (0 : E) 1) W gw p = _
    simp only [vectorFieldAction]
    rw [hgw, mvfderiv_inner_left w (hZdiff p) (W p), ambDeriv_apply]
  have hsecond : ∀ (V W : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯),
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (fun p => ambDeriv (n := n) (⇑Z) p (W p)) x →
      (embedDeriv (𝓡 n) (sphere (0 : E) 1) V
          (embedDeriv (𝓡 n) (sphere (0 : E) 1) W gw) : sphere (0 : E) 1 → ℝ) x
        = ⟪w, mvfderiv (𝓡 n)
            (fun p => ambDeriv (n := n) (⇑Z) p (W p)) x (V x)⟫ := by
    intro V W hD
    change vectorFieldAction (𝓡 n) (sphere (0 : E) 1) V
      (embedDeriv (𝓡 n) (sphere (0 : E) 1) W gw) x = _
    simp only [vectorFieldAction]
    rw [hWlevel W, mvfderiv_inner_left w hD (V x)]
  have hbr := embedDeriv_mlieBracket (I := 𝓡 n) (M := sphere (0 : E) 1) X Y gw
  have hbrx : (embedDeriv (𝓡 n) (sphere (0 : E) 1)
        (mlieBracketSection (𝓡 n) (sphere (0 : E) 1) X Y) gw : sphere (0 : E) 1 → ℝ) x
      = (embedDeriv (𝓡 n) (sphere (0 : E) 1) X
          (embedDeriv (𝓡 n) (sphere (0 : E) 1) Y gw) : sphere (0 : E) 1 → ℝ) x
        - (embedDeriv (𝓡 n) (sphere (0 : E) 1) Y
            (embedDeriv (𝓡 n) (sphere (0 : E) 1) X gw) : sphere (0 : E) 1 → ℝ) x := by
    have h := DFunLike.congr_fun hbr x
    simpa using h
  have hbrlevel : (embedDeriv (𝓡 n) (sphere (0 : E) 1)
        (mlieBracketSection (𝓡 n) (sphere (0 : E) 1) X Y) gw : sphere (0 : E) 1 → ℝ) x
      = ⟪w, ambDeriv (n := n) (⇑Z) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x)⟫ := by
    rw [hWlevel (mlieBracketSection (𝓡 n) (sphere (0 : E) 1) X Y)]
    rfl
  rw [hbrlevel, hsecond X Y hDY, hsecond Y X hDX] at hbrx
  rw [inner_sub_right]
  exact hbrx.symm

omit [FiniteDimensional ℝ E] in
theorem inner_dIncl_metricCov
    {S : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 n) x} {x : sphere (0 : E) 1}
    (hS : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (S y))) x)
    (v W : TangentSpace (𝓡 n) x) :
    ⟪dIncl (n := n) x (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
      (n := n)) S x v),
        dIncl (n := n) x W⟫
      = ⟪ambDeriv (n := n) S x v, dIncl (n := n) x W⟫ := by
  rw [← projConn_eq_metricCov hS v, dIncl_projConn, ← Submodule.starProjection_apply]
  have hmem : dIncl (n := n) x W ∈ (ℝ ∙ (↑x : E))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := n) x]; exact ⟨W, rfl⟩
  have h0 := Submodule.starProjection_inner_eq_zero (K := (ℝ ∙ (↑x : E))ᗮ)
    (ambDeriv (n := n) S x v) (dIncl (n := n) x W) hmem
  rw [inner_sub_left, sub_eq_zero] at h0
  exact h0.symm

omit [FiniteDimensional ℝ E] in
theorem mdiffAt_inner_left (w : E) {F : sphere (0 : E) 1 → E} {x : sphere (0 : E) 1}
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) F x) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun p => ⟪w, F p⟫) x := by
  have : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, E) (F x)) :=
    inferInstanceAs (InnerProductSpace ℝ E)
  exact ((innerSL ℝ w).hasFDerivAt.hasMFDerivAt.comp x hF.hasMFDerivAt).mdifferentiableAt

omit [FiniteDimensional ℝ E] in
theorem mfderiv_mul_innerCoordFun_of_inner_eq_zero
    (w : E) {φ : sphere (0 : E) 1 → ℝ} {x : sphere (0 : E) 1}
    (hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) φ x) (horth : ⟪w, (↑x : E)⟫ = 0)
    (v : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n)
        (fun p => φ p * (innerCoordFun (E := E) (n := n) w) p) x v
      = φ x * ⟪w, dIncl (n := n) x v⟫ := by
  set ψ : sphere (0 : E) 1 → ℝ := ⇑(innerCoordFun (E := E) (n := n) w) with hψdef
  have hψ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) ψ x :=
    (innerCoordFun (E := E) (n := n) w).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hψx : ψ x = 0 := by
    rw [hψdef]
    change ⟪w, (↑x : E)⟫ = 0
    exact horth
  have hψCLM : mvfderiv (𝓡 n) ψ x = (innerSL ℝ w).comp (dIncl (n := n) x) := by
    ext u
    change mvfderiv (𝓡 n) ψ x u = ⟪w, dIncl (n := n) x u⟫
    rw [hψdef]
    exact mvfderiv_inner_left w
      ((contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero)) u
  change mvfderiv (𝓡 n) (φ * ψ) x v = φ x * ⟪w, dIncl (n := n) x v⟫
  have hprod := congrArg
    (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v) (mvfderiv_mul hφ hψ)
  rw [hprod, hψCLM, hψx, zero_smul, add_zero]
  change φ x • (((innerSL ℝ w).comp (dIncl (n := n) x)) v) = φ x * ⟪w, dIncl (n := n) x v⟫
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem inner_ambDeriv_nested
    (Z Yf : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) (v W : TangentSpace (𝓡 n) x)
    (hD : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun p => ambDeriv (n := n) (⇑Z) p (Yf p)) x) :
    ⟪ambDeriv (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p)) x v,
        dIncl (n := n) x W⟫
      = ⟪dIncl (n := n) x W, ambDeriv2 (n := n) Z Yf x v⟫
        + roundInner (n := n) x (Z x) (Yf x) * ⟪dIncl (n := n) x W, dIncl (n := n) x v⟫ := by
  have hZp : ∀ p, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y ((⇑Z) y))) p := fun p =>
    Z.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : ∀ p, MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n) (⇑Z)) p := fun p =>
    dInclField_mdifferentiableAt (n := n) (hZp p)
  have hYfd : ∀ p, MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n) (⇑Yf)) p := fun p =>
    dInclField_mdifferentiableAt (n := n) (Yf.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hcoeC : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : sphere (0 : E) 1 → E) x :=
    contMDiff_coe_sphere.contMDiffAt
  have hcoeM : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
    hcoeC.mdifferentiableAt (by simp)
  have hAfun : dInclField (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p))
      = fun p => ambDeriv (n := n) (⇑Z) p (Yf p)
          + roundInner (n := n) p (Z p) (Yf p) • (↑p : E) := by
    funext p
    rw [dInclField_apply, ← projConn_eq_metricCov (hZp p) (Yf p),
      ambDeriv_gauss (n := n) (hZp p) (Yf p)]
    module
  have hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun p => roundInner (n := n) p (Z p) (Yf p)) x := by
    have hb : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ)
        (fun p => ⟪dInclField (n := n) (⇑Z) p, dInclField (n := n) (⇑Yf) p⟫) x _ :=
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt
        (dInclField (n := n) (⇑Z) x, dInclField (n := n) (⇑Yf) x)).hasMFDerivAt.comp x
        ((hZd x).hasMFDerivAt.prodMk (hYfd x).hasMFDerivAt)
    have heq : (fun p => roundInner (n := n) p (Z p) (Yf p))
        = fun p => ⟪dInclField (n := n) (⇑Z) p, dInclField (n := n) (⇑Yf) p⟫ := by
      funext p; rw [roundInner_apply]; rfl
    rw [heq]; exact hb.mdifferentiableAt
  have hAd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p)))
          x := by
    rw [hAfun]; exact hD.add (hφ.smul hcoeM)
  have hψ0 : ⟪dIncl (n := n) x W, (↑x : E)⟫ = (0 : ℝ) :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _)
      (by rw [← range_mvfderiv_subtypeVal (n := n) x]; exact ⟨W, rfl⟩)
  rw [ambDeriv_apply]
  rw [real_inner_comm]
  rw [← mvfderiv_inner_left (dIncl (n := n) x W) hAd v]
  have hscal : (fun p => ⟪dIncl (n := n) x W, dInclField (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p)) p⟫)
      = (fun p => ⟪dIncl (n := n) x W, ambDeriv (n := n) (⇑Z) p (Yf p)⟫)
          + (fun p => roundInner (n := n) p (Z p) (Yf p)
              * (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) p) := by
    funext p
    simp only [Pi.add_apply, hAfun, inner_add_right, inner_smul_right]
    rfl
  have hMh1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun p => ⟪dIncl (n := n) x W, ambDeriv (n := n) (⇑Z) p (Yf p)⟫) x :=
    mdiffAt_inner_left (dIncl (n := n) x W) hD
  have hMh2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun p => roundInner (n := n) p (Z p) (Yf p)
        * (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) p) x :=
    hφ.mul ((innerCoordFun (E := E) (n := n)
      (dIncl (n := n) x W)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have h1CLM : mvfderiv (𝓡 n)
      (fun p => ⟪dIncl (n := n) x W, ambDeriv (n := n) (⇑Z) p (Yf p)⟫) x
        = (innerSL ℝ (dIncl (n := n) x W)).comp (ambDeriv2 (n := n) Z Yf x) := by
    ext u
    change mvfderiv (𝓡 n)
        (fun p => ⟪dIncl (n := n) x W, ambDeriv (n := n) (⇑Z) p (Yf p)⟫) x u
          = ⟪dIncl (n := n) x W, ambDeriv2 (n := n) Z Yf x u⟫
    rw [mvfderiv_inner_left (dIncl (n := n) x W) hD u, ← ambDeriv2_apply]
  have hψ0' : (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) x = 0 := by
    change ⟪dIncl (n := n) x W, (↑x : E)⟫ = 0
    exact hψ0
  have hψCLM : mvfderiv (𝓡 n) (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) x
      = (innerSL ℝ (dIncl (n := n) x W)).comp (dIncl (n := n) x) := by
    ext u
    change mvfderiv (𝓡 n) (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) x u
        = ⟪dIncl (n := n) x W, dIncl (n := n) x u⟫
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    have hraw := mfderiv_innerCoordFun
      (E := E) (n := n) (dIncl (n := n) x W) x u
    have h := congrArg
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) x)) hraw
    with_unfolding_all exact h
  have h2CLM : mvfderiv (𝓡 n)
      (fun p => roundInner (n := n) p (Z p) (Yf p)
        * (innerCoordFun (E := E) (n := n) (dIncl (n := n) x W)) p) x
        = (roundInner (n := n) x (Z x) (Yf x))
          • (innerSL ℝ (dIncl (n := n) x W)).comp (dIncl (n := n) x) := by
    change mvfderiv (𝓡 n) ((fun p => roundInner (n := n) p (Z p) (Yf p))
        * ⇑(innerCoordFun (E := E) (n := n) (dIncl (n := n) x W))) x = _
    rw [mvfderiv_mul hφ ((innerCoordFun (E := E) (n := n)
      (dIncl (n := n) x W)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)),
      hψCLM, hψ0', zero_smul, add_zero]
  rw [hscal, mvfderiv_add hMh1 hMh2, h1CLM, h2CLM]
  rfl

omit [FiniteDimensional ℝ E] in
theorem ambDeriv_section_mdiffAt
    (Z Yf : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (fun p => ambDeriv (n := n) (⇑Z) p (Yf p)) x := by
  have hZp : ∀ p, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y ((⇑Z) y))) p := fun p =>
    Z.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hZd : ∀ p, MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n) (⇑Z)) p := fun p =>
    dInclField_mdifferentiableAt (n := n) (hZp p)
  have hYfd : ∀ p, MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n) (⇑Yf)) p := fun p =>
    dInclField_mdifferentiableAt (n := n) (Yf.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  have hcoeC : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : sphere (0 : E) 1 → E) x :=
    contMDiff_coe_sphere.contMDiffAt
  have hcoeM : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x :=
    hcoeC.mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ)
      (fun p => roundInner (n := n) p (Z p) (Yf p)) x := by
    have hb : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ)
        (fun p => ⟪dInclField (n := n) (⇑Z) p, dInclField (n := n) (⇑Yf) p⟫) x _ :=
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt
        (dInclField (n := n) (⇑Z) x, dInclField (n := n) (⇑Yf) x)).hasMFDerivAt.comp x
        ((hZd x).hasMFDerivAt.prodMk (hYfd x).hasMFDerivAt)
    have heq : (fun p => roundInner (n := n) p (Z p) (Yf p))
        = fun p => ⟪dInclField (n := n) (⇑Z) p, dInclField (n := n) (⇑Yf) p⟫ := by
      funext p; rw [roundInner_apply]; rfl
    rw [heq]; exact hb.mdifferentiableAt
  have hAd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (dInclField (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p))) x :=
    dInclField_mdifferentiableAt (n := n)
      ((DifferentialGeometry.Geometry.Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt
        (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E) (n := n)))
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth (roundMetric (E := E)
          (n := n))) Yf Z
          x).mdifferentiableAt
        (by simp))
  have hAfun : dInclField (n := n)
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E)
          (n := n)) (⇑Z) p (Yf p))
      = fun p => ambDeriv (n := n) (⇑Z) p (Yf p)
          + roundInner (n := n) p (Z p) (Yf p) • (↑p : E) := by
    funext p
    rw [dInclField_apply, ← projConn_eq_metricCov (hZp p) (Yf p),
      ambDeriv_gauss (n := n) (hZp p) (Yf p)]
    module
  rw [eq_sub_of_add_eq hAfun.symm]
  exact hAd.sub (hφ.smul hcoeM)

omit [FiniteDimensional ℝ E] in
theorem dIncl_curv_inner
    (Z X Y : Cₛ^∞⟮𝓡 n; EuclideanSpace ℝ (Fin n), (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _)⟯)
    (x : sphere (0 : E) 1) (W : TangentSpace (𝓡 n) x)
    (hDY : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun p => ambDeriv (n := n) (⇑Z) p (Y p)) x)
    (hDX : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E)
      (fun p => ambDeriv (n := n) (⇑Z) p (X p)) x) :
    ⟪dIncl (n := n) x
      (DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
        (DifferentialGeometry.Geometry.Curvature.metricCov (roundMetric (E := E) (n := n))) (⇑X)
          (⇑Y) (⇑Z) x),
        dIncl (n := n) x W⟫
      = roundInner (n := n) x (Z x) (Y x) * ⟪dIncl (n := n) x (X x), dIncl (n := n) x W⟫
        - roundInner (n := n) x (Z x) (X x) * ⟪dIncl (n := n) x (Y x), dIncl (n := n) x W⟫ := by
  set g := roundMetric (E := E) (n := n) with hg
  have hZb : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y ((⇑Z) y))) x :=
    Z.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        ((fun p => DifferentialGeometry.Geometry.Curvature.metricCov g (⇑Z) p (Y p)) y))) x :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt
      (DifferentialGeometry.Geometry.Curvature.metricCov g)
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth g) Y Z
        x).mdifferentiableAt (by simp)
  have hB : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun y => (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y
        ((fun p => DifferentialGeometry.Geometry.Curvature.metricCov g (⇑Z) p (X p)) y))) x :=
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.cov_smooth_apply_contMDiffAt
      (DifferentialGeometry.Geometry.Curvature.metricCov g)
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth g) X Z
        x).mdifferentiableAt (by simp)
  rw [show DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField
        (DifferentialGeometry.Geometry.Curvature.metricCov g) (⇑X) (⇑Y) (⇑Z) x
      = DifferentialGeometry.Geometry.Curvature.metricCov g
        (fun p => DifferentialGeometry.Geometry.Curvature.metricCov g (⇑Z) p (Y p)) x
        (X x)
        - DifferentialGeometry.Geometry.Curvature.metricCov g
          (fun p => DifferentialGeometry.Geometry.Curvature.metricCov g (⇑Z) p (X p)) x
          (Y x)
        - DifferentialGeometry.Geometry.Curvature.metricCov g (⇑Z) x (mlieBracket (𝓡 n) (⇑X)
          (⇑Y) x) from rfl,
    map_sub, map_sub, inner_sub_left, inner_sub_left,
    inner_dIncl_metricCov hA (X x) W, inner_dIncl_metricCov hB (Y x) W,
    inner_dIncl_metricCov hZb (mlieBracket (𝓡 n) (⇑X) (⇑Y) x) W,
    inner_ambDeriv_nested Z Y x (X x) W hDY, inner_ambDeriv_nested Z X x (Y x) W hDX]
  have hflat := ambDeriv_bracket_symm Z X Y x hDY hDX
  have hbr : ⟪dIncl (n := n) x W, ambDeriv2 (n := n) Z Y x (X x)⟫
      - ⟪dIncl (n := n) x W, ambDeriv2 (n := n) Z X x (Y x)⟫
        = ⟪ambDeriv (n := n) (⇑Z) x (mlieBracket (𝓡 n) (⇑X) (⇑Y) x), dIncl (n := n) x W⟫ := by
    rw [← inner_sub_right, hflat, real_inner_comm]
  rw [real_inner_comm (dIncl (n := n) x W) (dIncl (n := n) x (X x)),
    real_inner_comm (dIncl (n := n) x W) (dIncl (n := n) x (Y x))]
  linarith [hbr]

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Sphere/Round/Shape.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/Sphere/ConstCurvature.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Metric Module
open scoped Manifold Topology ContDiff RealInnerProductSpace

open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

omit [NeZero n] in
theorem metricRm04_round_invariant
    (e : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) 1)
    (X Y Z W : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Z W
      = metricRm04StandardAt (roundMetric (E := E) (n := n)) (sphereDiffeo (n := n) e x)
          (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) x X)
          (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) x Y)
          (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) x Z)
          (mfderiv (𝓡 n) (𝓡 n) (sphereDiffeo (n := n) e) x W) := by
  by_cases hn : n = 0
  · subst n
    let : Subsingleton (TangentSpace (𝓡 0) x) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    let : Subsingleton (TangentSpace (𝓡 0) (sphereDiffeo (n := 0) e x)) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    have hX : X = 0 := Subsingleton.elim _ _
    have hY : Y = 0 := Subsingleton.elim _ _
    have hZ : Z = 0 := Subsingleton.elim _ _
    have hW : W = 0 := Subsingleton.elim _ _
    subst X
    subst Y
    subst Z
    subst W
    have hvx : vec4 (I := 𝓡 0) (0 : TangentSpace (𝓡 0) x) 0 0 0 = 0 := by
      funext i
      exact Subsingleton.elim _ _
    have hvy : vec4 (I := 𝓡 0)
        (0 : TangentSpace (𝓡 0) (sphereDiffeo (n := 0) e x)) 0 0 0 = 0 := by
      funext i
      exact Subsingleton.elim _ _
    have hmf : mfderiv (𝓡 0) (𝓡 0) (sphereDiffeo (n := 0) e) x
        (0 : TangentSpace (𝓡 0) x) = 0 :=
      (mfderiv (𝓡 0) (𝓡 0) (sphereDiffeo (n := 0) e) x).map_zero
    unfold metricRm04StandardAt tensor04StandardAt
    rw [hmf, hvx, hvy]
    exact ((metricRm04At (I := 𝓡 0) (M := sphere (0 : E) 1)
      (roundMetric (E := E) (n := 0)) x).map_coord_zero 0 rfl).trans
        ((metricRm04At (I := 𝓡 0) (M := sphere (0 : E) 1)
          (roundMetric (E := E) (n := 0)) (sphereDiffeo (n := 0) e x)).map_coord_zero 0 rfl).symm
  · let : NeZero n := ⟨hn⟩
    have : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [finrank_euclideanSpace_fin]
      infer_instance
    have : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) ((∞ : WithTop ℕ∞) + 1) (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have h := metricRm04Standard_pullback (roundMetric (E := E) (n := n))
      (sphereDiffeo (n := n) e) x X Y Z W
    rwa [pullbackMetric_round_eq] at h

omit [NeZero n] in
omit [FiniteDimensional ℝ E] in
theorem roundMetric_sec_value (x : sphere (0 : E) 1) (X Y : TangentSpace (𝓡 n) x) :
    metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Y X
      = (roundMetric (E := E) (n := n)).inner x X X * (roundMetric (E := E) (n := n)).inner x Y Y
        - (roundMetric (E := E) (n := n)).inner x X Y * (roundMetric (E := E) (n := n)).inner x X
          Y := by
  have : IsManifold (𝓡 n) ∞ (sphere (0 : E) 1) :=
    EuclideanSpace.instIsManifoldSphere.of_le le_top
  obtain ⟨Xc, hXc, hXcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := 𝓡 n) x X
  obtain ⟨Yc, hYc, hYcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := 𝓡 n) x Y
  rw [metricRm04StandardAt_apply,
    show metricRm04At (roundMetric (E := E) (n := n)) x
        = riemannCurvature04At (roundMetric (E := E) (n := n))
            (metricCov (roundMetric (E := E) (n := n)))
            (metricCov_smooth (roundMetric (E := E) (n := n))) x from rfl,
    riemannCurvature04At_apply_const,
    show DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField (metricCov (roundMetric (E := E) (n := n)))
          (CovariantDerivative.tangentConstAt x X) (CovariantDerivative.tangentConstAt x Y)
          (CovariantDerivative.tangentConstAt x Y) x
        = DifferentialGeometry.Geometry.Curvature.connectionRiemannCurvatureField (metricCov (roundMetric (E := E) (n := n)))
            (⇑Xc) (⇑Yc) (⇑Yc) x from by
        exact connectionRiemannCurvatureField_eq_smooth_of_eventuallyEq_tangentConst
          (metricCov (roundMetric (E := E) (n := n)))
          (metricCov_smooth (roundMetric (E := E) (n := n))) X Y Y Xc Yc Yc hXc hYc hYc,
    roundMetric_inner, real_inner_comm,
    dIncl_curv_inner Yc Xc Yc x X
      (ambDeriv_section_mdiffAt Yc Yc x) (ambDeriv_section_mdiffAt Yc Xc x),
    hXcx, hYcx]
  simp only [roundInner_apply, roundMetric_inner,
    real_inner_comm (dIncl (n := n) x Y) (dIncl (n := n) x X)]
  ring

omit [NeZero n]
  [FiniteDimensional ℝ E] in
theorem roundMetric_constPosSec :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : sphere (0 : E) 1) (X Y : TangentSpace (𝓡 n) x),
      metricRm04StandardAt (roundMetric (E := E) (n := n)) x X Y Y X
        = c * ((roundMetric (E := E) (n := n)).inner x X X * (roundMetric (E := E) (n := n)).inner x
          Y Y
            - (roundMetric (E := E) (n := n)).inner x X Y * (roundMetric (E := E) (n := n)).inner x
              X Y) :=
  ⟨1, one_pos, fun x X Y => by rw [one_mul]; exact roundMetric_sec_value x X Y⟩

private instance sphereModel_neZero :
    NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

omit [NeZero n] [FiniteDimensional ℝ E] in
theorem round_riemann_one (x : sphere (0 : E) 1)
    (X Y Z : TangentSpace (𝓡 n) x) :
    riemannOp (LeviCivita (I := 𝓡 n) (roundMetric (E := E) (n := n))) x X Y Z =
      (roundMetric (E := E) (n := n)).inner x Y Z • X -
        (roundMetric (E := E) (n := n)).inner x X Z • Y := by
  by_cases hn : n = 0
  · subst n
    let : Subsingleton (TangentSpace (𝓡 0) x) := by
      change Subsingleton (EuclideanSpace ℝ (Fin 0))
      infer_instance
    have hX : X = 0 := Subsingleton.elim _ _
    have hY : Y = 0 := Subsingleton.elim _ _
    have hZ : Z = 0 := Subsingleton.elim _ _
    subst X
    subst Y
    subst Z
    simp
  · let : NeZero n := ⟨hn⟩
    have : IsManifold (𝓡 n) 1 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) 2 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) 3 (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have : IsManifold (𝓡 n) ((∞ : WithTop ℕ∞) + 1) (sphere (0 : E) 1) :=
      EuclideanSpace.instIsManifoldSphere.of_le le_top
    have hRm :
        ∀ A B C D : TangentSpace (𝓡 n) x,
          metricRm04StandardAt (roundMetric (E := E) (n := n)) x A B C D =
            1 * ((roundMetric (E := E) (n := n)).inner x B C *
                (roundMetric (E := E) (n := n)).inner x A D -
              (roundMetric (E := E) (n := n)).inner x A C *
                (roundMetric (E := E) (n := n)).inner x B D) := by
      exact metricRm_of_sec (I := 𝓡 n)
        (M := sphere (0 : E) 1) (roundMetric (E := E) (n := n)) x 1
          (fun A B => by
            simpa only [one_mul] using roundMetric_sec_value (E := E) (n := n) x A B)
    simpa only [one_smul] using
      riemannOp_of_rm (I := 𝓡 n)
        (M := sphere (0 : E) 1) (roundMetric (E := E) (n := n)) x 1 hRm X Y Z

omit [FiniteDimensional ℝ E] in
theorem roundMetric_ricciTensor
    (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor (I := 𝓡 n) (roundMetric (E := E) (n := n)) x v w =
      ((n : ℝ) - 1) * (roundMetric (E := E) (n := n)).inner x v w := by
  have h := Curvature.ricci_of_op (I := 𝓡 n)
    (roundMetric (E := E) (n := n)) x 1
    (fun X Y Z => by
      simpa using round_riemann_one (E := E) (n := n) x X Y Z)
    v w
  simpa [finrank_euclideanSpace_fin] using h

end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/Sphere/ConstCurvature.lean ======
