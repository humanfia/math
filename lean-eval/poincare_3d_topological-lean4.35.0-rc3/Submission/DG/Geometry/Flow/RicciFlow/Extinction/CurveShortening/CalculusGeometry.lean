-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ConnectionForm/Curvature.lean, DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/OpenImmersion.lean, DifferentialGeometry/Geometry/Submanifold/Gauss.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CalculusGeometry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Submission.DG.Topology.Manifold.OpenSubtype
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Curvature.Metric.Defs
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise
import Submission.DG.Geometry.Curvature.Coordinates.ChristoffelContraction
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.MetricCompatibility
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Submission.DG.Analysis.Calculus.Sard
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import Submission.DG.Geometry.Curve.Reparametrization
import Submission.DG.Geometry.Comparison.Variation.Covariant.TwoParameterFields

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ConnectionForm/Curvature.lean ======
section


noncomputable section

open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def connectionFormCovDeriv (A : V → V →L[ℝ] E →L[ℝ] E)
    (s : V → E) (X : V) (x : V) : E :=
  fderiv ℝ s x X + A x X (s x)

def connectionFormCurvature (A : V → V →L[ℝ] E →L[ℝ] E)
    (x : V) (X Y : V) (u : E) : E :=
  fderiv ℝ A x X Y u - fderiv ℝ A x Y X u +
    A x X (A x Y u) - A x Y (A x X u)

private theorem fderiv_apply_const {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : V → F →L[ℝ] G} {x : V} (hL : DifferentiableAt ℝ L x)
    (u : F) (X : V) :
    fderiv ℝ (fun y => L y u) x X = fderiv ℝ L x X u := by
  have h := (hL.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).fderiv
  rw [h]
  simp

private theorem connectionFormCovDeriv_iterated
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormCovDeriv A (connectionFormCovDeriv A s Y) X x =
      fderiv ℝ (fderiv ℝ s) x X Y +
        fderiv ℝ A x X Y (s x) + A x Y (fderiv ℝ s x X) +
        A x X (fderiv ℝ s x Y + A x Y (s x)) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hAs : DifferentiableAt ℝ (fun y => A y Y (s y)) x :=
    (hA.clm_apply (differentiableAt_const Y)).clm_apply
      (hs.differentiableAt (by norm_num))
  have hAderiv := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hs.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  unfold connectionFormCovDeriv
  rw [fderiv_fun_add (hds.clm_apply (differentiableAt_const Y)) hAs,
    add_apply, fderiv_apply_const hds Y X, hAderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel_nf

theorem connectionFormCovDeriv_commutator
    {A : V → V →L[ℝ] E →L[ℝ] E} {s : V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    connectionFormCovDeriv A (connectionFormCovDeriv A s Y) X x -
      connectionFormCovDeriv A (connectionFormCovDeriv A s X) Y x =
        connectionFormCurvature A x X Y (s x) := by
  rw [connectionFormCovDeriv_iterated hA hs X Y,
    connectionFormCovDeriv_iterated hA hs Y X,
    (hs.isSymmSndFDerivAt (by norm_num)).eq X Y]
  simp only [connectionFormCurvature, map_add]
  abel_nf

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def bundleMapCovDeriv (A : V → V →L[ℝ] E →L[ℝ] E)
    (C : V → V →L[ℝ] W →L[ℝ] W) (J : V → E →L[ℝ] W)
    (x : V) (X : V) (u : E) : W :=
  fderiv ℝ J x X u + C x X (J x u) - J x (A x X u)

private theorem connectionFormCovDeriv_inner
    {C : V → V →L[ℝ] W →L[ℝ] W} {G : V → W →L[ℝ] W →L[ℝ] ℝ}
    {s t : V → W} {x : V} (hG : DifferentiableAt ℝ G x)
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t x) (X : V)
    (hcompat : ∀ u v, fderiv ℝ G x X u v =
      G x (C x X u) v + G x u (C x X v)) :
    fderiv ℝ (fun y => G y (s y) (t y)) x X =
      G x (connectionFormCovDeriv C s X x) (t x) +
        G x (s x) (connectionFormCovDeriv C t X x) := by
  rw [((hG.hasFDerivAt.clm_apply hs.hasFDerivAt).clm_apply ht.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hcompat, connectionFormCovDeriv, map_add]
  ring

theorem connectionFormCovDeriv_inner_eq_neg_of_orthogonal
    {C : V → V →L[ℝ] W →L[ℝ] W} {G : V → W →L[ℝ] W →L[ℝ] ℝ}
    {s t : V → W} {x : V} (hG : DifferentiableAt ℝ G x)
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t x) (X : V)
    (hcompat : ∀ u v, fderiv ℝ G x X u v =
      G x (C x X u) v + G x u (C x X v))
    (horth : ∀ᶠ y in 𝓝 x, G y (s y) (t y) = 0) :
    G x (connectionFormCovDeriv C s X x) (t x) =
      -G x (s x) (connectionFormCovDeriv C t X x) := by
  have hd := connectionFormCovDeriv_inner hG hs ht X hcompat
  have hz : fderiv ℝ (fun y => G y (s y) (t y)) x = 0 :=
    (show (fun y => G y (s y) (t y)) =ᶠ[𝓝 x] (fun _ => 0) from horth).fderiv_eq.trans
      (fderiv_const_apply (0 : ℝ))
  rw [hz, zero_apply] at hd
  linarith only [hd]

private theorem bundleMapCovDeriv_differentiableAt
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x) (X : V) (u : E) :
    DifferentiableAt ℝ (fun y => bundleMapCovDeriv A C J y X u) x := by
  have hJ' := hJ.differentiableAt (by norm_num)
  have hdJ := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (((hdJ.clm_apply (differentiableAt_const X)).clm_apply
    (differentiableAt_const u)).add
    ((hC.clm_apply (differentiableAt_const X)).clm_apply
      (hJ'.clm_apply (differentiableAt_const u)))).sub
        (hJ'.clm_apply ((hA.clm_apply (differentiableAt_const X)).clm_apply
          (differentiableAt_const u)))

private theorem fderiv_bundleMapCovDeriv
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x) (X Y : V) (u : E) :
    fderiv ℝ (fun y => bundleMapCovDeriv A C J y Y u) x X =
      fderiv ℝ (fderiv ℝ J) x X Y u +
        fderiv ℝ C x X Y (J x u) + C x Y (fderiv ℝ J x X u) -
        (fderiv ℝ J x X (A x Y u) + J x (fderiv ℝ A x X Y u)) := by
  have hJ' := hJ.differentiableAt (by norm_num)
  have hdJ := (hJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hCJ := ((hC.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hJ'.hasFDerivAt.clm_apply (hasFDerivAt_const u x)))
  have hJA := hJ'.hasFDerivAt.clm_apply
    ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
      (hasFDerivAt_const u x))
  have hdJJ := (hdJ.hasFDerivAt.clm_apply (hasFDerivAt_const Y x)).clm_apply
    (hasFDerivAt_const u x)
  rw [show (fun y => bundleMapCovDeriv A C J y Y u) =
    (fun y => fderiv ℝ J y Y u + C y Y (J y u) - J y (A y Y u)) from rfl,
    ((hdJJ.fun_add hCJ).fun_sub hJA).fderiv]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero]
  abel_nf

private theorem bundleMapCovDeriv_curvature
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x) (X Y : V) (u : E) :
    connectionFormCurvature C x X Y (J x u) =
      J x (connectionFormCurvature A x X Y u) +
        bundleMapCovDeriv A C J x X (A x Y u) -
        bundleMapCovDeriv A C J x Y (A x X u) +
        connectionFormCovDeriv C (fun y => bundleMapCovDeriv A C J y Y u) X x -
        connectionFormCovDeriv C (fun y => bundleMapCovDeriv A C J y X u) Y x := by
  simp only [connectionFormCovDeriv]
  rw [fderiv_bundleMapCovDeriv hA hC hJ X Y u, fderiv_bundleMapCovDeriv hA hC hJ Y X u]
  simp only [bundleMapCovDeriv, connectionFormCurvature, map_add, map_sub]
  rw [(hJ.isSymmSndFDerivAt (by norm_num)).eq X Y]
  abel_nf

theorem gauss_equation_connection_forms
    {A : V → V →L[ℝ] E →L[ℝ] E} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → E →L[ℝ] W} {G : V → W →L[ℝ] W →L[ℝ] ℝ} {x : V}
    (hA : DifferentiableAt ℝ A x) (hC : DifferentiableAt ℝ C x)
    (hJ : ContDiffAt ℝ 2 J x) (hG : DifferentiableAt ℝ G x)
    (hsymm : ∀ u v, G x u v = G x v u)
    (hcompat : ∀ X u v, fderiv ℝ G x X u v =
      G x (C x X u) v + G x u (C x X v))
    (horth : ∀ᶠ y in 𝓝 x, ∀ X u v,
      G y (bundleMapCovDeriv A C J y X u) (J y v) = 0)
    (X Y : V) (u v : E) :
    G x (J x (connectionFormCurvature A x X Y u)) (J x v) =
      G x (connectionFormCurvature C x X Y (J x u)) (J x v) +
        G x (bundleMapCovDeriv A C J x X v) (bundleMapCovDeriv A C J x Y u) -
        G x (bundleMapCovDeriv A C J x X u) (bundleMapCovDeriv A C J x Y v) := by
  have ho := horth.self_of_nhds
  have hJ' := hJ.differentiableAt (by norm_num)
  have hD (a b : V) :
      G x (connectionFormCovDeriv C (fun y => bundleMapCovDeriv A C J y b u) a x)
        (J x v) =
      -G x (bundleMapCovDeriv A C J x b u) (bundleMapCovDeriv A C J x a v) := by
    have hd := connectionFormCovDeriv_inner_eq_neg_of_orthogonal hG
      (bundleMapCovDeriv_differentiableAt hA hC hJ b u)
      (hJ'.clm_apply (differentiableAt_const v)) a (hcompat a)
      (horth.mono fun y hy => hy b u v)
    have hsplit : connectionFormCovDeriv C (fun y => J y v) a x =
        bundleMapCovDeriv A C J x a v + J x (A x a v) := by
      rw [connectionFormCovDeriv, fderiv_apply_const hJ' v a, bundleMapCovDeriv]
      abel_nf
    rw [hsplit, map_add, ho, add_zero] at hd
    exact hd
  have hc := congrArg (fun w => G x w (J x v))
    (bundleMapCovDeriv_curvature hA hC hJ X Y u)
  simp only [map_add, map_sub, add_apply,
    sub_apply, ho, add_zero, sub_zero, hD] at hc
  rw [hsymm (bundleMapCovDeriv A C J x Y u) (bundleMapCovDeriv A C J x X v)] at hc
  linarith only [hc]

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

variable {V E W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def pullbackConnectionForm (C : E → E →L[ℝ] W →L[ℝ] W) (F : V → E)
    (x : V) : V →L[ℝ] W →L[ℝ] W :=
  (C (F x)).comp (fderiv ℝ F x)

private theorem fderiv_pullbackConnectionForm
    {C : E → E →L[ℝ] W →L[ℝ] W} {F : V → E} {x : V}
    (hC : DifferentiableAt ℝ C (F x)) (hF : ContDiffAt ℝ 2 F x)
    (X Y : V) (u : W) :
    fderiv ℝ (pullbackConnectionForm C F) x X Y u =
      fderiv ℝ C (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) u +
        C (F x) (fderiv ℝ (fderiv ℝ F) x X Y) u := by
  have hF' := hF.differentiableAt (by norm_num)
  have hdF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := (hC.hasFDerivAt.comp x hF'.hasFDerivAt).clm_comp hdF.hasFDerivAt
  simp only [Function.comp_apply] at hc
  rw [show pullbackConnectionForm C F =
    (fun y => (C (F y)).comp (fderiv ℝ F y)) from rfl, hc.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  abel_nf

theorem connectionFormCurvature_pullback
    {C : E → E →L[ℝ] W →L[ℝ] W} {F : V → E} {x : V}
    (hC : DifferentiableAt ℝ C (F x)) (hF : ContDiffAt ℝ 2 F x)
    (X Y : V) (u : W) :
    connectionFormCurvature (pullbackConnectionForm C F) x X Y u =
      connectionFormCurvature C (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) u := by
  rw [connectionFormCurvature,
    fderiv_pullbackConnectionForm hC hF X Y u,
    fderiv_pullbackConnectionForm hC hF Y X u,
    (hF.isSymmSndFDerivAt (by norm_num)).eq X Y]
  simp only [pullbackConnectionForm, ContinuousLinearMap.comp_apply, connectionFormCurvature]
  abel_nf

end DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Connection

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem bundleMapCovDeriv_pair_sum
    {A : V → V →L[ℝ] V →L[ℝ] V} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → V →L[ℝ] W} {G : V → W →L[ℝ] W →L[ℝ] ℝ}
    {H : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hJ : DifferentiableAt ℝ J x) (hG : DifferentiableAt ℝ G x)
    (hH : DifferentiableAt ℝ H x)
    (hcompatG : ∀ X u v, fderiv ℝ G x X u v =
      G x (C x X u) v + G x u (C x X v))
    (hcompatH : ∀ X Y Z, fderiv ℝ H x X Y Z =
      H x (A x X Y) Z + H x Y (A x X Z))
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v, G y (J y u) (J y v) = H y u v)
    (X Y Z : V) :
    G x (bundleMapCovDeriv A C J x X Y) (J x Z) +
      G x (J x Y) (bundleMapCovDeriv A C J x X Z) = 0 := by
  have hdG := connectionFormCovDeriv_inner hG
    (hJ.clm_apply (differentiableAt_const Y))
    (hJ.clm_apply (differentiableAt_const Z)) X (hcompatG X)
  have he : (fun y => G y (J y Y) (J y Z)) =ᶠ[𝓝 x] (fun y => H y Y Z) :=
    hmetric.mono fun y hy => hy Y Z
  have hdH : fderiv ℝ (fun y => H y Y Z) x X = fderiv ℝ H x X Y Z := by
    rw [fderiv_apply_const (hH.clm_apply (differentiableAt_const Y)) Z X]
    rw [fderiv_apply_const hH Y X]
  have hsplit (u : V) : connectionFormCovDeriv C (fun y => J y u) X x =
      bundleMapCovDeriv A C J x X u + J x (A x X u) := by
    rw [connectionFormCovDeriv, fderiv_apply_const hJ u X, bundleMapCovDeriv]
    abel_nf
  rw [he.fderiv_eq, hdH, hcompatH, hsplit, hsplit] at hdG
  simp only [map_add, add_apply, hmetric.self_of_nhds] at hdG
  linarith only [hdG]

theorem bundleMapCovDeriv_orthogonal_of_symmetric
    {A : V → V →L[ℝ] V →L[ℝ] V} {C : V → V →L[ℝ] W →L[ℝ] W}
    {J : V → V →L[ℝ] W} {G : V → W →L[ℝ] W →L[ℝ] ℝ}
    {H : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}
    (hJ : DifferentiableAt ℝ J x) (hG : DifferentiableAt ℝ G x)
    (hH : DifferentiableAt ℝ H x)
    (hsymmG : ∀ u v, G x u v = G x v u)
    (hcompatG : ∀ X u v, fderiv ℝ G x X u v =
      G x (C x X u) v + G x u (C x X v))
    (hcompatH : ∀ X Y Z, fderiv ℝ H x X Y Z =
      H x (A x X Y) Z + H x Y (A x X Z))
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v, G y (J y u) (J y v) = H y u v)
    (hsymm : ∀ X Y, bundleMapCovDeriv A C J x X Y = bundleMapCovDeriv A C J x Y X)
    (X Y Z : V) : G x (bundleMapCovDeriv A C J x X Y) (J x Z) = 0 := by
  have h1 := bundleMapCovDeriv_pair_sum hJ hG hH hcompatG hcompatH hmetric X Y Z
  have h2 := bundleMapCovDeriv_pair_sum hJ hG hH hcompatG hcompatH hmetric Y X Z
  have h3 := bundleMapCovDeriv_pair_sum hJ hG hH hcompatG hcompatH hmetric Z X Y
  rw [hsymmG (J x Y)] at h1
  rw [hsymm Y X, hsymmG (J x X)] at h2
  rw [hsymm Z X, hsymm Z Y, hsymmG (J x X)] at h3
  linarith only [h1, h2, h3]

theorem bundleMapCovDeriv_fderiv_symmetric
    {A : V → V →L[ℝ] V →L[ℝ] V} {C : W → W →L[ℝ] W →L[ℝ] W}
    {F : V → W} {x : V} (hF : ContDiffAt ℝ 2 F x)
    (hA : ∀ X Y, A x X Y = A x Y X)
    (hC : ∀ u v, C (F x) u v = C (F x) v u) (X Y : V) :
    bundleMapCovDeriv A (pullbackConnectionForm C F) (fderiv ℝ F) x X Y =
      bundleMapCovDeriv A (pullbackConnectionForm C F) (fderiv ℝ F) x Y X := by
  simp only [bundleMapCovDeriv, pullbackConnectionForm, ContinuousLinearMap.comp_apply]
  rw [(hF.isSymmSndFDerivAt (by norm_num)).eq X Y, hA X Y,
    hC (fderiv ℝ F x X) (fderiv ℝ F x Y)]

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ConnectionForm/Curvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/OpenImmersion.lean ======
section


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Bundle Function Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def immersionSecondFundamental {m : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U)
    (x : U) (X Y : EuclideanSpace ℝ (Fin m)) : TangentSpace I (F x) := by
  have a : TangentSpace I (F x) := by
    simpa only [zero_smul, add_zero] using
      covDerivAlong g (fun t : ℝ => F ((x : EuclideanSpace ℝ (Fin m)) + t • X))
        (fun t => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F
          ((x : EuclideanSpace ℝ (Fin m)) + t • X) Y) 0
  exact a - mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x
    ((metricCov h) (fun _ : U => Y) x X)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem trivToE_self_eq_id (x : M) (v : TangentSpace I x) :
    trivToE (I := I) x x v = v := by
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
    (x₀ := x) (x := x) (mem_chart_source H x), mfderiv_extChartAt_self]
  rfl

omit [FiniteDimensional ℝ E] in
theorem trivToE_mfderiv_eq_fderiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → M} {z : A} (hF : MDifferentiableAt 𝓘(ℝ, A) I F z) {p : M}
    (hp : F z ∈ (chartAt H p).source) (w : A) :
    trivToE (I := I) p (F z) (mfderiv 𝓘(ℝ, A) I F z w)
      = fderiv ℝ ((extChartAt I p) ∘ F) z w := by
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, A)) (I' := I) (I'' := 𝓘(ℝ, E)) (x := z)
    (f := F) (g := (↑(extChartAt I p) : M → E)) (mdifferentiableAt_extChartAt (I := I) hp) hF w
  rw [mfderiv_eq_fderiv] at hcomp
  have hw := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p (F z))) hcomp
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
    (x₀ := p) (x := F z) hp]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using! hw.symm

theorem covDerivAlong_sourcePartial_chart (g : SmoothRiemannianMetric I M)
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → M} {s : Set A} (hs : IsOpen s) (hF : ContMDiffOn 𝓘(ℝ, A) I ∞ F s)
    {x : A} (hx : x ∈ s) (X Y : A) :
    (trivToE (I := I) (F x) (F x))
        (covDerivAlong (I := I) g (fun t : ℝ => F (x + t • X))
          (fun t => mfderiv 𝓘(ℝ, A) I F (x + t • X) Y) 0)
      = fderiv ℝ (fun q => fderiv ℝ ((extChartAt I (F x)) ∘ F) q Y) x X +
        chartChristoffelContraction (I := I) g (F x)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x X)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x Y)
          (extChartAt I (F x) (F x)) := by
  classical
  have hFx : ContMDiffAt 𝓘(ℝ, A) I ∞ F x := (hF x hx).contMDiffAt (hs.mem_nhds hx)
  have hFc : ContDiffAt ℝ 2 ((extChartAt I (F x)) ∘ F) x :=
    (((contMDiffAt_extChartAt (I := I) (x := F x)).comp x hFx).contDiffAt).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hrepnear : (fun q => trivToE (I := I) (F x) (F q) (mfderiv 𝓘(ℝ, A) I F q Y))
      =ᶠ[𝓝 x] (fun q => fderiv ℝ ((extChartAt I (F x)) ∘ F) q Y) := by
    filter_upwards [hs.mem_nhds hx, hFx.continuousAt
      ((chartAt H (F x)).open_source.mem_nhds (mem_chart_source H (F x)))] with q hq hchart
    exact trivToE_mfderiv_eq_fderiv (I := I)
      (((hF q hq).contMDiffAt (hs.mem_nhds hq)).mdifferentiableAt (by simp)) hchart Y
  let line : ℝ → A := fun t => x + t • X
  have hl0 : line 0 = x := by simp [line]
  have hl : HasDerivAt line X 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add x
  have ht : Tendsto line (𝓝 0) (𝓝 x) := by
    have h := hl.continuousAt
    change Tendsto line (𝓝 0) (𝓝 (line 0)) at h
    rwa [hl0] at h
  have hrep : chartRepAt (I := I) (F ∘ line)
      (fun t => mfderiv 𝓘(ℝ, A) I F (line t) Y) 0
      =ᶠ[𝓝 0] (fun t => fderiv ℝ ((extChartAt I (F x)) ∘ F) (line t) Y) := by
    filter_upwards [ht.eventually hrepnear] with t hq
    simpa only [chartRepAt_apply, Function.comp_apply, hl0] using hq
  have hdpartial : DifferentiableAt ℝ (fun q => fderiv ℝ ((extChartAt I (F x)) ∘ F) q Y) x :=
    ((hFc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hrepderiv :=
    (hdpartial.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hl hl0.symm).congr_of_eventuallyEq hrep
  have hcurvederiv : HasDerivAt (chartCurve (I := I) (F x) (F ∘ line))
      (fderiv ℝ ((extChartAt I (F x)) ∘ F) x X) 0 := by
    have h2 : HasDerivAt (((extChartAt I (F x)) ∘ F) ∘ line)
        (fderiv ℝ ((extChartAt I (F x)) ∘ F) x X) 0 :=
      (hFc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hl hl0.symm
    have hfun : chartCurve (I := I) (F x) (F ∘ line) = ((extChartAt I (F x)) ∘ F) ∘ line := by
      funext t
      rw [chartCurve_def]
      rfl
    rw [hfun]
    exact h2
  have hcov := covDerivAlong_chartCoord (I := I) g (F ∘ line)
    (fun t => mfderiv 𝓘(ℝ, A) I F (line t) Y) 0
  rw [chartCovDerivAlong_def, hrepderiv.deriv, hrep.eq_of_nhds] at hcov
  rw [show (fun t : ℝ => F (x + t • X)) = (F ∘ line) from rfl]
  rw [show (F ∘ line) 0 = F x from by rw [Function.comp_apply, hl0]] at hcov
  refine hcov.trans ?_
  simp only [hl0]
  rw [hcurvederiv.deriv]
  simp only [hl0, chartCurve_def, Function.comp_apply]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

variable {m : ℕ}
variable (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))

private theorem chartAt_modelSpace_source (y : EuclideanSpace ℝ (Fin m)) :
    (chartAt (EuclideanSpace ℝ (Fin m)) y).source = Set.univ := by
  rw [chartAt_self_eq]
  rfl

private theorem chartAt_modelSpace_apply (y z : EuclideanSpace ℝ (Fin m)) :
    (chartAt (EuclideanSpace ℝ (Fin m)) y) z = z := by
  rw [chartAt_self_eq]
  rfl

private theorem opens_chart_eq (x : U) :
    (chartAt (M := U) (EuclideanSpace ℝ (Fin m)) x : OpenPartialHomeomorph U
        (EuclideanSpace ℝ (Fin m))) =
      ((chartAt (EuclideanSpace ℝ (Fin m)) (Subtype.val x)).subtypeRestr ⟨x⟩ :
        OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin m))) :=
  TopologicalSpace.Opens.chartAt_eq

private theorem opens_chart_source_mem (x p : U) :
    p ∈ (chartAt (M := U) (EuclideanSpace ℝ (Fin m)) x : OpenPartialHomeomorph U
      (EuclideanSpace ℝ (Fin m))).source := by
  rw [opens_chart_eq U x, OpenPartialHomeomorph.subtypeRestr_source,
    chartAt_modelSpace_source]
  trivial

private theorem opens_chart_apply (x p : U) :
    ((chartAt (M := U) (EuclideanSpace ℝ (Fin m)) x : OpenPartialHomeomorph U
      (EuclideanSpace ℝ (Fin m))) p) = (Subtype.val p : EuclideanSpace ℝ (Fin m)) := by
  rw [opens_chart_eq U x, OpenPartialHomeomorph.subtypeRestr_coe]
  exact chartAt_modelSpace_apply (Subtype.val x) (Subtype.val p)

private theorem extChartAt_opens_apply (x p : U) :
    extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x p
      = (Subtype.val p : EuclideanSpace ℝ (Fin m)) := by
  rw [extChartAt_coe]
  simpa only [Function.comp_apply, modelWithCornersSelf_coe, id_eq] using opens_chart_apply U x p

theorem trivToE_opens (x p : U) (w : EuclideanSpace ℝ (Fin m)) :
    trivToE (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) x p w = w := by
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) (x₀ := x) (x := p)
    (opens_chart_source_mem U x p)]
  have hfun : (⇑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x) : U →
      EuclideanSpace ℝ (Fin m)) = Subtype.val :=
    funext fun q => extChartAt_opens_apply U x q
  rw [hfun, mfderiv_subtype_val]
  rfl

theorem trivFromE_opens (x p : U) (w : EuclideanSpace ℝ (Fin m)) :
    trivFromE (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) x p w = w := by
  have hmem : p ∈ (trivializationAt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (M := U) (x := x)]
    exact opens_chart_source_mem U x p
  have h := trivToE_trivFromE (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x hmem w
  simpa only [trivToE_opens U x p] using h

private theorem chartESectionRepr_const (x : U) (Y : EuclideanSpace ℝ (Fin m)) :
    chartESectionRepr (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) x
      (fun _ : U => Y) = fun _ : U => Y := by
  funext p
  rw [chartE_section_repr_eq_trivToE]
  exact trivToE_opens U x p Y

private theorem mdifferentiableAt_const_section (x : U) (Y : EuclideanSpace ℝ (Fin m)) :
    MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))).tangent
      (fun p : U => (⟨p, Y⟩ : TangentBundle (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) U)) x := by
  have h := mdifferentiableAt_tangentConstAt_self (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
    (M := U) x (Y : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards with p
  have hpt : tangentConstAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x
      (Y : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x) p = Y := by
    rw [tangentConstAt_apply, TensorLieDeriv.tangentConstInChart_apply,
      trivToE_opens U x x Y, trivFromE_opens U x p Y]
  rw [hpt]

theorem metricCov_const_eq_chartChristoffel
    (h : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) U) (x : U)
    (X Y : EuclideanSpace ℝ (Fin m)) :
    (metricCov (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) h (fun _ : U => Y) x) X
      = chartChristoffelContraction (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x X Y
          (Subtype.val x) := by
  have hzgood : x ∈ chartLeviCivitaGoodSet (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x :=
    self_mem_chartLeviCivitaGoodSet x
  rw [show (metricCov (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) h) =
      LeviCivita (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) h from rfl]
  rw [LeviCivita_chart_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x hzgood
    (mdifferentiableAt_const_section U x Y) X]
  rw [chartLeviCivita_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x
    (fun _ : U => Y) hzgood X]
  rw [chartESectionRepr_const U x Y]
  rw [show ((fun _ : U => Y) ∘ (⇑(extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x).symm)) =
      (fun _ : EuclideanSpace ℝ (Fin m) => Y) from rfl]
  rw [fderiv_const_apply, zero_apply, zero_add]
  rw [correction_eq_contr]
  have hX : (trivToE (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) x x)
      (X : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x) = X := trivToE_opens U x x X
  rw [hX, extChartAt_opens_apply U x x]
  exact trivFromE_opens U x x (chartChristoffelContraction
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x X Y (Subtype.val x))

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem immersionSecondFundamental_chartCoord
    {m : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M)
    (hF : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ F U)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U)
    (x : U) (X Y : EuclideanSpace ℝ (Fin m)) :
    (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
        (immersionSecondFundamental U F g h x X Y)
      = fderiv ℝ (fun q => fderiv ℝ ((extChartAt I (F x)) ∘ F) q Y) x X +
        chartChristoffelContraction (I := I) g (F x)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x X)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x Y)
          (extChartAt I (F x) (F x)) -
        (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x
            (chartChristoffelContraction (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x X Y
              (Subtype.val x))) := by
  have hcov := covDerivAlong_sourcePartial_chart (I := I) g U.2 hF x.2 X Y
  have hsrc := metricCov_const_eq_chartChristoffel U h x X Y
  have hvl : (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
      (covDerivAlong (I := I) g (fun t : ℝ => F ((x : EuclideanSpace ℝ (Fin m)) + t • X))
        (fun t => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F
          ((x : EuclideanSpace ℝ (Fin m)) + t • X) Y) 0)
      = (trivToE (I := I) (F x) (F x))
        (covDerivAlong (I := I) g (fun t : ℝ => F ((x : EuclideanSpace ℝ (Fin m)) + t • X))
          (fun t => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F
            ((x : EuclideanSpace ℝ (Fin m)) + t • X) Y) 0) :=
    (trivToE_self_eq_id (I := I) (F x) _).symm
  have hmap : (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
      (immersionSecondFundamental U F g h x X Y)
      = (trivToE (I := I) (F x) (F x))
          (covDerivAlong (I := I) g (fun t : ℝ => F ((x : EuclideanSpace ℝ (Fin m)) + t • X))
            (fun t => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F
              ((x : EuclideanSpace ℝ (Fin m)) + t • X) Y) 0) -
        (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x
            ((metricCov (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := U) h
              (fun _ : U => Y) x) X)) := by
    rw [immersionSecondFundamental, map_sub]
    congr 1
  rw [hmap, hcov, hsrc]


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.Geometry

open private gaussDefectModelValue secondFundamentalFormAmbientAt_apply
  from Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise

section ModelCoordinateFormula

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem secondFundamentalFormAmbientAt_modelCoord
    (gN : SmoothRiemannianMetric IN N) (gM : SmoothRiemannianMetric I M)
    (iota : N → M) (x : N) (u v : TangentSpace IN x) :
    tangentSpaceModelContinuousLinearEquiv (I := I) (iota x)
        (secondFundamentalFormAmbientAt gN gM iota x u v) =
      fderiv ℝ (fderiv ℝ (writtenInExtChartAt IN I x iota)) (extChartAt IN x x)
          (tangentSpaceModelContinuousLinearEquiv (I := IN) x u)
          (tangentSpaceModelContinuousLinearEquiv (I := IN) x v) +
        chartChristoffelContraction (I := I) gM (iota x)
          (tangentLinearMapToModel (mfderiv IN I iota x)
            (tangentSpaceModelContinuousLinearEquiv (I := IN) x u))
          (tangentLinearMapToModel (mfderiv IN I iota x)
            (tangentSpaceModelContinuousLinearEquiv (I := IN) x v))
          (extChartAt I (iota x) (iota x)) -
        tangentLinearMapToModel (mfderiv IN I iota x)
          (chartChristoffelContraction (I := IN) gN x
            (tangentSpaceModelContinuousLinearEquiv (I := IN) x u)
            (tangentSpaceModelContinuousLinearEquiv (I := IN) x v)
            (extChartAt IN x x)) := by
  rw [secondFundamentalFormAmbientAt_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [gaussDefectModelValue]

end ModelCoordinateFormula

section OpensChart

variable {m : ℕ}

private theorem extChartAt_opens_symm_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))) (x p : U) :
    (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x).symm (Subtype.val p) = p := by
  rw [← extChartAt_opens_apply U x p]
  refine (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x).left_inv ?_
  change p ∈ ((chartAt (M := U) (EuclideanSpace ℝ (Fin m)) x).extend
    (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))).source
  rw [OpenPartialHomeomorph.extend_source]
  exact opens_chart_source_mem U x p

end OpensChart

section OpensFormula

variable {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem writtenInExtChartAt_opens_eventuallyEq
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M) (x : U) :
    writtenInExtChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) I x (fun y : U => F y)
      =ᶠ[𝓝 (Subtype.val x)]
      (fun q : EuclideanSpace ℝ (Fin m) => extChartAt I (F x) (F q)) := by
  refine Filter.eventuallyEq_of_mem (U.2.mem_nhds x.2) ?_
  intro z hz
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [extChartAt_opens_symm_apply U x ⟨z, hz⟩]

private theorem writtenInExtChartAt_opensModelSpace
    (F : EuclideanSpace ℝ (Fin m) → M) (x : EuclideanSpace ℝ (Fin m)) :
    writtenInExtChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) I x F
      = fun q : EuclideanSpace ℝ (Fin m) => extChartAt I (F x) (F q) := by
  funext q
  simp only [writtenInExtChartAt, Function.comp_apply]
  rw [show (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x).symm q = q from by
    rw [extChartAt_model_space_eq_id]
    rfl]

end OpensFormula

section CalculusFlip

private theorem fderiv_fderiv_apply_eq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W} {a : V} (hg : ContDiffAt ℝ 2 g a) (X Y : V) :
    fderiv ℝ (fun q => fderiv ℝ g q Y) a X = (fderiv ℝ (fderiv ℝ g) a) X Y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) a :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) a) a := hd.hasFDerivAt
  have hu : HasFDerivAt (fun _ : V => Y) (0 : V →L[ℝ] V) a := hasFDerivAt_const Y a
  have h := (hc.clm_apply hu).fderiv
  rw [h]
  simp

end CalculusFlip

section OpensChartFormula

variable {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem secondFundamentalFormAmbientAt_modelCoord_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M)
    (hF : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ F U)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U)
    (x : U) (X Y : EuclideanSpace ℝ (Fin m)) :
    (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
        (secondFundamentalFormAmbientAt (I := I)
          (IN := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h g (fun y : U => F y) x X Y)
      = fderiv ℝ (fun q => fderiv ℝ ((extChartAt I (F x)) ∘ F) q Y) x X +
        chartChristoffelContraction (I := I) g (F x)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x X)
          (fderiv ℝ ((extChartAt I (F x)) ∘ F) x Y)
          (extChartAt I (F x) (F x)) -
        (tangentSpaceModelContinuousLinearEquiv (I := I) (F x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x
            (chartChristoffelContraction (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) h x X Y
              (Subtype.val x))) := by
  have hAt : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ F (Subtype.val x) :=
    hF.contMDiffAt (U.2.mem_nhds x.2)
  have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F (Subtype.val x) :=
    hAt.mdifferentiableAt (by simp)
  have hG2 : ContDiffAt ℝ 2 ((extChartAt I (F x)) ∘ F) (Subtype.val x) := by
    have h := (contMDiffAt_iff.mp hAt).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h
    refine (h.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).congr_of_eventuallyEq ?_
    filter_upwards with q
    simp only [Function.comp_apply]
    rw [show (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (Subtype.val x)).symm q = q from by
      rw [extChartAt_model_space_eq_id]
      rfl]
  have hwritten := writtenInExtChartAt_opensModelSpace (I := I) F (Subtype.val x)
  have hcomp := writtenInExtChartAt_opens_eventuallyEq (I := I) U F x
  have hdiote (v : EuclideanSpace ℝ (Fin m)) :
      tangentLinearMapToModel
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun y : U => F y) x) v
        = fderiv ℝ ((extChartAt I (F x)) ∘ F) x v := by
    have h1 := tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt (IN :=
      𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (I := I) (iota := F) hmd v
    rw [hwritten,
      show extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (Subtype.val x) (Subtype.val x)
        = (Subtype.val x : EuclideanSpace ℝ (Fin m)) from by
        rw [extChartAt_model_space_eq_id]
        rfl] at h1
    rw [DifferentialGeometry.mfderiv_restrict_open F U x]
    exact h1
  rw [secondFundamentalFormAmbientAt_modelCoord (gN := h) (gM := g)
    (iota := fun y : U => F y) (x := x) (u := X) (v := Y)]
  simp only [tangentSpaceModelContinuousLinearEquiv_apply]
  rw [extChartAt_opens_apply U x x]
  rw [hcomp.fderiv.fderiv_eq]
  rw [fderiv_fderiv_apply_eq (g := (extChartAt I (F x)) ∘ F)
    (hG2.of_le (by norm_num)) X Y]
  rw [hdiote X, hdiote Y]
  rw [tangentLinearMapToModel_apply, tangentSpaceModelContinuousLinearEquiv_symm_apply,
    tangentSpaceModelContinuousLinearEquiv_apply,
    DifferentialGeometry.mfderiv_restrict_open F U x]
  rfl

end OpensChartFormula

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem immersionSecondFundamental_eq_secondFundamentalFormAmbientAt_of_contMDiffOn {m : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M)
    (hF : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ F U)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U) :
    ∀ (x : U) (X Y : EuclideanSpace ℝ (Fin m)),
      immersionSecondFundamental U F g h x X Y =
        secondFundamentalFormAmbientAt h g (fun y : U => F y) x X Y := by
  intro x X Y
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (F x)).injective
  rw [DifferentialGeometry.Geometry.secondFundamentalFormAmbientAt_modelCoord_opens
    U F hF g h x X Y, immersionSecondFundamental_chartCoord U F hF g h x X Y]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/SecondFundamentalForm/OpenImmersion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Submanifold/Gauss.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.DivergenceTheorem

open private chartConnectionBilin chartConnectionBilin_apply
  from Submission.DG.Geometry.Connection.LeviCivita.Chart.Koszul
open private chartMetricBilin_eq_sum
  from Submission.DG.Geometry.Submanifold.SecondFundamentalForm.MetricCompatibility

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartConnectionBilin_differentiableAt
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ interior (extChartAt I a).target) :
    DifferentiableAt ℝ (chartConnectionBilin g a) z := by
  unfold chartConnectionBilin
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  have hsum : DifferentiableAt ℝ (fun y => ∑ k : Fin (Module.finrank ℝ E),
      chartChristoffel g a i j k y • chartModelBasis E k) z := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    exact (((chartChristoffel_contDiffOn_interior g a i j k).contDiffAt
      (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)).smul_const _
  exact (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E) (chartCoordCLM E i)).differentiableAt.comp z
    ((ContinuousLinearMap.smulRightL ℝ E E (chartCoordCLM E j)).differentiableAt.comp z hsum)

private theorem chartMetricBilin_differentiableAt
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ interior (extChartAt I a).target) :
    DifferentiableAt ℝ (chartMetricBilin g a) z := by
  have he : chartMetricBilin g a = fun y =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartGramOnE g a i j y • (chartCoordCLM E i).smulRight (chartCoordCLM E j) := by
    funext y
    ext u v
    simp only [chartMetricBilin_eq_sum, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, chartCoordCLM_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [chartCoord, Module.Basis.equivFun_apply, mul_assoc]
  rw [he]
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact (chartGramOnE_differentiableAt_int g a i j hz).smul_const _

private theorem chartMetricBilin_fderiv [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) (X u v : E) :
    fderiv ℝ (chartMetricBilin g a) z X u v =
      chartMetricBilin g a z (chartConnectionBilin g a z X u) v +
        chartMetricBilin g a z u (chartConnectionBilin g a z X v) := by
  have hG := chartMetricBilin_differentiableAt g a
    (by rwa [(isOpen_extChartAt_target a).interior_eq])
  let c : ℝ → E := fun t => z + t • X
  have hc : HasDerivAt c X 0 := by
    simpa only [c, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add z
  have hc0 : c 0 = z := by simp [c]
  have hgAt : HasFDerivAt (chartMetricBilin g a) (fderiv ℝ (chartMetricBilin g a) z) (c 0) := by
    rw [hc0]
    exact hG.hasFDerivAt
  have hd := ((hgAt.comp_hasDerivAt 0 hc).clm_apply
    (hasDerivAt_const 0 u)).clm_apply (hasDerivAt_const 0 v)
  have hm := chartMetricBilin_hasDerivAt g a hc (hasDerivAt_const 0 u)
    (hasDerivAt_const 0 v) (by simpa only [hc0] using hz)
  have he := hd.unique hm
  simpa only [Function.comp_apply, hc0, map_zero, add_zero, zero_add,
    chartConnectionBilin_apply] using he

omit [FiniteDimensional ℝ E] in
private theorem chartMetricBilin_symm
    (g : SmoothRiemannianMetric I M) (a : M) (z u v : E) :
    chartMetricBilin g a z u v = chartMetricBilin g a z v u :=
  g.symm _ _ _

private theorem chartConnectionBilin_symm
    (g : SmoothRiemannianMetric I M) (a : M) (z u v : E) :
    chartConnectionBilin g a z u v = chartConnectionBilin g a z v u := by
  rw [chartConnectionBilin_apply, chartConnectionBilin_apply]
  exact chartChristoffelContraction_symm g a u v z

private theorem chartConnectionBilin_fderiv_apply
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ interior (extChartAt I a).target) (X Y Z : E) :
    fderiv ℝ (chartConnectionBilin g a) z X Y Z =
      fderiv ℝ (chartChristoffelContraction g a Y Z) z X := by
  have hA := chartConnectionBilin_differentiableAt g a hz
  have hd := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y z)).clm_apply
    (hasFDerivAt_const Z z)).fderiv
  have hf : (fun y => chartConnectionBilin g a y Y Z) =
      chartChristoffelContraction g a Y Z := funext fun y => chartConnectionBilin_apply g a y Y Z
  rw [hf] at hd
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero] using (congrArg (fun L => L X) hd).symm

private theorem connectionFormCurvature_chartConnectionBilin [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) (X Y Z : E) :
    connectionFormCurvature (chartConnectionBilin g a) (extChartAt I a a) X Y Z =
      centeredChartTangentEquiv (I := I) a
        (chartRiemannCLM g a ((centeredChartTangentEquiv (I := I) a).symm X)
          ((centeredChartTangentEquiv (I := I) a).symm Y)
          ((centeredChartTangentEquiv (I := I) a).symm Z)) := by
  have ha : extChartAt I a a ∈ interior (extChartAt I a).target := by
    rw [(isOpen_extChartAt_target a).interior_eq]
    exact mem_extChartAt_target a
  rw [chartRiemannCLM_model_eq_contractions, connectionFormCurvature,
    chartConnectionBilin_fderiv_apply g a ha X Y Z,
    chartConnectionBilin_fderiv_apply g a ha Y X Z]
  simp only [chartConnectionBilin_apply]
  rw [show chartChristoffelContraction g a Y Z = chartChristoffelContraction g a Z Y from
      funext fun z => chartChristoffelContraction_symm g a Y Z z,
    show chartChristoffelContraction g a X Z = chartChristoffelContraction g a Z X from
      funext fun z => chartChristoffelContraction_symm g a X Z z]

omit [FiniteDimensional ℝ E] in
private theorem chartMetricBilin_center
    (g : SmoothRiemannianMetric I M) (a : M) (u v : TangentSpace I a) :
    chartMetricBilin g a (extChartAt I a a)
        (tangentSpaceModelContinuousLinearEquiv (I := I) a u)
        (tangentSpaceModelContinuousLinearEquiv (I := I) a v) = g.inner a u v := by
  have ht : (trivToE (I := I) a a : TangentSpace I a →L[ℝ] E) =
      (tangentSpaceModelContinuousLinearEquiv (I := I) a).toContinuousLinearMap := by
    have h := TangentBundle.continuousLinearMapAt_trivializationAt
      (𝕜 := ℝ) (I := I) (x₀ := a) (x := a) (mem_chart_source H a)
    rw [show (trivToE (I := I) a a : TangentSpace I a →L[ℝ] E) =
      (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ a from rfl]
    rw [h]
    exact mfderiv_extChartAt_self (I := I) (x := a)
  simp_rw [← show ∀ w : TangentSpace I a,
    trivToE (I := I) a a w = tangentSpaceModelContinuousLinearEquiv (I := I) a w from
      fun w => DFunLike.congr_fun ht w]
  exact chartMetricBilin_trivToE g a a (mem_chart_source H a) u v

private theorem metricRm04StandardAt_eq_connectionFormCurvature [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (a : M) (X Y Z W : TangentSpace I a) :
    DifferentialGeometry.Geometry.Curvature.metricRm04StandardAt g a X Y Z W =
      chartMetricBilin g a (extChartAt I a a)
        (connectionFormCurvature (chartConnectionBilin g a) (extChartAt I a a)
          (tangentSpaceModelContinuousLinearEquiv (I := I) a X)
          (tangentSpaceModelContinuousLinearEquiv (I := I) a Y)
          (tangentSpaceModelContinuousLinearEquiv (I := I) a Z))
        (tangentSpaceModelContinuousLinearEquiv (I := I) a W) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [connectionFormCurvature_chartConnectionBilin]
  have hX : (centeredChartTangentEquiv (I := I) a).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) a X) = X := by
    rw [← centeredChartTangentEquiv_apply (I := I) a X, ContinuousLinearEquiv.symm_apply_apply]
  have hY : (centeredChartTangentEquiv (I := I) a).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) a Y) = Y := by
    rw [← centeredChartTangentEquiv_apply (I := I) a Y, ContinuousLinearEquiv.symm_apply_apply]
  have hZ : (centeredChartTangentEquiv (I := I) a).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) a Z) = Z := by
    rw [← centeredChartTangentEquiv_apply (I := I) a Z, ContinuousLinearEquiv.symm_apply_apply]
  rw [hX, hY, hZ, centeredChartTangentEquiv_apply, chartMetricBilin_center,
    metricRm04StandardAt_eq_chartRiemannCLM]
  exact g.symm a W _

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open private chartConnectionBilin chartConnectionBilin_apply
  from Submission.DG.Geometry.Connection.LeviCivita.Chart.Koszul
open private gaussDefectModelValue secondFundamentalFormAmbientAt_apply
  from Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise

variable {EN HN N E H M : Type*}
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chart_gauss_equation_of_inner_map
    {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric I M} {f : N → M}
    (hf : ContMDiff IN I ∞ f)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      gM.inner (f x) (mfderiv IN I f x u) (mfderiv IN I f x v) = gN.inner x u v)
    (a : N) (X Y Z W : EN) :
    let F := writtenInExtChartAt IN I a f
    let z := extChartAt IN a a
    let A := chartConnectionBilin gN a
    let C := chartConnectionBilin gM (f a)
    let B := bundleMapCovDeriv A (pullbackConnectionForm C F) (fderiv ℝ F) z
    chartMetricBilin gN a z (connectionFormCurvature A z X Y Z) W =
      chartMetricBilin gM (f a) (F z)
        (connectionFormCurvature C (F z) (fderiv ℝ F z X) (fderiv ℝ F z Y)
          (fderiv ℝ F z Z)) (fderiv ℝ F z W) +
        chartMetricBilin gM (f a) (F z) (B X W) (B Y Z) -
        chartMetricBilin gM (f a) (F z) (B X Z) (B Y W) := by
  let F := writtenInExtChartAt IN I a f
  let z := extChartAt IN a a
  let A := chartConnectionBilin gN a
  let C := chartConnectionBilin gM (f a)
  let G := chartMetricBilin gM (f a)
  let K := chartMetricBilin gN a
  let P := pullbackConnectionForm C F
  have hF3 : ContDiffAt ℝ 3 F z := by
    have h := (contMDiffAt_iff.mp (hf.contMDiffAt (x := a))).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h
    exact h.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)
  have hF2 := hF3.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hF1 := hF3.differentiableAt (by norm_num)
  have hFz : F z = extChartAt I (f a) (f a) := by
    simp only [F, z, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hz : z ∈ interior (extChartAt IN a).target := by
    rw [(isOpen_extChartAt_target a).interior_eq]
    exact mem_extChartAt_target a
  have hFzt : F z ∈ interior (extChartAt I (f a)).target := by
    rw [hFz, (isOpen_extChartAt_target (f a)).interior_eq]
    exact mem_extChartAt_target (f a)
  have hA : DifferentiableAt ℝ A z := chartConnectionBilin_differentiableAt gN a hz
  have hC : DifferentiableAt ℝ C (F z) := chartConnectionBilin_differentiableAt gM (f a) hFzt
  have hG : DifferentiableAt ℝ G (F z) := chartMetricBilin_differentiableAt gM (f a) hFzt
  have hJ : ContDiffAt ℝ 2 (fderiv ℝ F) z := hF3.fderiv_right (by norm_num)
  have hP : DifferentiableAt ℝ P z :=
    (hC.comp z hF1).clm_comp (hJ.differentiableAt (by norm_num))
  have hGP : DifferentiableAt ℝ (G ∘ F) z := hG.comp z hF1
  have hpull : ∀ᶠ y in 𝓝 z, ∀ u v, G (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) = K y u v :=
    chartMetricBilin_pullback_eventually_of_inner_map hf hmetric a
  have hcompat (y : EN) (hyF : DifferentiableAt ℝ F y)
      (hy : F y ∈ interior (extChartAt I (f a)).target) (U : EN) (u v : E) :
      fderiv ℝ (G ∘ F) y U u v =
        (G ∘ F) y (P y U u) v + (G ∘ F) y u (P y U v) := by
    rw [fderiv_comp y (chartMetricBilin_differentiableAt gM (f a) hy) hyF,
      ContinuousLinearMap.comp_apply]
    exact chartMetricBilin_fderiv gM (f a) (interior_subset hy) (fderiv ℝ F y U) u v
  have horth : ∀ᶠ y in 𝓝 z, ∀ U u v,
      (G ∘ F) y (bundleMapCovDeriv A P (fderiv ℝ F) y U u) (fderiv ℝ F y v) = 0 := by
    filter_upwards [hF2.eventually (by norm_num), isOpen_interior.mem_nhds hz,
      hF1.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hFzt),
      hpull.eventually_nhds] with y hyF hy hyTarget hmetricY
    intro U u v
    have hdf : DifferentiableAt ℝ (fderiv ℝ F) y :=
      (hyF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfy := hyF.differentiableAt (by norm_num)
    exact bundleMapCovDeriv_orthogonal_of_symmetric hdf
      ((chartMetricBilin_differentiableAt gM (f a) hyTarget).comp y hfy)
      (chartMetricBilin_differentiableAt gN a hy)
      (chartMetricBilin_symm gM (f a) (F y)) (hcompat y hfy hyTarget)
      (chartMetricBilin_fderiv gN a (interior_subset hy)) hmetricY
      (bundleMapCovDeriv_fderiv_symmetric hyF (chartConnectionBilin_symm gN a y)
        (chartConnectionBilin_symm gM (f a) (F y))) U u v
  have hgauss := gauss_equation_connection_forms hA hP hJ hGP
    (chartMetricBilin_symm gM (f a) (F z)) (hcompat z hF1 hFzt) horth X Y Z W
  rw [show (G ∘ F) z = G (F z) from rfl, hpull.self_of_nhds] at hgauss
  rw [connectionFormCurvature_pullback hC hF2] at hgauss
  exact hgauss

theorem gauss_equation_of_inner_map [T2Space N] [T2Space M]
    {gN : SmoothRiemannianMetric IN N} {gM : SmoothRiemannianMetric I M} {f : N → M}
    (hf : ContMDiff IN I ∞ f)
    (hmetric : ∀ (x : N) (u v : TangentSpace IN x),
      gM.inner (f x) (mfderiv IN I f x u) (mfderiv IN I f x v) = gN.inner x u v)
    (a : N) (X Y Z W : TangentSpace IN a) :
    Curvature.metricRm04StandardAt gN a X Y Z W =
      Curvature.metricRm04StandardAt gM (f a)
        (mfderiv IN I f a X) (mfderiv IN I f a Y)
        (mfderiv IN I f a Z) (mfderiv IN I f a W) +
        gM.inner (f a) (secondFundamentalFormAmbientAt gN gM f a X W)
          (secondFundamentalFormAmbientAt gN gM f a Y Z) -
        gM.inner (f a) (secondFundamentalFormAmbientAt gN gM f a X Z)
          (secondFundamentalFormAmbientAt gN gM f a Y W) := by
  let F := writtenInExtChartAt IN I a f
  let z := extChartAt IN a a
  let A := chartConnectionBilin gN a
  let C := chartConnectionBilin gM (f a)
  let B := bundleMapCovDeriv A (pullbackConnectionForm C F) (fderiv ℝ F) z
  let eN := tangentSpaceModelContinuousLinearEquiv (I := IN) a
  let eM := tangentSpaceModelContinuousLinearEquiv (I := I) (f a)
  have hFz : F z = extChartAt I (f a) (f a) := by
    simp only [F, z, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hdf : tangentLinearMapToModel (mfderiv IN I f a) = fderiv ℝ F z := by
    ext u
    exact tangentLinearMapToModel_mfderiv_eq_fderiv_writtenInExtChartAt
      (hf.mdifferentiableAt (by simp)) u
  have hd (u : TangentSpace IN a) : fderiv ℝ F z (eN u) = eM (mfderiv IN I f a u) := by
    rw [← hdf, tangentLinearMapToModel_apply]
    simp only [eN, eM, ContinuousLinearEquiv.symm_apply_apply]
  have hB (u v : TangentSpace IN a) :
      B (eN u) (eN v) = eM (secondFundamentalFormAmbientAt gN gM f a u v) := by
    rw [secondFundamentalFormAmbientAt_apply]
    change B (eN u) (eN v) = gaussDefectModelValue gN gM f a (eN u) (eN v)
    simp only [B, bundleMapCovDeriv, pullbackConnectionForm, ContinuousLinearMap.comp_apply,
      gaussDefectModelValue, hdf, F, z, A, C, chartConnectionBilin_apply]
    rw [show writtenInExtChartAt IN I a f (extChartAt IN a a) =
      extChartAt I (f a) (f a) from hFz]
  have hgauss := chart_gauss_equation_of_inner_map hf hmetric a (eN X) (eN Y) (eN Z) (eN W)
  change chartMetricBilin gN a z (connectionFormCurvature A z (eN X) (eN Y) (eN Z)) (eN W) =
    chartMetricBilin gM (f a) (F z)
      (connectionFormCurvature C (F z) (fderiv ℝ F z (eN X)) (fderiv ℝ F z (eN Y))
        (fderiv ℝ F z (eN Z))) (fderiv ℝ F z (eN W)) +
      chartMetricBilin gM (f a) (F z) (B (eN X) (eN W)) (B (eN Y) (eN Z)) -
      chartMetricBilin gM (f a) (F z) (B (eN X) (eN Z)) (B (eN Y) (eN W)) at hgauss
  rw [hFz, hB X W, hB Y Z, hB X Z, hB Y W, hd X, hd Y, hd Z, hd W] at hgauss
  rw [metricRm04StandardAt_eq_connectionFormCurvature gN a X Y Z W,
    metricRm04StandardAt_eq_connectionFormCurvature gM (f a)]
  rw [chartMetricBilin_center, chartMetricBilin_center] at hgauss
  exact hgauss

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Submanifold/Gauss.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CalculusGeometry.lean ======
section


noncomputable section
open Bundle Manifold Set Filter MeasureTheory Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

theorem smooth_critical_values_null {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) :
    volume (F '' {x | x ∈ U ∧ ¬Function.Surjective (fderiv ℝ F x)}) = 0 := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · refine measure_mono_null (image_mono ?_) (ContDiffOn.addHaar_image_eq_zero_of_finrank_lt
      (F := EuclideanSpace ℝ (Fin n)) volume hU (hF.of_le (by norm_num)) ?_)
    · rintro x ⟨hxU, -⟩
      exact hxU
    · rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      exact hlt
  · subst heq
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun x => fderiv ℝ F x) volume ?_ ?_
    · intro x hx
      exact (hF.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds hx.1) |>.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      by_contra hdet
      have hker : (fderiv ℝ F x).ker = ⊥ := by
        by_contra h
        exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
      exact hx.2 ((LinearMap.injective_iff_surjective).mp (LinearMap.ker_eq_bot.mp hker))
  · exact hF.sard hU volume

private theorem surjective_comp_comp_iff_of_isInvertible {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₂]
    [AddCommGroup V₃] [Module ℝ V₃] [TopologicalSpace V₃]
    {A : V₂ →L[ℝ] V₃} (hA : A.IsInvertible) {L : V₁ →L[ℝ] V₂} {B : V₁ →L[ℝ] V₁}
    (hB : B.IsInvertible) :
    Function.Surjective (A.comp (L.comp B)) ↔ Function.Surjective L := by
  constructor
  · intro h u
    obtain ⟨w, hw⟩ := h (A u)
    exact ⟨B w, hA.injective (by simpa only [ContinuousLinearMap.comp_apply] using hw)⟩
  · intro h v
    obtain ⟨w, hw⟩ := h (A.inverse v)
    refine ⟨B.inverse w, ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [hB.self_apply_inverse, hw, hA.self_apply_inverse]

private theorem surjective_of_comp_continuousLinearEquiv {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E₁ → G} {x : E₁} (e : E₂ ≃L[ℝ] E₁) (hf : DifferentiableAt ℝ f x) :
    Function.Surjective (fderiv ℝ (fun z : E₂ => f (e z)) (e.symm x)) →
      Function.Surjective (fderiv ℝ f x) := by
  intro h
  have hf' : DifferentiableAt ℝ f (e (e.symm x)) := by rwa [e.apply_symm_apply]
  have hchain : fderiv ℝ (fun z : E₂ => f (e z)) (e.symm x) =
      (fderiv ℝ f x).comp (e : E₂ →L[ℝ] E₁) := by
    rw [← Function.comp_def]
    rw [fderiv_comp (e.symm x) hf' e.differentiableAt]
    rw [ContinuousLinearEquiv.fderiv]
    rw [e.apply_symm_apply]
  rw [hchain] at h
  exact Function.Surjective.of_comp (f := ⇑(fderiv ℝ f x)) (g := ⇑e) h

private theorem volume_image_not_surjective_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) {F : E → EuclideanSpace ℝ (Fin n)} {U : Set E} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) :
    volume (F '' {x | x ∈ U ∧ ¬Function.Surjective (fderiv ℝ F x)}) = 0 := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  have hU' : IsOpen (e '' U) := e.isOpenMap U hU
  have hsymm : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => e.symm z)
      (e '' U) := (e.symm.contDiff).contDiffOn
  have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => e.symm z)
      (e '' U) U := by
    rintro z ⟨y, hy, rfl⟩
    simpa only [e.symm_apply_apply] using hy
  have hG : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => F (e.symm z))
      (e '' U) := hF.comp hsymm hmaps
  have hkey : ∀ x ∈ U, ¬ Function.Surjective (fderiv ℝ F x) →
      ¬ Function.Surjective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        F (e.symm z)) (e x)) := by
    intro x hxU hxns hsurj
    exact hxns (surjective_of_comp_continuousLinearEquiv e.symm
      ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hxU)) hsurj)
  refine measure_mono_null ?_ (smooth_critical_values_null (m := Module.finrank ℝ E)
    (F := fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => F (e.symm z)) (e '' U) hU' hG)
  rintro z ⟨x, hx, rfl⟩
  exact ⟨e x, ⟨⟨x, hx.1, rfl⟩, hkey x hx.1 hx.2⟩, by simp only [e.symm_apply_apply]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem local_immersion_gauss [I.Boundaryless] [T2Space M]
    {m : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m)))
    (F : EuclideanSpace ℝ (Fin m) → M)
    (hF : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ F U)
    (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) U)
    (hinduced : ∀ (x : U) (X Y : EuclideanSpace ℝ (Fin m)),
      h.inner x X Y = g.inner (F x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x X)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x Y))
    (x : U) (X Y Z W : EuclideanSpace ℝ (Fin m)) :
    metricRm04StandardAt h x X Y Z W =
      metricRm04StandardAt g (F x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x X)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x Y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x Z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I F x W) +
      g.inner (F x) (immersionSecondFundamental U F g h x X W)
        (immersionSecondFundamental U F g h x Y Z) -
      g.inner (F x) (immersionSecondFundamental U F g h x X Z)
        (immersionSecondFundamental U F g h x Y W) := by
  have hrestriction : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I ∞ (fun y : U => F y) :=
    fun y => (hF.contMDiffAt (U.2.mem_nhds y.2)).comp y
      (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (U := U)).contMDiffAt
  have hm : ∀ (y : U) (u v : EuclideanSpace ℝ (Fin m)),
      g.inner (F y) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun z : U => F z) y u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) I (fun z : U => F z) y v) = h.inner y u v := by
    intro y u v
    rw [DifferentialGeometry.mfderiv_restrict_open F U y]
    exact (hinduced y u v).symm
  have hg := DifferentialGeometry.Geometry.gauss_equation_of_inner_map hrestriction hm x X Y Z W
  rw [DifferentialGeometry.mfderiv_restrict_open F U x] at hg
  have hII := immersionSecondFundamental_eq_secondFundamentalFormAmbientAt_of_contMDiffOn U F hF g h
  rw [hII x X W, hII x Y Z, hII x X Z, hII x Y W]
  exact hg


private theorem surjective_mfderiv_congr_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {F : M → N} {x x' : M} (h : x' = x) :
    Function.Surjective ((mfderiv I J F x') : E →L[ℝ] EuclideanSpace ℝ (Fin n)) ↔
      Function.Surjective ((mfderiv I J F x) : E →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  subst h
  rfl

private theorem chartRep_surjective_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {F : M → N} {p : M} {q : N} {x : M}
    (hxp : x ∈ (chartAt H p).source) (hFxq : F x ∈ (chartAt H' q).source)
    (hF : MDifferentiableAt I J F x) :
    Function.Surjective ((fderiv ℝ
        (fun y : E => extChartAt J q (F ((extChartAt I p).symm y))) (extChartAt I p x)) :
        E →L[ℝ] EuclideanSpace ℝ (Fin n)) ↔
      Function.Surjective ((mfderiv I J F ((extChartAt I p).symm (extChartAt I p x))) :
        E →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have hxE : x ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hxp
  have hyT : extChartAt I p x ∈ (extChartAt I p).target := (extChartAt I p).map_source hxE
  have hFxE : F x ∈ (extChartAt J q).source := by rw [extChartAt_source]; exact hFxq
  have hFyE : F ((extChartAt I p).symm (extChartAt I p x)) ∈ (extChartAt J q).source := by
    rw [(extChartAt I p).left_inv hxE]; exact hFxE
  have hφdiff : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p x) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) hyT
    rw [I.range_eq_univ] at h
    exact mdifferentiableWithinAt_univ.mp h
  have hF' : MDifferentiableAt I J F ((extChartAt I p).symm (extChartAt I p x)) := by
    rw [(extChartAt I p).left_inv hxE]
    exact hF
  have hqdiff : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt J q)
      (F ((extChartAt I p).symm (extChartAt I p x))) := by
    simpa only [(extChartAt I p).left_inv hxE] using
      (mdifferentiableAt_extChartAt (I := J) (x := q) hFxq)
  have hA : (mfderiv% (extChartAt J q)
      (F ((extChartAt I p).symm (extChartAt I p x)))).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := J) (x := q) hFyE
  have hB : (mfderiv% (extChartAt I p).symm (extChartAt I p x)).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hyT
    rwa [I.range_eq_univ, mfderivWithin_univ] at h
  have hcomp1 : HasMFDerivAt 𝓘(ℝ, E) J
      (fun y : E => F ((extChartAt I p).symm y)) (extChartAt I p x)
      (mfderiv% F ((extChartAt I p).symm (extChartAt I p x)) ∘SL
        mfderiv% (extChartAt I p).symm (extChartAt I p x)) :=
    HasMFDerivAt.comp (extChartAt I p x) hF'.hasMFDerivAt hφdiff.hasMFDerivAt
  have hcomp2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (fun y : E => extChartAt J q (F ((extChartAt I p).symm y))) (extChartAt I p x)
      (mfderiv% (extChartAt J q) (F ((extChartAt I p).symm (extChartAt I p x))) ∘SL
        (mfderiv% F ((extChartAt I p).symm (extChartAt I p x)) ∘SL
          mfderiv% (extChartAt I p).symm (extChartAt I p x))) :=
    HasMFDerivAt.comp (extChartAt I p x) hqdiff.hasMFDerivAt hcomp1
  have hfd : ((fderiv ℝ (fun y : E => extChartAt J q (F ((extChartAt I p).symm y)))
        (extChartAt I p x)) : E →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      ((mfderiv% (extChartAt J q) (F ((extChartAt I p).symm (extChartAt I p x))) ∘SL
        (mfderiv% F ((extChartAt I p).symm (extChartAt I p x)) ∘SL
          mfderiv% (extChartAt I p).symm (extChartAt I p x))) :
        E →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
    have h := hcomp2.mfderiv
    rw [mfderiv_eq_fderiv] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (extChartAt J q (F ((extChartAt I p).symm (extChartAt I p x))))
        (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I p x)).symm v))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hv
  rw [hfd]
  exact surjective_comp_comp_iff_of_isInvertible hA hB

private theorem not_surjective_fderiv_chartRep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {F : M → N} {p : M} {q : N} {x : M}
    (hxp : x ∈ (chartAt H p).source) (hFxq : F x ∈ (chartAt H' q).source)
    (hF : MDifferentiableAt I J F x) :
    ¬ Function.Surjective (mfderiv I J F x) →
      ¬ Function.Surjective (fderiv ℝ
        (fun y : E => extChartAt J q (F ((extChartAt I p).symm y))) (extChartAt I p x)) := by
  intro hns hsurj
  have hxE : x ∈ (extChartAt I p).source := by rw [extChartAt_source]; exact hxp
  exact hns (((chartRep_surjective_iff hxp hFxq hF).trans
    (surjective_mfderiv_congr_point ((extChartAt I p).left_inv hxE))).mp hsurj)

theorem smooth_manifold_critical_values_null_in_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SecondCountableTopology M]
    {n : ℕ} {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (F : M → N) (S : Set M) (hS : IsOpen S) (hF : ContMDiffOn I J ∞ F S)
    (q : N) :
    volume ((extChartAt J q ∘ F) ''
      {x | x ∈ S ∧ F x ∈ (chartAt H' q).source ∧
        ¬Function.Surjective (mfderiv I J F x)}) = 0 := by
  classical
  by_cases hdim : Module.finrank ℝ E < n
  · obtain ⟨P, hPc, hP⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : M => (chartAt H p).source) (fun p => (chartAt H p).open_source)
    have hcover : (⋃ p ∈ P, (chartAt H p).source) = univ := by
      rw [hP]
      exact iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_chart_source H x⟩
    set T : Set M := {x | x ∈ S ∧ F x ∈ (chartAt H' q).source ∧
      ¬Function.Surjective (mfderiv I J F x)}
    have key : ∀ p ∈ P,
        volume ((extChartAt J q ∘ F) '' (T ∩ (chartAt H p).source)) = 0 := by
      intro p hp
      set B : Set M := (S ∩ F ⁻¹' (chartAt H' q).source) ∩ (chartAt H p).source
      have hBopen : IsOpen B :=
        IsOpen.inter
          (hF.continuousOn.isOpen_inter_preimage hS (chartAt H' q).open_source)
          (chartAt H p).open_source
      have hBsub : B ⊆ (chartAt H p).source := fun x hx => hx.2
      have hBsubE : B ⊆ (extChartAt I p).source := by
        intro x hx
        rw [extChartAt_source]
        exact hBsub hx
      have hBsubS : B ⊆ S := fun x hx => hx.1.1
      have hBmap : ∀ x ∈ B, F x ∈ (chartAt H' q).source := fun x hx => hx.1.2
      set V : Set E := (extChartAt I p) '' B
      have hVsub : V ⊆ (extChartAt I p).target := by
        rintro _ ⟨x, hx, rfl⟩
        exact (extChartAt I p).map_source (hBsubE hx)
      have hVopen : IsOpen V := by
        have hopen := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := I) p) hBopen
        rw [← PartialEquiv.image_source_inter_eq' (extChartAt I p) B,
          Set.inter_eq_right.mpr hBsubE] at hopen
        exact hopen
      have hBsymm : B = (extChartAt I p).symm '' V := by
        ext x
        constructor
        · intro hx
          exact ⟨extChartAt I p x, ⟨x, hx, rfl⟩, (extChartAt I p).left_inv (hBsubE hx)⟩
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          rw [(extChartAt I p).left_inv (hBsubE hz)]
          exact hz
      have hBmem : ∀ y ∈ V, (extChartAt I p).symm y ∈ B := by
        intro y hy
        rw [hBsymm]
        exact ⟨y, hy, rfl⟩
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I 1 (extChartAt I p).symm V :=
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by norm_num)).mono hVsub
      have hcomp : ContMDiffOn 𝓘(ℝ, E) J 1 (F ∘ (extChartAt I p).symm) V :=
        (hF.of_le (by norm_num)).comp hsymm fun y hy => hBsubS (hBmem y hy)
      have hchart : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (extChartAt J q)
          (chartAt H' q).source :=
        (contMDiffOn_extChartAt (I := J) (n := ∞) (x := q)).of_le (by norm_num)
      have hfinal : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
          (fun y => extChartAt J q (F ((extChartAt I p).symm y))) V :=
        hchart.comp hcomp fun y hy => hBmap _ (hBmem y hy)
      have hcd : ContDiffOn ℝ 1 (fun y => extChartAt J q (F ((extChartAt I p).symm y)))
          V := contMDiffOn_iff_contDiffOn.mp hfinal
      have hnull := ContDiffOn.addHaar_image_eq_zero_of_finrank_lt
        (F := EuclideanSpace ℝ (Fin n)) volume hVopen hcd
        (by rw [finrank_euclideanSpace_fin]; exact hdim)
      refine measure_mono_null ?_ hnull
      rintro z ⟨x, hx, rfl⟩
      have hxB : x ∈ B := ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
      refine ⟨extChartAt I p x, ⟨x, hxB, rfl⟩, ?_⟩
      simp only [Function.comp_apply]
      rw [(extChartAt I p).left_inv (hBsubE hxB)]
    have hunion : volume
        (⋃ p ∈ P, (extChartAt J q ∘ F) '' (T ∩ (chartAt H p).source)) = 0 :=
      (measure_biUnion_null_iff hPc).mpr key
    refine measure_mono_null ?_ hunion
    rintro z ⟨x, hx, rfl⟩
    have hxP : x ∈ ⋃ p ∈ P, (chartAt H p).source := by rw [hcover]; trivial
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxP
    exact mem_iUnion₂.mpr ⟨p, hp, x, ⟨hx, hxp⟩, rfl⟩
  · obtain ⟨P, hPc, hP⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun p : M => (chartAt H p).source) (fun p => (chartAt H p).open_source)
    have hcover : (⋃ p ∈ P, (chartAt H p).source) = univ := by
      rw [hP]
      exact iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_chart_source H x⟩
    set T : Set M := {x | x ∈ S ∧ F x ∈ (chartAt H' q).source ∧
      ¬Function.Surjective (mfderiv I J F x)} with hTdef
    have key : ∀ p ∈ P,
        volume ((extChartAt J q ∘ F) '' (T ∩ (chartAt H p).source)) = 0 := by
      intro p hp
      set B : Set M := (S ∩ F ⁻¹' (chartAt H' q).source) ∩ (chartAt H p).source with hBdef
      have hBopen : IsOpen B :=
        IsOpen.inter
          (hF.continuousOn.isOpen_inter_preimage hS (chartAt H' q).open_source)
          (chartAt H p).open_source
      have hBsub : B ⊆ (chartAt H p).source := fun x hx => hx.2
      have hBsubE : B ⊆ (extChartAt I p).source := by
        intro x hx
        rw [extChartAt_source]
        exact hBsub hx
      have hBsubS : B ⊆ S := fun x hx => hx.1.1
      have hBmap : ∀ x ∈ B, F x ∈ (chartAt H' q).source := fun x hx => hx.1.2
      set V : Set E := (extChartAt I p) '' B with hVdef
      have hVsub : V ⊆ (extChartAt I p).target := by
        rintro _ ⟨x, hx, rfl⟩
        exact (extChartAt I p).map_source (hBsubE hx)
      have hVopen : IsOpen V := by
        have hopen := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
          (isOpen_extChartAt_target (I := I) p) hBopen
        rw [← PartialEquiv.image_source_inter_eq' (extChartAt I p) B,
          Set.inter_eq_right.mpr hBsubE] at hopen
        exact hopen
      have hBmem : ∀ y ∈ V, (extChartAt I p).symm y ∈ B := by
        intro y hy
        rw [hVdef] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        rw [← hzy, (extChartAt I p).left_inv (hBsubE hz)]
        exact hz
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I p).symm V :=
        (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).mono hVsub
      have hcomp : ContMDiffOn 𝓘(ℝ, E) J ∞ (F ∘ (extChartAt I p).symm) V :=
        hF.comp hsymm fun y hy => hBsubS (hBmem y hy)
      have hchart : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (extChartAt J q)
          (chartAt H' q).source :=
        contMDiffOn_extChartAt (I := J) (n := ∞) (x := q)
      have hfinal : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
          (fun y => extChartAt J q (F ((extChartAt I p).symm y))) V :=
        hchart.comp hcomp fun y hy => hBmap _ (hBmem y hy)
      have hcd : ContDiffOn ℝ ∞ (fun y => extChartAt J q (F ((extChartAt I p).symm y))) V :=
        contMDiffOn_iff_contDiffOn.mp hfinal
      have hnull := volume_image_not_surjective_fderiv_eq_zero n hVopen hcd
      refine measure_mono_null ?_ hnull
      rintro z ⟨x, hx, rfl⟩
      have hxT : x ∈ T := hx.1
      rw [hTdef] at hxT
      have hxB : x ∈ B := ⟨⟨hxT.1, hxT.2.1⟩, hx.2⟩
      have hFmd : MDifferentiableAt I J F x :=
        ((hF x hxT.1).mdifferentiableWithinAt (by norm_num)).mdifferentiableAt
          (hS.mem_nhds hxT.1)
      refine ⟨extChartAt I p x, ⟨⟨x, hxB, rfl⟩,
        not_surjective_fderiv_chartRep (hxp := hx.2) (hFxq := hxT.2.1) hFmd hxT.2.2⟩, ?_⟩
      simp only [Function.comp_apply]
      rw [(extChartAt I p).left_inv (hBsubE hxB)]
    have hunion : volume
        (⋃ p ∈ P, (extChartAt J q ∘ F) '' (T ∩ (chartAt H p).source)) = 0 :=
      (measure_biUnion_null_iff hPc).mpr key
    refine measure_mono_null ?_ hunion
    rintro z ⟨x, hx, rfl⟩
    have hxP : x ∈ ⋃ p ∈ P, (chartAt H p).source := by rw [hcover]; trivial
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxP
    exact mem_iUnion₂.mpr ⟨p, hp, x, ⟨hx, hxp⟩, rfl⟩

section SliceSmoothness

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slice_smul_contMDiff (gamma : ℝ → M)
    (V : ∀ x, TangentSpace I (gamma x))
    (f : ℝ → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (V x))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (f x • V x)) := by
  intro x
  have hv := (contMDiffAt_totalSpace.mp (hV x))
  rw [contMDiffAt_totalSpace]
  refine ⟨hv.1, ?_⟩
  let e := trivializationAt E (TangentSpace I) (gamma x)
  have he : gamma x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (gamma x)
  have hnear : ∀ᶠ y in 𝓝 x, gamma y ∈ e.baseSet :=
    hv.1.continuousAt (e.open_baseSet.mem_nhds he)
  apply ((hf x).smul hv.2).congr_of_eventuallyEq
  filter_upwards [hnear] with y hy
  exact (e.linear ℝ hy).2 (f y) (V y)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slice_inner_contDiff (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (V W : ∀ x, TangentSpace I (gamma x))
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (V x)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (W x))) :
    ContDiff ℝ ∞ (fun x => g.inner (gamma x) (V x) (W x)) := by
  have htotal : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (gamma x) (g.inner (gamma x) (V x) (W x))) := by
    apply ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    · exact g.contMDiff.comp hg
    · exact hV
    · exact hW
  apply contMDiff_iff_contDiff.mp
  intro x
  have hx := htotal x
  simp only [contMDiffAt_totalSpace] at hx
  exact hx.2

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem slice_velocity_contMDiff (gamma : ℝ → M)
    (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (mfderiv 𝓘(ℝ, ℝ) I gamma x (1 : ℝ))) := by
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun x : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ)) := by
    intro x
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
    (tangentMap 𝓘(ℝ, ℝ) I gamma ∘ fun x : ℝ =>
      TotalSpace.mk' ℝ (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) x (1 : ℝ))
  exact (hg.contMDiff_tangentMap (le_refl _)).comp hunit

omit [CompleteSpace E] in
private theorem slice_covAlong_contMDiff
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (gamma : ℝ → M)
    (V : ∀ x, TangentSpace I (gamma x))
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (V x))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (gamma x) (covDerivAlong g gamma V x)) := by
  have htwo := cov_fst_smooth g (fun x _ : ℝ => gamma x) (fun x _ => V x)
    (hV.comp contMDiff_fst)
  exact htwo.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
private theorem slice_space_smooth (c : CurveMap M) (J : Set ℝ)
    (hc : c.SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun x => c.lift x t) :=
  contMDiffOn_univ.mp (CurveMap.space_slice_contMDiffOn c J hc t ht)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CurveMap.speed_sq_contDiff (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => c.speed g x t ^ 2) := by
  have hg := slice_space_smooth c J hc t ht
  have hX := slice_velocity_contMDiff (fun x => c.lift x t) hg
  have hsq := slice_inner_contDiff (g t) (fun x => c.lift x t)
    (fun x => c.X x t) (fun x => c.X x t) hg hX hX
  have hfun : (fun x => c.speed g x t ^ 2) = fun x =>
      (g t).inner (c.lift x t) (c.X (I := I) x t) (c.X (I := I) x t) := by
    funext x
    rw [CurveMap.speed]
    exact Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg (g t) (c.lift x t)
      (c.X (I := I) x t))
  rw [hfun]
  exact hsq

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CurveMap.speed_contDiff (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => c.speed g x t) := by
  have hg := slice_space_smooth c J hc t ht
  have hX := slice_velocity_contMDiff (fun x => c.lift x t) hg
  have hsq := slice_inner_contDiff (g t) (fun x => c.lift x t)
    (fun x => c.X x t) (fun x => c.X x t) hg hX hX
  exact hsq.sqrt (fun x => ne_of_gt ((g t).pos _ _ (hi x t ht)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem CurveMap.unitTangent_contMDiff (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (c.lift x t) (c.unitTangent g x t)) := by
  have hg := slice_space_smooth c J hc t ht
  have hX := slice_velocity_contMDiff (fun x => c.lift x t) hg
  have hs := c.speed_contDiff g J hc hi t ht
  exact slice_smul_contMDiff (fun x => c.lift x t) (fun x => c.X x t)
    (fun x => (c.speed g x t)⁻¹)
    (hs.inv (fun x => ne_of_gt (c.speed_pos g hi x t ht))).contMDiff hX

omit [CompleteSpace E] in
theorem CurveMap.curvatureVector_contMDiff
    [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => TotalSpace.mk' E (c.lift x t) (c.curvatureVector g x t)) := by
  have hg := slice_space_smooth c J hc t ht
  have hs := c.speed_contDiff g J hc hi t ht
  have hDT := slice_covAlong_contMDiff (g t) (fun x => c.lift x t)
    (fun x => c.unitTangent g x t) (c.unitTangent_contMDiff g J hc hi t ht)
  exact slice_smul_contMDiff (fun x => c.lift x t)
    (fun x => c.Dx g (c.unitTangent g) x t) (fun x => (c.speed g x t)⁻¹)
    (hs.inv (fun x => ne_of_gt (c.speed_pos g hi x t ht))).contMDiff hDT

omit [CompleteSpace E] in
theorem CurveMap.curvatureSq_contDiff
    [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) (t : ℝ) (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => c.curvatureSq g x t) := by
  have hg := slice_space_smooth c J hc t ht
  have hH := c.curvatureVector_contMDiff g J hc hi t ht
  have hsq := slice_inner_contDiff (g t) (fun x => c.lift x t)
    (fun x => c.curvatureVector g x t) (fun x => c.curvatureVector g x t) hg hH hH
  simpa only [CurveMap.curvatureSq, CurveMap.normSq] using hsq

end SliceSmoothness

namespace CurveMap

omit [TopologicalSpace M] in
theorem lift_add_period (c : CurveMap M) (t : ℝ) :
    Function.Periodic (fun x => c.lift x t) 1 :=
  fun x => congrArg (fun z => c z t) (AddCircle.coe_add_period (1 : ℝ) x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem X_add_period (c : CurveMap M) (t x : ℝ)
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) (x + 1)) :
    c.X (I := I) (x + 1) t = c.X (I := I) x t := by
  have hd := DifferentialGeometry.Geometry.mfderiv_comp_add_apply_one
    (I := I) (γ := fun y => c.lift y t) x 1 h
  have hper : (fun y => c.lift (y + 1) t) = fun y => c.lift y t :=
    funext (fun y => c.lift_add_period t y)
  rw [hper] at hd
  exact hd.symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem speed_add_period (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) (t x : ℝ)
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) (x + 1)) :
    c.speed g (x + 1) t = c.speed g x t := by
  have hl : c.lift (x + 1) t = c.lift x t := c.lift_add_period t x
  have hX : c.X (I := I) (x + 1) t = c.X (I := I) x t := c.X_add_period t x h
  change Real.sqrt ((g t).inner (c.lift (x + 1) t) (c.X (I := I) (x + 1) t)
      (c.X (I := I) (x + 1) t)) =
    Real.sqrt ((g t).inner (c.lift x t) (c.X (I := I) x t) (c.X (I := I) x t))
  rw [hl, hX]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem unitTangent_add_period (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M)
    (t x : ℝ) (h : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) (x + 1)) :
    c.unitTangent g (x + 1) t = c.unitTangent g x t := by
  have hs : c.speed g (x + 1) t = c.speed g x t := c.speed_add_period g t x h
  have hX : c.X (I := I) (x + 1) t = c.X (I := I) x t := c.X_add_period t x h
  simp only [CurveMap.unitTangent, hs, hX]
  rfl

omit [CompleteSpace E] in
theorem Dx_add_period (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (t x : ℝ) (V : c.Field (I := I))
    (hVper : Function.Periodic (fun y => V y t) 1)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => TotalSpace.mk' E (c.lift y t) (V y t)))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) (x + 1)) :
    c.Dx g V (x + 1) t = c.Dx g V x t := by
  have hVdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun y => c.lift y t) (fun y => V y t) (x + 1)) (x + 1) :=
    differentiableAt_chartRepAt_of_contMDiff_two
      (hVsmooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (x + 1)
  have hφ : DifferentiableAt ℝ (fun s : ℝ => s + 1) x := differentiableAt_id.add_const 1
  have hcomp := covDerivAlong_comp (g t) (fun y => c.lift y t) (fun y => V y t)
    (fun s : ℝ => s + 1) x hγ hVdiff hφ
  have hF : (fun s => c.lift (s + 1) t) = fun s => c.lift s t :=
    funext (fun s => c.lift_add_period t s)
  have hW : (fun s => V (s + 1) t) = fun s => V s t := funext (fun s => hVper s)
  rw [hF, hW] at hcomp
  have hd : deriv (fun s : ℝ => s + 1) x = 1 := by simp
  rw [hd, one_smul] at hcomp
  exact hcomp.symm


omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
private theorem slice_mdifferentiableAt (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (y : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z => c.lift z t) y :=
  (slice_space_smooth c J hc t ht).mdifferentiableAt (by norm_num)

omit [CompleteSpace E] in
private theorem curvatureSq_add_period (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.curvatureSq g (x + 1) t = c.curvatureSq g x t := by
  have hγ : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z => c.lift z t) y :=
    fun y => slice_mdifferentiableAt c J hc t ht y
  have hs : c.speed g (x + 1) t = c.speed g x t := c.speed_add_period g t x (hγ (x + 1))
  have hD : c.Dx g (c.unitTangent g) (x + 1) t = c.Dx g (c.unitTangent g) x t :=
    c.Dx_add_period g t x (c.unitTangent g)
      (fun y => c.unitTangent_add_period g t y (hγ (y + 1)))
      (c.unitTangent_contMDiff g J hc hi t ht) (hγ (x + 1))
  have hH : c.curvatureVector g (x + 1) t = c.curvatureVector g x t := by
    change (c.speed g (x + 1) t)⁻¹ • c.Dx g (c.unitTangent g) (x + 1) t =
      (c.speed g x t)⁻¹ • c.Dx g (c.unitTangent g) x t
    rw [hs, hD]
    rfl
  have hl : c.lift (x + 1) t = c.lift x t := c.lift_add_period t x
  change (g t).inner (c.lift (x + 1) t) (c.curvatureVector g (x + 1) t)
      (c.curvatureVector g (x + 1) t) =
    (g t).inner (c.lift x t) (c.curvatureVector g x t) (c.curvatureVector g x t)
  rw [hH, hl]

omit [CompleteSpace E] in
theorem curvatureSq_speed_periodic (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    Function.Periodic (fun x => c.curvatureSq g x t * c.speed g x t) 1 :=
  fun x => by
    change c.curvatureSq g (x + 1) t * c.speed g (x + 1) t =
      c.curvatureSq g x t * c.speed g x t
    rw [curvatureSq_add_period g c J hc hi t ht x,
      c.speed_add_period g t x (slice_mdifferentiableAt c J hc t ht (x + 1))]

end CurveMap


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
omit [FiniteDimensional ℝ E] in
theorem neg_deriv_speed_div_sq_div_speed_eq
    {g : ℝ → SmoothRiemannianMetric I M} {c : CurveMap M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) (x : ℝ) :
    -(deriv (fun y => c.speed g y t) x / c.speed g x t ^ 2) / c.speed g x t =
      (1 / 2 : ℝ) * deriv (fun y => c.speed g y t ^ (-2 : ℤ)) x := by
  have hs := ((c.speed_contDiff g J hc hi t ht).differentiable (by simp) x).hasDerivAt
  have hn : c.speed g x t ≠ 0 := (c.speed_pos g hi x t ht).ne'
  have hd := ((hs.pow 2).inv (pow_ne_zero 2 hn)).deriv
  change deriv (fun y => (c.speed g y t ^ 2)⁻¹) x =
    -(2 * c.speed g x t ^ (2 - 1) * deriv (fun y => c.speed g y t) x) /
      (c.speed g x t ^ 2) ^ 2 at hd
  have heq : (fun y => c.speed g y t ^ (-2 : ℤ)) =
      fun y => (c.speed g y t ^ 2)⁻¹ := by
    funext y
    simp only [zpow_neg, zpow_ofNat]
  rw [heq, hd]
  simp only [Nat.reduceSub, pow_one]
  field_simp [hn]

omit [FiniteDimensional ℝ E] in
theorem iteratedDeriv_neg_deriv_speed_div_sq_div_speed
    {g : ℝ → SmoothRiemannianMetric I M} {c : CurveMap M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y =>
      -(deriv (fun z => c.speed g z t) y / c.speed g y t ^ 2) / c.speed g y t) x =
      (1 / 2 : ℝ) * iteratedDeriv (k + 1) (fun y => c.speed g y t ^ (-2 : ℤ)) x := by
  have heq : (fun y =>
      -(deriv (fun z => c.speed g z t) y / c.speed g y t ^ 2) / c.speed g y t) =
      fun y => (1 / 2 : ℝ) * deriv (fun z => c.speed g z t ^ (-2 : ℤ)) y :=
    funext (neg_deriv_speed_div_sq_div_speed_eq hc hi ht)
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_succ']

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CalculusGeometry.lean ======
