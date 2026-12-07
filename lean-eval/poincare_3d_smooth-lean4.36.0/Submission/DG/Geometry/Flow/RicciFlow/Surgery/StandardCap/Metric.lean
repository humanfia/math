-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/SmoothExtension/SmoothExtension.lean, DifferentialGeometry/Geometry/Metric/RoundPolarAlgebra.lean, DifferentialGeometry/Geometry/Metric/RoundNormal.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Metric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Separation.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Submission.DG.Geometry.Metric.RadialField
import Submission.DG.Geometry.Exponential.NormalBall.Metric
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Exponential.DiagonalExponential.FixedBasePartialDiffeomorph
import Submission.DG.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative
import Submission.DG.Geometry.Metric.Sphere.Round.BasisPoints
import Submission.DG.Geometry.Metric.Sphere.Round.Intrinsic
import Submission.DG.Geometry.Metric.Scaling
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Metric.Euclidean.Construction
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Profile

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/SmoothExtension/SmoothExtension.lean ======
section


open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_update_of_eventuallyEq [DecidableEq E] {n : ℕ∞ω} (B C : E → F) (p : E)
    (hB : ∀ x, x ≠ p → ContDiffAt ℝ n B x)
    (hC : ContDiffAt ℝ n C p)
    (hmatch : B =ᶠ[𝓝[≠] p] C) :
    ContDiff ℝ n (Function.update B p (C p)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = p
  · subst x
    apply hC.congr_of_eventuallyEq
    exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      ((Function.update_eventuallyEq_nhdsNE B p p (C p)).trans hmatch)
      (Function.update_self _ _ _)
  · apply (hB x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact Function.update_of_ne hy _ _

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/SmoothExtension/SmoothExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RoundPolarAlgebra.lean ======
section


open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem round_normal_inner_eq_radialBilinearForm (K : E →ₗᵢ[ℝ] F)
    {p : F} (hp : ‖p‖ = 1) (horth : ∀ v : E, ⟪p, K v⟫_ℝ = 0)
    {x : E} (hx : x ≠ 0) (v w : E) :
    let r := ‖x‖
    let D := fun v : E =>
      (-Real.sin (r / √2) * (⟪x, v⟫_ℝ / r / √2)) • p +
      ((Real.cos (r / √2) * (⟪x, v⟫_ℝ / r / √2) * r -
        Real.sin (r / √2) * (⟪x, v⟫_ℝ / r)) / r ^ 2) • K x +
      (Real.sin (r / √2) / r) • K v
    2 * ⟪D v, D w⟫_ℝ =
      radialBilinearForm (r⁻¹ • x) ((√2 * Real.sin (r / √2) / r) ^ 2) v w := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hroot : √(2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hroot2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have horth' (v : E) : ⟪K v, p⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  dsimp only
  simp only [radialBilinearForm_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, K.inner_map_map,
    real_inner_self_eq_norm_sq, hp, horth, horth']
  rw [real_inner_comm v x]
  field_simp
  ring_nf
  have hroot4 : (√(2 : ℝ)) ^ 4 = 4 := by
    calc
      (√(2 : ℝ)) ^ 4 = ((√(2 : ℝ)) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hroot2]; norm_num
  rw [hroot2, hroot4]
  linear_combination
    2 * ⟪x, w⟫_ℝ * ‖x‖ ^ 2 * ⟪v, x⟫_ℝ *
      (Real.sin_sq_add_cos_sq (‖x‖ * (√2)⁻¹))

end DifferentialGeometry.Geometry.Riemannian
end
-- ====== end DifferentialGeometry/Geometry/Metric/RoundPolarAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RoundNormal.lean ======
section


noncomputable section

open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Bundle Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Sphere3 := Metric.sphere (0 : E4) 1

private local instance ambientDimension : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
private local instance modelDimension : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance roundBundleInstance :
    RiemannianBundle (fun x : Sphere3 => TangentSpace (𝓡 3) x) := roundBundle

private local instance roundContinuousInstance :
    IsContinuousRiemannianBundle E3 (fun x : Sphere3 => TangentSpace (𝓡 3) x) :=
  ⟨roundMetric.inner, roundMetric.contMDiff.continuous, fun _ _ _ => rfl⟩

private local instance roundPseudo : PseudoEMetricSpace Sphere3 :=
  PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) Sphere3

private local instance roundRiemannianInstance : IsRiemannianManifold (𝓡 3) Sphere3 :=
  ⟨fun _ _ => rfl⟩

private local instance roundCompleteInstance :
    @CompleteSpace Sphere3 (@PseudoEMetricSpace.toUniformSpace _ roundPseudo) :=
  @complete_of_compact Sphere3 (@PseudoEMetricSpace.toUniformSpace _ roundPseudo) inferInstance

private theorem round_metric_norm :
    DifferentialGeometry.Geometry.Riemannian.IsMetricNorm
      (roundMetric (E := E4) (n := 3)) := round_enorm

private def normalizedFrame (p : Sphere3) : E3 ≃L[ℝ] E3 :=
  ((LinearEquiv.smulOfNeZero ℝ E3 (Real.sqrt 2)⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))).toContinuousLinearEquiv).trans
    (normalFrame (roundMetric (E := E4) (n := 3)) p)

private theorem normalizedFrame_apply (p : Sphere3) (x : E3) :
    normalizedFrame p x =
      (Real.sqrt 2)⁻¹ • normalFrame (roundMetric (E := E4) (n := 3)) p x := by
  change normalFrame (roundMetric (E := E4) (n := 3)) p ((Real.sqrt 2)⁻¹ • x) = _
  exact map_smul _ _ _

def roundNormalMap (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 3)) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  expMapIntrinsic (roundMetric (E := E4) (n := 3)) round_metric_norm p
    (normalizedFrame p x)

theorem roundNormalMap_smooth (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (roundNormalMap p) :=
  (intrinsicFiber_smooth (roundMetric (E := E4) (n := 3)) round_metric_norm p).comp
    (normalizedFrame p).toContinuousLinearMap.contMDiff

@[simp] theorem roundNormalMap_zero
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : roundNormalMap p 0 = p := by
  unfold roundNormalMap
  rw [map_zero]
  exact expMapIntrinsic_zero _ round_metric_norm p

theorem roundNormalMap_mfderiv_zero
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) (roundNormalMap p) 0 v =
      (Real.sqrt 2)⁻¹ • normalFrame (roundMetric (E := EuclideanSpace ℝ (Fin 4))
        (n := 3)) p v := by
  let F : E3 → Sphere3 := fun x =>
    expMapIntrinsic (roundMetric (E := E4) (n := 3)) round_metric_norm p x
  let L : E3 →L[ℝ] E3 := (normalizedFrame p).toContinuousLinearMap
  have hF : MDifferentiableAt (𝓡 3) (𝓡 3) F (L 0) := by
    rw [map_zero]
    exact (intrinsicFiber_smooth (roundMetric (E := E4) (n := 3))
      round_metric_norm p).contMDiffAt.mdifferentiableAt (by decide)
  have hLs : ContMDiff (𝓡 3) (𝓡 3) ∞ L := L.contMDiff
  have hL : MDifferentiableAt (𝓡 3) (𝓡 3) L 0 :=
    hLs.contMDiffAt.mdifferentiableAt (by decide)
  have hc := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) 0 hF hL
  have hFd : mfderiv (𝓡 3) (𝓡 3) F (L 0) = ContinuousLinearMap.id ℝ E3 := by
    rw [map_zero]
    exact mfderiv_expMapIntrinsic_at_zero _ round_metric_norm p
  have hLd : mfderiv (𝓡 3) (𝓡 3) L 0 = L := by
    exact L.mfderiv_eq
  rw [hFd, hLd] at hc
  have hv : mfderiv (𝓡 3) (𝓡 3) (roundNormalMap p) 0 v = normalizedFrame p v := by
    with_unfolding_all exact congrArg (fun D : E3 →L[ℝ] E3 => D v) hc
  exact hv.trans (normalizedFrame_apply p v)

theorem roundNormalMap_val
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (roundNormalMap p x : EuclideanSpace ℝ (Fin 4)) =
      Real.cos (‖x‖ / Real.sqrt 2) • (p : EuclideanSpace ℝ (Fin 4)) +
        (Real.sin (‖x‖ / Real.sqrt 2) / ‖x‖) •
          dIncl (n := 3) p (normalFrame (roundMetric (E := EuclideanSpace ℝ (Fin 4))
            (n := 3)) p x) := by
  by_cases hx : x = 0
  · subst x
    simp
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnorm : ‖dIncl (n := 3) p (normalFrame (roundMetric (E := E4) (n := 3)) p x)‖ =
      ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner, normalFrame_inner,
      real_inner_self_eq_norm_sq]
  let u : TangentSpace (𝓡 3) p :=
    ‖x‖⁻¹ • normalFrame (roundMetric (E := E4) (n := 3)) p x
  have hu : ‖dIncl (n := 3) p u‖ = 1 := by
    simp only [u, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hnorm,
      inv_mul_cancel₀ hr]
  have hmul : (‖x‖ / Real.sqrt 2) * ‖x‖⁻¹ = (Real.sqrt 2)⁻¹ := by
    field_simp
  have hinput : normalizedFrame p x = (‖x‖ / Real.sqrt 2) • u := by
    rw [normalizedFrame_apply]
    simp only [u, smul_smul, hmul]
    rfl
  unfold roundNormalMap
  rw [hinput, round_exp_val round_metric_norm p u hu]
  simp only [u, map_smul, smul_smul, div_eq_mul_inv]

section AmbientCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem norm_hasFDerivAt {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
  convert h using 1
  · simp only [Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _)]
    ext z
    simp [smul_eq_mul]
    ring

private def roundExpression (p : F) (K : E →L[ℝ] F) (y : E) : F :=
  Real.cos (‖y‖ / Real.sqrt 2) • p +
    (Real.sin (‖y‖ / Real.sqrt 2) / ‖y‖) • K y

private theorem roundExpression_fderiv (p : F) (K : E →L[ℝ] F) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (roundExpression p K) x v =
      (-(Real.sin (‖x‖ / Real.sqrt 2)) * (⟪x, v⟫_ℝ / ‖x‖ / Real.sqrt 2)) • p +
      ((Real.cos (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖ / Real.sqrt 2) * ‖x‖ -
        Real.sin (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖)) / ‖x‖ ^ 2) • K x +
      (Real.sin (‖x‖ / Real.sqrt 2) / ‖x‖) • K v := by
  have hn := norm_hasFDerivAt hx
  have hangle : HasFDerivAt (fun y : E => ‖y‖ / Real.sqrt 2)
      ((Real.sqrt 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa only [div_eq_mul_inv] using hn.mul_const (Real.sqrt 2)⁻¹
  have hcos := hangle.cos.smul_const p
  have hinv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hn
  have hratio := hangle.sin.mul hinv
  have hprod := hratio.smul K.hasFDerivAt
  have hd := hcos.add hprod
  have happ := congrArg (fun D : E →L[ℝ] F => D v) hd.fderiv
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul] at happ
  change fderiv ℝ (roundExpression p K) x v = _ at happ
  rw [happ]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hb :
      (Real.sin (‖x‖ / Real.sqrt 2) * (-(‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ)) +
        ‖x‖⁻¹ * (Real.cos (‖x‖ / Real.sqrt 2) * ((Real.sqrt 2)⁻¹ * (‖x‖⁻¹ * ⟪x, v⟫_ℝ)))) =
      ((Real.cos (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖ / Real.sqrt 2) * ‖x‖ -
        Real.sin (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖)) / ‖x‖ ^ 2) := by
    field_simp [hr]
    ring
  rw [hb]
  simp only [div_eq_mul_inv]
  module

end AmbientCalculus

private def normalAmbientFrame (p : Sphere3) : E3 →ₗᵢ[ℝ] E4 where
  toLinearMap := (dIncl (n := 3) p).toLinearMap.comp
    (normalFrame (roundMetric (E := E4) (n := 3)) p).toLinearEquiv.toLinearMap
  norm_map' x := by
    change ‖dIncl (n := 3) p (normalFrame (roundMetric (E := E4) (n := 3)) p x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner, normalFrame_inner,
      real_inner_self_eq_norm_sq]

private theorem roundNormalMap_ambient_eq (p : Sphere3) :
    (fun x => (roundNormalMap p x : E4)) =
      roundExpression (p : E4) (normalAmbientFrame p).toContinuousLinearMap := by
  funext x
  exact roundNormalMap_val p x

theorem roundNormalMap_fderiv
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => (roundNormalMap p y : EuclideanSpace ℝ (Fin 4))) x v =
      (-(Real.sin (‖x‖ / Real.sqrt 2)) * (⟪x, v⟫_ℝ / ‖x‖ / Real.sqrt 2)) •
        (p : EuclideanSpace ℝ (Fin 4)) +
      ((Real.cos (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖ / Real.sqrt 2) * ‖x‖ -
        Real.sin (‖x‖ / Real.sqrt 2) * (⟪x, v⟫_ℝ / ‖x‖)) / ‖x‖ ^ 2) •
          dIncl (n := 3) p (normalFrame (roundMetric (E := EuclideanSpace ℝ (Fin 4))
            (n := 3)) p x) +
      (Real.sin (‖x‖ / Real.sqrt 2) / ‖x‖) •
        dIncl (n := 3) p (normalFrame (roundMetric (E := EuclideanSpace ℝ (Fin 4))
          (n := 3)) p v) := by
  rw [roundNormalMap_ambient_eq]
  exact roundExpression_fderiv (p : E4) (normalAmbientFrame p).toContinuousLinearMap hx v

private def precompLinear (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 Sphere3 ∞)
    (L : E3 ≃L[ℝ] E3) : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 Sphere3 ∞ where
  toFun := fun z => Φ (L z)
  invFun := fun q => L.symm (Φ.symm q)
  source := L ⁻¹' Φ.source
  target := Φ.target
  map_source' := fun _ hz => Φ.map_source hz
  map_target' := by
    intro q hq
    change L (L.symm (Φ.symm q)) ∈ Φ.source
    rw [L.apply_symm_apply]
    exact Φ.map_target hq
  left_inv' := fun z hz =>
    (congrArg L.symm (Φ.left_inv hz)).trans (L.symm_apply_apply z)
  right_inv' := by
    intro q hq
    rw [L.apply_symm_apply]
    exact Φ.right_inv hq
  open_source := Φ.open_source.preimage L.continuous
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.comp
    L.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ hz => hz)
  contMDiffOn_invFun :=
    L.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun

def roundNormalDiffeomorph
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
  precompLinear (standardDiagonalInverseBranch (roundMetric (E := E4) (n := 3)) round_metric_norm p).fixedBasePartialDiffeomorph
    (normalizedFrame p)

theorem roundNormalDiffeomorph_apply (p : Sphere3) (x : E3) :
    roundNormalDiffeomorph p x = roundNormalMap p x := rfl

private theorem roundNormalDiffeomorph_zero_mem (p : Sphere3) :
    (0 : E3) ∈ (roundNormalDiffeomorph p).source := by
  change normalizedFrame p 0 ∈
    (standardDiagonalInverseBranch (roundMetric (E := E4) (n := 3)) round_metric_norm p).fixedBasePartialDiffeomorph.source
  rw [map_zero]
  exact DiagonalInverseBranch.fixedBasePartialDiffeomorph_zero_mem_source _

private def roundNormalChart (p : Sphere3) : NormalBallChart (I := 𝓡 3) p := by
  let Φ := roundNormalDiffeomorph p
  have hex := Metric.isOpen_iff.mp Φ.open_source 0 (roundNormalDiffeomorph_zero_mem p)
  let r := hex.choose
  have hr : 0 < r := hex.choose_spec.1
  have hsub : Metric.ball 0 r ⊆ Φ.source := hex.choose_spec.2
  exact NormalBallChart.ofHigher hr Φ hsub (roundNormalMap_zero p)

private theorem roundNormalChart_apply (p : Sphere3) :
    (roundNormalChart p).hom = roundNormalMap p := rfl

def roundNormalRadius (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  (roundNormalChart p).radius / 4

theorem roundNormalRadius_pos (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < roundNormalRadius p := div_pos (roundNormalChart p).radius_pos (by norm_num)

theorem ball_subset_roundNormalDiffeomorph_source
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (roundNormalRadius p) ⊆
      (roundNormalDiffeomorph p).source := by
  intro x hx
  apply (roundNormalChart p).ball_subset
  apply Metric.ball_subset_ball (show roundNormalRadius p ≤ (roundNormalChart p).radius from ?_) hx
  dsimp only [roundNormalRadius]
  linarith [(roundNormalChart p).radius_pos]

def roundNormalMetric (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SmoothRiemannianMetric (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  (roundNormalChart p).totalMetric
    (scaleMetric 2 (by norm_num) (roundMetric (E := E4) (n := 3)))

theorem roundNormalMetric_inner
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < roundNormalRadius p)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    (roundNormalMetric p).inner x v w =
      2 * (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).inner
        (roundNormalMap p x) (mfderiv (𝓡 3) (𝓡 3) (roundNormalMap p) x v)
        (mfderiv (𝓡 3) (𝓡 3) (roundNormalMap p) x w) := by
  have h := (roundNormalChart p).totalMetric_inner
    (scaleMetric 2 (by norm_num) (roundMetric (E := E4) (n := 3))) x
    (by simpa [roundNormalRadius, Metric.mem_ball, dist_zero_right] using hx) v w
  simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply,
    NormalBallChart.metric_apply, roundNormalChart_apply] at h
  with_unfolding_all exact h

theorem roundNormalMetric_inner_fderiv
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < roundNormalRadius p)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    (roundNormalMetric p).inner x v w =
      2 * ⟪fderiv ℝ (fun y => (roundNormalMap p y : EuclideanSpace ℝ (Fin 4))) x v,
        fderiv ℝ (fun y => (roundNormalMap p y : EuclideanSpace ℝ (Fin 4))) x w⟫_ℝ := by
  have hcoesm : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (Subtype.val : Sphere3 → E4) :=
    contMDiff_coe_sphere
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4)
      (Subtype.val : Sphere3 → E4) (roundNormalMap p x) :=
    hcoesm.contMDiffAt.mdifferentiableAt (by decide)
  have hc := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E4)) x
    hcoe ((roundNormalMap_smooth p).contMDiffAt.mdifferentiableAt (by decide))
  rw [mfderiv_eq_fderiv] at hc
  have hD (z : E3) :
      dIncl (n := 3) (roundNormalMap p x)
          (mfderiv (𝓡 3) (𝓡 3) (roundNormalMap p) x z) =
        fderiv ℝ (fun y => (roundNormalMap p y : E4)) x z := by
    exact (congrArg (fun D : E3 →L[ℝ] E4 => D z) hc).symm
  rw [roundNormalMetric_inner p hx, roundMetric_inner, hD, hD]

@[simp] theorem roundNormalMetric_inner_zero
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    (roundNormalMetric p).inner 0 v w = ⟪v, w⟫_ℝ := by
  rw [roundNormalMetric_inner p (by simpa using roundNormalRadius_pos p)]
  with_unfolding_all rw [roundNormalMap_mfderiv_zero, roundNormalMap_mfderiv_zero,
    roundNormalMap_zero]
  simp only [map_smul, smul_apply, smul_eq_mul, normalFrame_inner]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs]
  rw [Real.sq_sqrt (by norm_num)]

theorem roundNormalMetric_inner_eq_radialBilinearForm
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hxr : ‖x‖ < roundNormalRadius p) (v w : EuclideanSpace ℝ (Fin 3)) :
    (roundNormalMetric p).inner x v w =
      radialBilinearForm (‖x‖⁻¹ • x)
        ((Real.sqrt 2 * Real.sin (‖x‖ / Real.sqrt 2) / ‖x‖) ^ 2) v w := by
  rw [roundNormalMetric_inner_fderiv p hxr, roundNormalMap_fderiv p hx,
    roundNormalMap_fderiv p hx]
  exact round_normal_inner_eq_radialBilinearForm (normalAmbientFrame p)
    (norm_eq_of_mem_sphere p)
    (fun z => dIncl_orth p (normalFrame (roundMetric (E := E4) (n := 3)) p z)) hx v w

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RoundNormal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Metric.lean ======
section


noncomputable section

open Bundle Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

def metricField : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := by
  classical
  let b : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ
  exact Function.update (radialBilinearField warpingFunction) 0 b

@[simp] theorem metricField_zero (v w : E3) : metricField 0 v w = ⟪v, w⟫_ℝ := by
  simp only [metricField, Function.update_self]
  rfl

theorem metricField_of_ne_zero {x : E3} (hx : x ≠ 0) :
    metricField x = radialBilinearField warpingFunction x := by
  simp [metricField, hx]

theorem metricField_symm (x v w : E3) : metricField x v w = metricField x w v := by
  by_cases hx : x = 0
  · subst x
    simp only [metricField_zero, real_inner_comm]
  · rw [metricField_of_ne_zero hx]
    exact radialBilinearField_symm _ _ _ _

theorem metricField_pos (x : E3) {v : E3} (hv : v ≠ 0) : 0 < metricField x v v := by
  by_cases hx : x = 0
  · subst x
    rw [metricField_zero]
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  · rw [metricField_of_ne_zero hx]
    exact radialBilinearField_pos hx (warpingFunction_pos (norm_pos_iff.mpr hx)).ne' hv

theorem metricField_eq_roundNormalMetric
    (p : Metric.sphere (0 : E4) 1) {x : E3}
    (hxr : ‖x‖ < roundNormalRadius p) (hxa : ‖x‖ ≤ transitionStart) (v w : E3) :
    metricField x v w = (roundNormalMetric p).inner x v w := by
  by_cases hx : x = 0
  · subst x
    rw [metricField_zero, roundNormalMetric_inner_zero]
  · rw [metricField_of_ne_zero hx, roundNormalMetric_inner_eq_radialBilinearForm p hx hxr]
    simp only [radialBilinearField, NormedSpace.normalize,
      warpingFunction_eq_sqrt_two_mul_sin hxa]

theorem contDiff_metricField : ContDiff ℝ ∞ metricField := by
  classical
  let p : Metric.sphere (0 : E4) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let C : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun x => by exact (roundNormalMetric p).inner x
  have hC : ContDiff ℝ ∞ C := contDiff_metric_inner (roundNormalMetric p)
  have hmatch : radialBilinearField warpingFunction =ᶠ[𝓝[≠] (0 : E3)] C := by
    have hr : 0 < min (roundNormalRadius p) transitionStart :=
      lt_min (roundNormalRadius_pos p) transitionStart_pos
    have hn : ∀ᶠ x : E3 in 𝓝 0, ‖x‖ < min (roundNormalRadius p) transitionStart :=
      continuous_norm.continuousAt.eventually_lt_const (by simpa using hr)
    filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with x hx hxr
    ext v w
    change radialBilinearField warpingFunction x v w = (roundNormalMetric p).inner x v w
    rw [← metricField_of_ne_zero hx]
    exact metricField_eq_roundNormalMetric p (hxr.trans_le (min_le_left _ _))
      (hxr.le.trans (min_le_right _ _)) v w
  have hs := DifferentialGeometry.Analysis.contDiff_update_of_eventuallyEq
    (radialBilinearField warpingFunction) C 0
    (fun _ hx => contDiffAt_radialBilinearField contDiff_warpingFunction.contDiffAt hx)
    hC.contDiffAt hmatch
  have hzero : C 0 = (show E3 →L[ℝ] E3 →L[ℝ] ℝ from innerSL ℝ) := by
    ext v w
    exact roundNormalMetric_inner_zero p v w
  simpa only [metricField, hzero] using hs

def metric : SmoothRiemannianMetric (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  smoothMetricOfBilinearField metricField metricField_symm
    (fun x _ hv => metricField_pos x hv) contDiff_metricField

theorem metric_inner (x v w : E3) : metric.inner x v w = metricField x v w :=
  smoothMetricOfBilinearField_inner _ _ _ _ x v w

@[simp] theorem metric_inner_zero (v w : E3) : metric.inner 0 v w = ⟪v, w⟫_ℝ := by
  rw [metric_inner, metricField_zero]

theorem metric_inner_of_ne_zero {x : E3} (hx : x ≠ 0) (v w : E3) :
    metric.inner x v w = radialBilinearField warpingFunction x v w := by
  rw [metric_inner, metricField_of_ne_zero hx]

theorem metric_inner_round (p : Metric.sphere (0 : E4) 1) {x : E3}
    (hxr : ‖x‖ < roundNormalRadius p) (hxa : ‖x‖ ≤ transitionStart) (v w : E3) :
    metric.inner x v w = (roundNormalMetric p).inner x v w := by
  rw [metric_inner]
  exact metricField_eq_roundNormalMetric p hxr hxa v w

theorem metric_inner_cylindrical {x : E3} (hx : transitionEnd ≤ ‖x‖) (v w : E3) :
    metric.inner x v w =
      radialBilinearForm (NormedSpace.normalize x) ((Real.sqrt 2 / ‖x‖) ^ 2) v w := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (transitionEnd_pos.trans_le hx)
  rw [metric_inner_of_ne_zero hx0, radialBilinearField, warpingFunction_eq_sqrt_two hx]

theorem metric_inner_linearIsometry (f : E3 →ₗᵢ[ℝ] E3) (x v w : E3) :
    metric.inner (f x) (f v) (f w) = metric.inner x v w := by
  rw [metric_inner, metric_inner]
  by_cases hx : x = 0
  · subst x
    simp only [map_zero, metricField_zero, f.inner_map_map]
  · have hfx : f x ≠ 0 := by
      intro h
      exact hx (f.injective (h.trans f.map_zero.symm))
    rw [metricField_of_ne_zero hfx, metricField_of_ne_zero hx]
    exact radialBilinearField_linearIsometry f _ x v w

theorem metric_inner_radial (x v : E3) : metric.inner x x v = ⟪x, v⟫_ℝ := by
  by_cases hx : x = 0
  · subst x
    exact metric_inner_zero 0 v
  · rw [metric_inner_of_ne_zero hx]
    exact radialBilinearField_radial _ x v

theorem metric_inner_unit_radial {x : E3} (hx : x ≠ 0) :
    metric.inner x (NormedSpace.normalize (V := E3) x)
      (NormedSpace.normalize (V := E3) x) = 1 := by
  rw [metric_inner_of_ne_zero hx]
  exact radialBilinearField_unit_radial_self _ hx

theorem inner_sq_le_metric {x : E3} (hx : x ≠ 0) (v : E3) :
    ⟪NormedSpace.normalize x, v⟫_ℝ ^ 2 ≤ metric.inner x v v := by
  rw [metric_inner_of_ne_zero hx]
  exact inner_sq_le_radialBilinearField _ hx v

theorem metric_inner_le (x v : E3) : metric.inner x v v ≤ ‖v‖ ^ 2 := by
  by_cases hx : x = 0
  · subst x
    rw [metric_inner_zero, real_inner_self_eq_norm_sq]
  · rw [metric_inner_of_ne_zero hx]
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ha0 : 0 ≤ warpingFunction ‖x‖ / ‖x‖ :=
      (div_pos (warpingFunction_pos hr) hr).le
    have ha1 : warpingFunction ‖x‖ / ‖x‖ ≤ 1 :=
      (div_le_one hr).mpr (warpingFunction_le hr.le)
    have ha2 : (warpingFunction ‖x‖ / ‖x‖) ^ 2 ≤ 1 := by nlinarith
    simpa only [max_eq_right ha2, one_mul] using
      radialBilinearField_upper_bound warpingFunction hx v

theorem metric_inner_polar {e : E3} (he : ‖e‖ = 1)
    {v w : E3} (hv : ⟪e, v⟫_ℝ = 0) (hw : ⟪e, w⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    metric.inner (r • e) (s • e + r • v) (t • e + r • w) =
      s * t + warpingFunction r ^ 2 * ⟪v, w⟫_ℝ := by
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  rw [metric_inner_of_ne_zero (smul_ne_zero hr.ne' he0)]
  exact radialBilinearField_polar _ he hv hw hr s t

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Metric.lean ======
