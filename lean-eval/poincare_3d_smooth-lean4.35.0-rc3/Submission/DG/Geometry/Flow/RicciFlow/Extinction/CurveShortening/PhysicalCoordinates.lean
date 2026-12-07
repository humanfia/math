-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/Linear.lean, DifferentialGeometry/Analysis/Calculus/Derivative/WeightedChainRule.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalLift.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoordinateTangentVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Submission.DG.Analysis.Calculus.Cutoff.Ball
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Connection.ParallelTransport.Naturality.Pullback
import Submission.DG.Geometry.Metric.Pullback.Euclidean
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionReduction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSliceSmoothness
import Mathlib.Tactic.FieldSimp
import Submission.DG.Geometry.Comparison.Variation.Curve.TangentVariation
import Submission.DG.Analysis.Calculus.Displacement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/Linear.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ballCutoff_comp_linear_derivative_bounds (L : E →L[ℝ] ℝ)
    (center r R : ℝ) (hr : 0 ≤ r) (hrR : r < R) (x : E) :
    ‖fderiv ℝ (fun y => ballCutoff center r R (L y)) x‖ ≤ ballCutoffFDerivBound r R * ‖L‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => ballCutoff center r R (L y))) x‖ ≤
        ballCutoffFDeriv2Bound r R * ‖L‖ ^ 2 := by
  have hd (y : E) : fderiv ℝ (fun z => ballCutoff center r R (L z)) y =
      (ballCutoffFDeriv center r R (L y)).comp L :=
    ((hasFDerivAt_ballCutoff center r R (L y)).comp y L.hasFDerivAt).fderiv
  constructor
  · rw [hd x]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_ballCutoffFDeriv_le hr hrR (L x)) (norm_nonneg L))
  · have hdf := ((hasFDerivAt_ballCutoffFDeriv center r R (L x)).comp x L.hasFDerivAt).clm_comp
      (hasFDerivAt_const (c := L) (x := x))
    have he : fderiv ℝ (fderiv ℝ (fun y => ballCutoff center r R (L y))) x =
        ((ContinuousLinearMap.compL ℝ E ℝ ℝ).flip L).comp
          ((ballCutoffFDeriv2 center r R (L x)).comp L) := by
      rw [funext hd]
      simpa only [ContinuousLinearMap.comp_zero, zero_add, Function.comp_def] using hdf.fderiv
    have hpre : ‖(ContinuousLinearMap.compL ℝ E ℝ ℝ).flip L‖ ≤ ‖L‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
      intro P
      exact (ContinuousLinearMap.opNorm_comp_le P L).trans_eq (mul_comm _ _)
    rw [he]
    calc
      ‖((ContinuousLinearMap.compL ℝ E ℝ ℝ).flip L).comp
          ((ballCutoffFDeriv2 center r R (L x)).comp L)‖ ≤
          ‖L‖ * (ballCutoffFDeriv2Bound r R * ‖L‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hpre ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_ballCutoffFDeriv2_le hr hrR (L x)) (norm_nonneg L)))
            (norm_nonneg _) (norm_nonneg L))
      _ = ballCutoffFDeriv2Bound r R * ‖L‖ ^ 2 := by ring


theorem ballCutoff_comp_linear_half_radius_derivative_bounds (L : E →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) (center d : ℝ) (hd : 0 < d) (x : E) :
    ‖fderiv ℝ (fun y => ballCutoff center (d / 2) d (L y)) x‖ ≤
        4 * CutoffProfile.derivBound / d ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => ballCutoff center (d / 2) d (L y))) x‖ ≤
        16 * CutoffProfile.derivBound / d ^ 2 := by
  have hr : 0 ≤ d / 2 := by positivity
  have hrR : d / 2 < d := by linarith
  have h := ballCutoff_comp_linear_derivative_bounds L center (d / 2) d hr hrR x
  have he₁ : ballCutoffFDerivBound (d / 2) d = (8 / 3 : ℝ) * CutoffProfile.derivBound / d := by
    dsimp only [ballCutoffFDerivBound]
    field_simp
    ring
  have he₂ : ballCutoffFDeriv2Bound (d / 2) d = (88 / 9 : ℝ) * CutoffProfile.derivBound / d ^ 2 := by
    dsimp only [ballCutoffFDeriv2Bound]
    field_simp
    ring
  have hb₁ := mul_le_mul_of_nonneg_left hL (ballCutoffFDerivBound_nonneg hr hrR)
  have hb₂ := mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg L) zero_le_one).mpr hL) (ballCutoffFDeriv2Bound_nonneg hr hrR)
  rw [mul_one, he₁] at hb₁
  rw [one_pow, mul_one, he₂] at hb₂
  rw [he₁, he₂] at h
  constructor
  · refine (h.1.trans hb₁).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith [CutoffProfile.derivBound_nonneg]) hd.le
  · refine (h.2.trans hb₂).trans ?_
    exact div_le_div_of_nonneg_right (by nlinarith [CutoffProfile.derivBound_nonneg]) (sq_nonneg d)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/Linear.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/WeightedChainRule.lean ======
section


open Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem weighted_second_deriv_comp {a : ℝ → ℝ} {f : ℝ → F} {φ : F → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x)) :
    a x * deriv (fun y => a y * deriv (fun z => φ (f z)) y) x =
      fderiv ℝ (fderiv ℝ φ) (f x) (a x • deriv f x) (a x • deriv f x) +
        fderiv ℝ φ (f x) (a x • deriv (fun y => a y • deriv f y) x) := by
  have hfd := hf.differentiableAt (by norm_num)
  have hnear : (fun y => a y * deriv (fun z => φ (f z)) y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ φ (f y) (a y • deriv f y)) := by
    filter_upwards [hf.eventually (by norm_num),
      hfd.continuousAt (hφ.eventually (by norm_num))] with y hy hφy
    change ContDiffAt ℝ 2 φ (f y) at hφy
    have hd := ((hφy.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt y
      (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
    dsimp only [Function.comp_def] at hd
    rw [hd, map_smul, smul_eq_mul]
  have hφd : DifferentiableAt ℝ (fderiv ℝ φ) (f x) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfg : DifferentiableAt ℝ (fun y => a y • deriv f y) x :=
    ha.smul ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hd := ((hφd.hasFDerivAt.comp_hasDerivAt x hfd.hasDerivAt).clm_apply hfg.hasDerivAt).deriv
  dsimp only [Function.comp_def] at hd
  rw [hnear.deriv_eq, hd]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring


theorem norm_weighted_second_deriv_comp_le {a : ℝ → ℝ} {f : ℝ → F} {φ : F → ℝ} {x : ℝ}
    (ha : DifferentiableAt ℝ a x) (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x)) :
    ‖a x * deriv (fun y => a y * deriv (fun z => φ (f z)) y) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ φ) (f x)‖ * ‖a x • deriv f x‖ ^ 2 +
        ‖fderiv ℝ φ (f x)‖ * ‖a x • deriv (fun y => a y • deriv f y) x‖ := by
  rw [weighted_second_deriv_comp ha hf hφ]
  refine (norm_add_le _ _).trans (add_le_add ?_ (ContinuousLinearMap.le_opNorm _ _))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm
    (fderiv ℝ (fderiv ℝ φ) (f x)) (a x • deriv f x)) (norm_nonneg (a x • deriv f x))
  simpa only [pow_two, mul_assoc] using h

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/WeightedChainRule.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalLift.lean ======
section


noncomputable section

open Bundle Manifold
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

namespace ProductCurve

def physicalLift {M : Type*} (c : ProductCurve M) (lambda x t : ℝ) : M × ℝ :=
  (c.projection.lift x t, lambda * c.y x t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def physicalField (c : ProductCurve M) (lambda : ℝ) (V : c.Field (I := I))
    (x t : ℝ) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (c.physicalLift lambda x t) :=
  ((V x t).1, lambda * (V x t).2)

theorem physicalField_smul (c : ProductCurve M) (lambda : ℝ) (f : ℝ → ℝ → ℝ)
    (V : c.Field (I := I)) (x t : ℝ) :
    c.physicalField lambda (fun z s => f z s • V z s) x t =
      f x t • c.physicalField lambda V x t := by
  apply Prod.ext
  · rfl
  · change lambda * (f x t * (V x t).2) = f x t * (lambda * (V x t).2)
    ring

private theorem mfderiv_dilation (lambda : ℝ) (hlambda : lambda ≠ 0) (p : M × ℝ)
    (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda).toContinuousLinearEquiv.toDiffeomorph)
      p v = (v.1, lambda * v.2) := by
  let L := (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda).toContinuousLinearEquiv
  have hL : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) L.toDiffeomorph p.2 =
      L.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (L.toContinuousLinearMap : ℝ → ℝ) p.2 = _
    exact L.toContinuousLinearMap.fderiv
  change mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
    (Prod.map (id : M → M) L.toDiffeomorph) p v = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    (L.toDiffeomorph.mdifferentiable (by decide) p.2), mfderiv_id, hL]
  rfl

theorem physicalLift_eq_prodCongr (c : ProductCurve M) (lambda : ℝ) (hlambda : lambda ≠ 0)
    (x t : ℝ) :
    c.physicalLift lambda x t =
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda).toContinuousLinearEquiv.toDiffeomorph)
        (c.coverLift x t) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem physicalLift_spatial_derivative (c : ProductCurve M) (lambda : ℝ)
    (hlambda : lambda ≠ 0) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.physicalLift lambda z t) x 1 =
      c.physicalField lambda (c.X (I := I)) x t := by
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda).toContinuousLinearEquiv.toDiffeomorph
  have heq : (fun z => c.physicalLift lambda z t) = Φ ∘ (fun z => c.coverLift z t) := rfl
  rw [heq, mfderiv_comp x (Φ.mdifferentiable (by decide) _)
    (c.coverLift_space_mdifferentiableAt hc x t ht)]
  change mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (c.coverLift x t)
    (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.coverLift z t) x 1) = _
  rw [c.cover_spatial_derivative J hc x t ht, mfderiv_dilation]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem physicalLift_time_derivative (c : ProductCurve M) (lambda : ℝ)
    (hlambda : lambda ≠ 0) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) (huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t) :
    mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => c.physicalLift lambda x s) J t 1 =
      c.physicalField lambda (c.velocity (I := I) J) x t := by
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda).toContinuousLinearEquiv.toDiffeomorph
  have heq : (fun s => c.physicalLift lambda x s) = Φ ∘ (fun s => c.coverLift x s) := rfl
  rw [heq, mfderiv_comp_mfderivWithin t (Φ.mdifferentiable (by decide) _)
    (c.coverLift_time_mdifferentiableWithinAt hc x t ht) huniq]
  change mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) Φ (c.coverLift x t)
    (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s => c.coverLift x s) J t 1) = _
  rw [c.cover_time_derivative hc x t ht huniq, mfderiv_dilation]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
theorem physicalLift_inner (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda x t : ℝ) (v w : TangentSpace I (c.projection.lift x t) × ℝ) :
    (coverProductMetric (g t) 1 zero_lt_one).inner (c.physicalLift lambda x t)
      (v.1, lambda * v.2) (w.1, lambda * w.2) = c.inner g lambda x t v w := by
  rw [coverProductMetric_inner]
  change (g t).inner (c.projection.lift x t) v.1 w.1 +
    1 ^ 2 * (lambda * v.2) * (lambda * w.2) = _
  rw [ProductCurve.inner]
  ring

theorem physicalField_normSq (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (V : c.Field (I := I)) (x t : ℝ) :
    (coverProductMetric (g t) 1 zero_lt_one).inner (c.physicalLift lambda x t)
      (c.physicalField lambda V x t) (c.physicalField lambda V x t) =
        c.normSq g lambda V x t :=
  c.physicalLift_inner g lambda x t (V x t) (V x t)

theorem physicalLift_speed (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : lambda ≠ 0) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    let X := mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.physicalLift lambda z t) x 1
    Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner
      (c.physicalLift lambda x t) X X) = c.speed g lambda x t := by
  dsimp only
  rw [c.physicalLift_spatial_derivative lambda hlambda hc x t ht]
  exact congrArg Real.sqrt (c.physicalField_normSq g lambda (c.X (I := I)) x t)

end ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem coverProductMetric_eq_pullback_dilation (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    coverProductMetric g lambda hlambda =
      Diffeomorph.pullbackMetric (g.prod (euclideanMetric (E := ℝ)))
        ((Diffeomorph.refl I M ∞).prodCongr
          (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda.ne').toContinuousLinearEquiv.toDiffeomorph) :=
  (Diffeomorph.pullbackMetric_prod_euclidean_smul g lambda hlambda.ne').symm

namespace ProductCurve

set_option backward.isDefEq.respectTransparency false in
theorem physicalLift_covariantDerivative [I.Boundaryless] (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (t : ℝ) (V : c.Field (I := I))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨c.coverLift x t, V x t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))))
    (x : ℝ) :
    covDerivAlong (coverProductMetric (g t) 1 zero_lt_one)
      (fun z => c.physicalLift lambda z t) (fun z => c.physicalField lambda V z t) x =
        c.physicalField lambda (c.Dx g V) x t := by
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda.ne').toContinuousLinearEquiv.toDiffeomorph
  have hmetric : Diffeomorph.pullbackMetric (coverProductMetric (g t) 1 zero_lt_one) Φ =
      coverProductMetric (g t) lambda hlambda := by
    have hunit : coverProductMetric (g t) 1 zero_lt_one =
        (g t).prod (euclideanMetric (E := ℝ)) := by
      apply SmoothRiemannianMetric.ext_inner
      intro p v w
      rw [coverProductMetric_inner, SmoothRiemannianMetric.prod_inner,
        euclideanMetric_inner, Real.inner_apply]
      ring
    rw [hunit]
    exact (coverProductMetric_eq_pullback_dilation (g t) lambda hlambda).symm
  have hfield := mdifferentiableAt_tangentField_iff.mp
    (hV.contMDiffAt.mdifferentiableAt (by simp) (x := x))
  have hnat := covAlong_natMDiff (coverProductMetric (g t) 1 zero_lt_one) Φ
    (fun z => c.coverLift z t) (fun z => V z t) x hfield.1 hfield.2
  rw [hmetric, c.cover_covariantDerivative_of_boundaryless g lambda hlambda t V hV x] at hnat
  simp only [Φ, mfderiv_dilation] at hnat
  convert hnat.symm using 1 <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem physicalLift_Ds [I.Boundaryless] (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J)
    (V : c.Field (I := I))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨c.coverLift x t, V x t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))))
    (x : ℝ) :
    let X := mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.physicalLift lambda z t) x 1
    (Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner
      (c.physicalLift lambda x t) X X))⁻¹ •
      covDerivAlong (coverProductMetric (g t) 1 zero_lt_one)
        (fun z => c.physicalLift lambda z t) (fun z => c.physicalField lambda V z t) x =
          c.physicalField lambda (c.Ds g lambda V) x t := by
  dsimp only
  rw [c.physicalLift_speed g lambda hlambda.ne' hc x t ht,
    c.physicalLift_covariantDerivative g lambda hlambda t V hV x]
  exact (c.physicalField_smul lambda (fun z s => (c.speed g lambda z s)⁻¹)
    (c.Dx g V) x t).symm

theorem physicalLift_unitTangent (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : lambda ≠ 0)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    let X := mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun z => c.physicalLift lambda z t) x 1;
    (Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner
      (c.physicalLift lambda x t) X X))⁻¹ • X =
        c.physicalField lambda (c.unitTangent g lambda) x t := by
  dsimp only
  rw [c.physicalLift_speed g lambda hlambda hc x t ht,
    c.physicalLift_spatial_derivative lambda hlambda hc x t ht]
  exact (c.physicalField_smul lambda (fun z s => (c.speed g lambda z s)⁻¹)
    (c.X (I := I)) x t).symm

variable [I.Boundaryless]

theorem physicalLift_iteratedDs (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (V : c.Field (I := I))
    (hV : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨c.coverLift x t, V x t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)))) (m : ℕ) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1;
    let Ds := fun (W : (x : ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x)) x =>
      (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ W x;
    Ds^[m] (fun x => c.physicalField lambda V x t) =
      fun x => c.physicalField lambda (c.iteratedDs g lambda m V) x t := by
  let γ := fun x => c.physicalLift lambda x t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1
  let D := fun (W : (x : ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x)) x =>
    (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ W x
  change D^[m] (fun x => c.physicalField lambda V x t) = _
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simpa only [iteratedDs, Function.iterate_succ_apply'] using
      c.physicalLift_Ds g lambda hlambda hc t ht (c.iteratedDs g lambda m V)
        (c.cover_iteratedDs_contMDiff g lambda hlambda hc hi V t ht hV m) x

theorem physicalLift_curvatureVector (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1;
    let T := fun x => (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • X x;
    (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ T x =
      c.physicalField lambda (c.curvatureVector g lambda) x t := by
  dsimp only
  have hT := funext (c.physicalLift_unitTangent g lambda hlambda.ne' hc t ht)
  rw [hT]
  exact c.physicalLift_Ds g lambda hlambda hc t ht (c.unitTangent g lambda)
    (c.cover_unitTangent_contMDiff g lambda hlambda hc hi t ht) x

theorem physicalLift_solution_equation (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J) (t : ℝ) (ht : t ∈ J)
    (huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t) (x : ℝ) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1;
    let T := fun x => (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • X x;
    mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun s => c.physicalLift lambda x s) J t 1 =
        (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ T x := by
  dsimp only
  rw [c.physicalLift_time_derivative lambda hlambda.ne' hc.smooth x t ht huniq,
    c.physicalLift_curvatureVector g lambda hlambda hc.smooth hc.immersed t ht x]
  exact congrArg (fun v => (v.1, lambda * v.2)) (hc.equation x t ht)

theorem physicalLift_iteratedDs_curvature_normSq (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (m : ℕ) (x : ℝ) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1;
    let T := fun x => (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • X x;
    let Ds := fun (W : (x : ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x)) x =>
      (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ W x;
    let W := Ds^[m] (Ds T);
    G.inner (γ x) (W x) (W x) =
      c.normSq g lambda (c.iteratedDs g lambda m (c.curvatureVector g lambda)) x t := by
  let γ := fun x => c.physicalLift lambda x t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1
  let T := fun x => (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • X x
  let D := fun (W : (x : ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x)) x =>
    (Real.sqrt (G.inner (γ x) (X x) (X x)))⁻¹ • covDerivAlong G γ W x
  have hH : D T = fun x => c.physicalField lambda (c.curvatureVector g lambda) x t :=
    funext (c.physicalLift_curvatureVector g lambda hlambda hc hi t ht)
  have hiter := c.physicalLift_iteratedDs g lambda hlambda hc hi t ht
    (c.curvatureVector g lambda) (c.cover_curvatureVector_contMDiff g lambda hlambda hc hi t ht) m
  change G.inner (γ x) ((D^[m] (D T)) x) ((D^[m] (D T)) x) = _
  rw [hH, hiter]
  exact c.physicalField_normSq g lambda (c.iteratedDs g lambda m (c.curvatureVector g lambda)) x t

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoordinateTangentVariation.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [I.Boundaryless] in
theorem physical_unitTangent_contMDiff (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨c.physicalLift lambda x t, c.physicalField lambda (c.unitTangent g lambda) x t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) := by
  let γ := fun x => c.physicalLift lambda x t
  let X := fun x => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x (1 : ℝ)
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda.ne').toContinuousLinearEquiv.toDiffeomorph
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ :=
    Φ.contMDiff.comp (c.coverLift_space_contMDiff hc t ht)
  have hX : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun x => (⟨γ x, X x⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    fun x => (hγ x).velocityLift (m := ∞) (by simp)
  have hs := (c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).inv
    (fun x => (c.speed_pos_of_immersedOn g lambda hlambda hi x t ht).ne')
  apply (hs.contMDiff.smul_bundle hX).congr
  intro x
  have heq := c.physicalLift_unitTangent g lambda hlambda.ne' hc t ht x
  dsimp only at heq
  rw [c.physicalLift_speed g lambda hlambda.ne' hc x t ht] at heq
  exact congrArg (fun W => (⟨γ x, W⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) heq.symm

omit [I.Boundaryless] in
theorem physical_unitTangent_inner_self (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    (coverProductMetric (g t) 1 zero_lt_one).inner (c.physicalLift lambda x t)
      (c.physicalField lambda (c.unitTangent g lambda) x t)
      (c.physicalField lambda (c.unitTangent g lambda) x t) = 1 := by
  let γ := fun x => c.physicalLift lambda x t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let X := mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x (1 : ℝ)
  have hv := c.speed_pos_of_immersedOn g lambda hlambda hi x t ht
  have hs : Real.sqrt (G.inner (γ x) X X) = c.speed g lambda x t :=
    c.physicalLift_speed g lambda hlambda.ne' hc x t ht
  have hn : G.inner (γ x) X X = c.speed g lambda x t ^ 2 := by
    rw [← hs, Real.sq_sqrt (metric_inner_self_nonneg G (γ x) X)]
  have heq := c.physicalLift_unitTangent g lambda hlambda.ne' hc t ht x
  dsimp only at heq
  rw [c.physicalLift_speed g lambda hlambda.ne' hc x t ht] at heq
  rw [← heq]
  change G.inner (γ x) ((c.speed g lambda x t)⁻¹ • X) ((c.speed g lambda x t)⁻¹ • X) = 1
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hn]
  field_simp

theorem physical_unitTangent_covariant_norm (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let V := fun x => c.physicalField lambda (c.unitTangent g lambda) x t;
    Real.sqrt (G.inner (γ x) (covDerivAlong G γ V x) (covDerivAlong G γ V x)) =
      c.curvature g lambda x t * c.speed g lambda x t := by
  let γ := fun x => c.physicalLift lambda x t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let V := fun x => c.physicalField lambda (c.unitTangent g lambda) x t
  have hv := c.speed_pos_of_immersedOn g lambda hlambda hi x t ht
  have hDs := c.physicalLift_Ds g lambda hlambda hc t ht (c.unitTangent g lambda)
    (c.cover_unitTangent_contMDiff g lambda hlambda hc hi t ht) x
  dsimp only at hDs
  rw [c.physicalLift_speed g lambda hlambda.ne' hc x t ht] at hDs
  have heq : covDerivAlong G γ V x =
      c.speed g lambda x t • c.physicalField lambda (c.curvatureVector g lambda) x t := by
    calc
      covDerivAlong G γ V x = c.speed g lambda x t •
          ((c.speed g lambda x t)⁻¹ • covDerivAlong G γ V x) := by
        rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
      _ = _ := congrArg (fun W => c.speed g lambda x t • W) hDs
  dsimp only
  change Real.sqrt (G.inner (γ x) (covDerivAlong G γ V x) (covDerivAlong G γ V x)) = _
  rw [heq]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le,
    c.physicalField_normSq g lambda (c.curvatureVector g lambda) x t]
  exact mul_comm _ _

theorem integral_norm_deriv_normalize_physical_unitTangent_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ)
    {p q C K : ℝ} (hpq : p ≤ q) (hC : 0 < C) (hK : 0 ≤ K) :
    let γ := fun x => c.physicalLift lambda x t;
    let G := coverProductMetric (g t) 1 zero_lt_one;
    let V := fun x => c.physicalField lambda (c.unitTangent g lambda) x t;
    (∀ x ∈ Icc p q, γ x ∈ (chartAt (ModelProd H ℝ) β).source) →
    (∀ x ∈ Icc p q, ∀ W : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x),
      Real.sqrt (G.inner (γ x) W W) ≤
        C * ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
          ℝ (γ x) W)‖) →
    (∀ x ∈ Icc p q, ∀ W : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x) W)‖ ≤ C * Real.sqrt (G.inner (γ x) W W)) →
    (∀ x ∈ Icc p q, ∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (chartCurve (I := I.prod 𝓘(ℝ, ℝ)) β γ x))‖ ≤
        K * ‖A u‖ * ‖A v‖) →
    (∫ x in p..q, ‖deriv (fun s => NormedSpace.normalize (A (chartRepAtBase β γ V s))) x‖) ≤
      C ^ 2 * c.arcTotalCurvature g lambda p q t + K * C * c.arcLength g lambda p q t := by
  dsimp only
  intro hβ hlower hupper hΓ
  let γ := fun x => c.physicalLift lambda x t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let V := fun x => c.physicalField lambda (c.unitTangent g lambda) x t
  have hV := physical_unitTangent_contMDiff c g lambda hlambda hc hi t ht
  have h := DifferentialGeometry.Geometry.Riemannian.Variation.integral_norm_deriv_normalize_chartRepAtBase_le
    G A β hpq hC hK (fun x _ => (hV x).of_le (by simp)) hβ
    (fun x _ => physical_unitTangent_inner_self c g lambda hlambda hc hi t ht x) hlower hupper hΓ
  have hcov : (fun x => Real.sqrt (G.inner (γ x) (covDerivAlong G γ V x) (covDerivAlong G γ V x))) =
      fun x => c.curvature g lambda x t * c.speed g lambda x t :=
    funext (physical_unitTangent_covariant_norm c g lambda hlambda hc hi t ht)
  have hspeed : (fun x => Real.sqrt (G.inner (γ x)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x (1 : ℝ)))) = fun x => c.speed g lambda x t :=
    funext (fun x => c.physicalLift_speed g lambda hlambda.ne' hc x t ht)
  rw [hcov, hspeed] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CoordinateTangentVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalCoordinates.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open MeasureTheory (volume ae_of_all)
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem contDiffWithinAt_physical_chart (c : ProductCurve M) (lambda : ℝ)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (hβ : c.physicalLift lambda x t ∈ (chartAt (ModelProd H ℝ) β).source) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × ℝ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda p.1 p.2)))
      (univ ×ˢ J) (x, t) := by
  have hp : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.physicalLift lambda p.1 p.2) (univ ×ˢ J) (x, t) :=
    (hc.1 (x, t) ⟨mem_univ _, ht⟩).prodMk
      (contDiffWithinAt_const.mul (hc.2 (x, t) ⟨mem_univ _, ht⟩)).contMDiffWithinAt
  exact A.contDiff.contDiffAt.comp_contDiffWithinAt (x, t)
    (contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((contMDiffAt_extChartAt' hβ).comp_contMDiffWithinAt (x, t) hp))

omit [I.Boundaryless] in
theorem physical_chart_arclength_derivative (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (hβ : c.physicalLift lambda x t ∈ (chartAt (ModelProd H ℝ) β).source) :
    (c.speed g lambda x t)⁻¹ •
        deriv (fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y t))) x =
      A (chartRepAtBase β (fun y => c.physicalLift lambda y t)
        (fun y => c.physicalField lambda (c.unitTangent g lambda) y t) x) := by
  let γ := fun y => c.physicalLift lambda y t
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda.ne').toContinuousLinearEquiv.toDiffeomorph
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ :=
    Φ.contMDiff.comp (c.coverLift_space_contMDiff hc t ht)
  have hu : DifferentiableAt ℝ (fun y => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y)) x :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hβ).comp x (hγ x))).differentiableAt
      (by simp)
  have hvel := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv hγ β hβ
  have hT := c.physicalLift_unitTangent g lambda hlambda.ne' hc t ht x
  dsimp only at hT
  rw [c.physicalLift_speed g lambda hlambda.ne' hc x t ht] at hT
  have hderiv : deriv (fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y))) x =
      A (deriv (fun y => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y)) x) :=
    (A.hasFDerivAt.comp_hasDerivAt x hu.hasDerivAt).deriv
  rw [hderiv]
  change (c.speed g lambda x t)⁻¹ • A (deriv (fun y => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y)) x) =
    A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt ℝ (γ x)
      (c.physicalField lambda (c.unitTangent g lambda) x t))
  rw [← hT, map_smul, map_smul]
  exact congrArg (fun v => (c.speed g lambda x t)⁻¹ • A v) hvel.symm


omit [I.Boundaryless] in
theorem norm_physical_chart_arclength_derivative_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (hβ : c.physicalLift lambda x t ∈ (chartAt (ModelProd H ℝ) β).source) {C : ℝ}
    (hupper : ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (c.physicalLift lambda x t),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (c.physicalLift lambda x t) V)‖ ≤
          C * Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner
            (c.physicalLift lambda x t) V V)) :
    ‖(c.speed g lambda x t)⁻¹ •
      deriv (fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y t))) x‖ ≤ C := by
  rw [c.physical_chart_arclength_derivative g lambda hlambda hc A β x t ht hβ]
  have h := hupper (c.physicalField lambda (c.unitTangent g lambda) x t)
  rw [c.physical_unitTangent_inner_self g lambda hlambda hc hi t ht x, Real.sqrt_one, mul_one] at h
  exact h

omit [I.Boundaryless] in
theorem norm_physical_chart_sub_le_arcLength (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q t C : ℝ} (hpq : p ≤ q) (ht : t ∈ J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) :
    let γ := fun y => c.physicalLift lambda y t
    let W := fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y))
    (∀ y ∈ Icc p q, γ y ∈ (chartAt (ModelProd H ℝ) β).source) →
    (∀ y ∈ Ioo p q, ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ y) v)‖ ≤ C * Real.sqrt ((coverProductMetric (g t) 1 zero_lt_one).inner (γ y) v v)) →
    ‖W q - W p‖ ≤ C * c.arcLength g lambda p q t := by
  dsimp only
  intro hchart hupper
  let W := fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y t))
  have hW (y : ℝ) (hy : y ∈ Icc p q) : ContDiffAt ℝ ∞ W y := by
    apply contDiffWithinAt_univ.mp
    exact (c.contDiffWithinAt_physical_chart lambda hc A β y t ht (hchart y hy)).comp
      (f := fun z : ℝ => (z, t)) y (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun z _ => ⟨mem_univ z, ht⟩)
  have hv : IntervalIntegrable (fun y => C * c.speed g lambda y t) volume p q :=
    ((c.speed_contDiff_of_immersedOn g lambda hlambda hc hi t ht).continuous.const_mul C).intervalIntegrable _ _
  have hd (y : ℝ) (hy : y ∈ Ioo p q) : ‖deriv W y‖ ≤ C * c.speed g lambda y t := by
    have hs := c.speed_pos_of_immersedOn g lambda hlambda hi y t ht
    have h := c.norm_physical_chart_arclength_derivative_le g lambda hlambda hc hi A β y t ht
      (hchart y (Ioo_subset_Icc_self hy)) (hupper y hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at h
    calc
      ‖deriv W y‖ = c.speed g lambda y t * ((c.speed g lambda y t)⁻¹ * ‖deriv W y‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ ≤ c.speed g lambda y t * C := mul_le_mul_of_nonneg_left h hs.le
      _ = C * c.speed g lambda y t := mul_comm _ _
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hpq
    (fun y hy => (hW y hy).continuousAt.continuousWithinAt)
    (fun y hy => ((hW y (Ioo_subset_Icc_self hy)).differentiableAt (by simp)).differentiableWithinAt)
    (ae_of_all _ hd) hv
  exact h.trans_eq (intervalIntegral.integral_const_mul _ _)


theorem norm_physical_chart_second_arclength_derivative_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) :
    let γ := fun y => c.physicalLift lambda y t
    let G := coverProductMetric (g t) 1 zero_lt_one
    let W := fun y => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y))
    γ x ∈ (chartAt (ModelProd H ℝ) β).source →
    (∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x) V)‖ ≤ C * Real.sqrt (G.inner (γ x) V V)) →
    (∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x)))‖ ≤
        K * ‖A u‖ * ‖A v‖) →
    ‖(c.speed g lambda x t)⁻¹ •
      deriv (fun y => (c.speed g lambda y t)⁻¹ • deriv W y) x‖ ≤
        C * c.curvature g lambda x t + K * C ^ 2 := by
  dsimp only
  intro hβ hupper hΓ
  let γ := fun y => c.physicalLift lambda y t
  let G := coverProductMetric (g t) 1 zero_lt_one
  let V := fun y => c.physicalField lambda (c.unitTangent g lambda) y t
  let u := chartCurve (I := I.prod 𝓘(ℝ, ℝ)) β γ
  let w := fun y => A (chartRepAtBase β γ V y)
  let L := (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt ℝ (γ x)
  let D := covDerivAlong G γ V x
  have hv := c.speed_pos_of_immersedOn g lambda hlambda hi x t ht
  have hV := c.physical_unitTangent_contMDiff g lambda hlambda hc hi t ht
  have hdiff := mdifferentiableAt_tangentField_iff.mp
    ((hV x).mdifferentiableAt (by simp))
  have hrep := chartRep_base_diff γ V x β hdiff.1 hβ hdiff.2
  have hcoord : L D = deriv (chartRepAtBase β γ V) x +
      chartChristoffelContraction G β (deriv u x) (chartRepAtBase β γ V x) (u x) := by
    rw [show L D = L (covDerivAlong G γ V x) from rfl,
      ← covDeriv_chartAt G γ V x β hdiff.1 hβ hdiff.2]
    have hmem : γ x ∈ (trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).baseSet := by
      rwa [TangentBundle.trivializationAt_baseSet]
    rw [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt_symmL
      (R := ℝ) hmem]
    rfl
  have hderiv : deriv w x = A (L D) -
      A (chartChristoffelContraction G β (deriv u x) (chartRepAtBase β γ V x) (u x)) := by
    have hd : deriv w x = A (deriv (chartRepAtBase β γ V) x) :=
      (A.hasFDerivAt.comp_hasDerivAt x hrep.hasDerivAt).deriv
    rw [hd, hcoord, map_add, add_sub_cancel_right]
  have hw : ‖w x‖ ≤ C := by
    have h : ‖A (L (V x))‖ ≤ C * Real.sqrt (G.inner (γ x) (V x) (V x)) := hupper (V x)
    have hu : G.inner (γ x) (V x) (V x) = 1 :=
      c.physical_unitTangent_inner_self g lambda hlambda hc hi t ht x
    rw [hu, Real.sqrt_one, mul_one] at h
    exact h
  have hvel : ‖A (deriv u x)‖ ≤ C * c.speed g lambda x t := by
    have he := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
      hdiff.1 β hβ
    calc
      ‖A (deriv u x)‖ = ‖A (L (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1))‖ :=
        congrArg (fun v => ‖A v‖) he.symm
      _ ≤ C * Real.sqrt (G.inner (γ x)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1)
          (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ x 1)) := hupper _
      _ = C * c.speed g lambda x t := congrArg (fun v => C * v)
        (c.physicalLift_speed g lambda hlambda.ne' hc x t ht)
  have hD : ‖A (L D)‖ ≤ C * (c.curvature g lambda x t * c.speed g lambda x t) := by
    have h := hupper D
    rw [c.physical_unitTangent_covariant_norm g lambda hlambda hc hi t ht x] at h
    exact h
  have hGbound : ‖A (chartChristoffelContraction G β (deriv u x) (chartRepAtBase β γ V x) (u x))‖ ≤
      K * (C * c.speed g lambda x t) * C := by
    refine (hΓ (deriv u x) (chartRepAtBase β γ V x)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvel hK) hw (norm_nonneg _) (by positivity)
  have hbound : ‖deriv w x‖ ≤ c.speed g lambda x t * (C * c.curvature g lambda x t + K * C ^ 2) := by
    rw [hderiv]
    refine (norm_sub_le _ _).trans ((add_le_add hD hGbound).trans_eq ?_)
    ring
  have hcont : ContinuousAt γ x := (contMDiffAt_tangentField_iff.mp (hV x)).1.continuousAt
  have heq : (fun y => (c.speed g lambda y t)⁻¹ •
      deriv (fun z => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ z))) y) =ᶠ[𝓝 x] w := by
    filter_upwards [hcont.preimage_mem_nhds ((chartAt (ModelProd H ℝ) β).open_source.mem_nhds hβ)] with y hy
    exact c.physical_chart_arclength_derivative g lambda hlambda hc A β y t ht hy
  rw [heq.deriv_eq]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  have h := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hv.le)
  simpa only [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul] using h


omit [I.Boundaryless] in
theorem norm_physical_chart_time_derivative_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueDiffWithinAt ℝ J t) {C : ℝ} :
    let γ := fun τ => c.physicalLift lambda x τ
    let G := coverProductMetric (g t) 1 zero_lt_one
    γ t ∈ (chartAt (ModelProd H ℝ) β).source →
    (∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ t),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ t) V)‖ ≤ C * Real.sqrt (G.inner (γ t) V V)) →
    ‖derivWithin (fun τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ τ))) J t‖ ≤
      C * c.curvature g lambda x t := by
  dsimp only
  intro hβ hupper
  let γ := fun τ => c.physicalLift lambda x τ
  let Φ := (Diffeomorph.refl I M ∞).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ lambda hlambda.ne').toContinuousLinearEquiv.toDiffeomorph
  have hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ J t :=
    (Φ.mdifferentiable (by simp) _).comp_mdifferentiableWithinAt t
      (c.coverLift_time_mdifferentiableWithinAt hc.smooth x t ht)
  have hu : DifferentiableWithinAt ℝ
      (fun τ => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ τ)) J t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((mdifferentiableAt_extChartAt (I := I.prod 𝓘(ℝ, ℝ)) (x := β) hβ).comp_mdifferentiableWithinAt t hγ)
  have he := MFDerivAlongCurve.chartCoord_mfderivWithin_along_curve_eq_fderivWithin
    hγ hγ.continuousWithinAt huniq.uniqueMDiffWithinAt hβ
  have htime : derivWithin (fun τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ τ))) J t =
      A (derivWithin (fun τ => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ τ)) J t) :=
    (A.hasFDerivAt.comp_hasDerivWithinAt t hu.hasDerivWithinAt).derivWithin huniq
  have hspeed := c.physicalLift_time_derivative lambda hlambda.ne' hc.smooth x t ht huniq.uniqueMDiffWithinAt
  have hfield : c.physicalField lambda (c.velocity J) x t =
      c.physicalField lambda (c.curvatureVector g lambda) x t :=
    congrArg (fun v : TangentSpace I (c.projection.lift x t) × ℝ => (v.1, lambda * v.2))
      (hc.equation x t ht)
  have hspeed' := hspeed.trans hfield
  have he' : A (derivWithin (fun τ => extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ τ)) J t) =
      A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (c.physicalLift lambda x t) (c.physicalField lambda (c.curvatureVector g lambda) x t)) := by
    exact (congrArg A he.symm).trans (congrArg
      (fun V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ t) =>
        A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
          ℝ (γ t) V)) hspeed')
  rw [htime, he']
  have h := hupper (c.physicalField lambda (c.curvatureVector g lambda) x t)
  rw [c.physicalField_normSq g lambda (c.curvatureVector g lambda) x t] at h
  exact h

theorem physical_chart_cutoff_derivative_bound (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueDiffWithinAt ℝ J t) {C B D₁ D₂ : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (φ : F → ℝ) :
    let γ := fun y τ => c.physicalLift lambda y τ
    let G := coverProductMetric (g t) 1 zero_lt_one
    let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ))
    γ x t ∈ (chartAt (ModelProd H ℝ) β).source →
    (∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x t),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x t) V)‖ ≤ C * Real.sqrt (G.inner (γ x t) V V)) →
    (∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x t)))‖ ≤
        B * ‖A u‖ * ‖A v‖) →
    ContDiffAt ℝ 2 φ (W x t) →
    ‖fderiv ℝ φ (W x t)‖ ≤ D₁ →
    ‖fderiv ℝ (fderiv ℝ φ) (W x t)‖ ≤ D₂ →
    ‖derivWithin (fun τ => φ (W x τ)) J t‖ +
      ‖c.ds g lambda (c.ds g lambda (fun y τ => φ (W y τ))) x t‖ ≤
        2 * D₁ * C * c.curvature g lambda x t + (D₂ + D₁ * B) * C ^ 2 := by
  dsimp only
  intro hβ hupper hΓ hφ hD₁ hD₂
  let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y τ))
  have hW : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => W p.1 p.2) (univ ×ˢ J) (x, t) :=
    c.contDiffWithinAt_physical_chart lambda hc.smooth A β x t ht hβ
  have hspace : ContDiffAt ℝ ∞ (fun y => W y t) x := by
    apply contDiffWithinAt_univ.mp
    exact hW.comp (f := fun y : ℝ => (y, t)) x (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
      (fun y _ => ⟨mem_univ y, ht⟩)
  have htime : ContDiffWithinAt ℝ ∞ (fun τ => W x τ) J t :=
    hW.comp (f := fun τ : ℝ => (x, τ)) t (contDiffWithinAt_const.prodMk contDiffWithinAt_id) (fun τ hτ => ⟨mem_univ x, hτ⟩)
  have hD₁nn : 0 ≤ D₁ := (norm_nonneg (fderiv ℝ φ (W x t))).trans hD₁
  have hD₂nn : 0 ≤ D₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) (W x t))).trans hD₂
  have hdtime := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivWithinAt t
    (htime.differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin huniq
  dsimp only [Function.comp_def] at hdtime
  have htimebound : ‖derivWithin (fun τ => φ (W x τ)) J t‖ ≤ D₁ * (C * c.curvature g lambda x t) := by
    rw [hdtime]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hD₁
      (c.norm_physical_chart_time_derivative_le g lambda hlambda hc A β x t ht huniq hβ hupper)
      (norm_nonneg _) hD₁nn)
  have hv := c.speed_pos_of_immersedOn g lambda hlambda hc.immersed x t ht
  have ha : DifferentiableAt ℝ (fun y => (c.speed g lambda y t)⁻¹) x :=
    ((c.speed_contDiff_of_immersedOn g lambda hlambda hc.smooth hc.immersed t ht).differentiable
      (by simp) x).inv hv.ne'
  have hspacenorm := c.norm_physical_chart_arclength_derivative_le g lambda hlambda hc.smooth hc.immersed
    A β x t ht hβ hupper
  have hspace2norm := c.norm_physical_chart_second_arclength_derivative_le g lambda hlambda hc.smooth
    hc.immersed A β x t ht hC hB hβ hupper hΓ
  have hchain := DifferentialGeometry.Analysis.norm_weighted_second_deriv_comp_le ha
    (hspace.of_le (WithTop.coe_le_coe.mpr le_top)) hφ
  have hspatial : ‖c.ds g lambda (c.ds g lambda (fun y τ => φ (W y τ))) x t‖ ≤
      D₂ * C ^ 2 + D₁ * (C * c.curvature g lambda x t + B * C ^ 2) := by
    refine hchain.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hD₂ ((sq_le_sq₀ (norm_nonneg _) hC).mpr hspacenorm)
        (sq_nonneg _) hD₂nn
    · exact mul_le_mul hD₁ hspace2norm (norm_nonneg _) hD₁nn
  refine (add_le_add htimebound hspatial).trans_eq ?_
  ring


theorem physical_axial_cutoff_derivative_bound (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueDiffWithinAt ℝ J t) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (center d : ℝ) (hd : 0 < d) :
    let γ := fun y τ => c.physicalLift lambda y τ
    let G := coverProductMetric (g t) 1 zero_lt_one
    let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ))
    let φ := fun y τ => ballCutoff center (d / 2) d (L (W y τ))
    γ x t ∈ (chartAt (ModelProd H ℝ) β).source →
    (∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x t),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x t) V)‖ ≤ C * Real.sqrt (G.inner (γ x t) V V)) →
    (∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x t)))‖ ≤
        B * ‖A u‖ * ‖A v‖) →
    ‖derivWithin (φ x) J t‖ + ‖c.ds g lambda (c.ds g lambda φ) x t‖ ≤
      (8 * CutoffProfile.derivBound * C / d) * c.curvature g lambda x t +
        (16 * CutoffProfile.derivBound / d ^ 2 + 4 * CutoffProfile.derivBound * B / d) * C ^ 2 := by
  dsimp only
  intro hβ hupper hΓ
  have hprofile : ContDiff ℝ ∞ (fun w => ballCutoff center (d / 2) d (L w)) :=
    (ballCutoff_contDiff center (d / 2) d).comp L.contDiff
  have hb := ballCutoff_comp_linear_half_radius_derivative_bounds L hL center d hd
    (A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda x t)))
  have h := c.physical_chart_cutoff_derivative_bound g lambda hlambda hc A β x t ht huniq hC hB
    (fun w => ballCutoff center (d / 2) d (L w)) hβ hupper hΓ
    (hprofile.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hb.1 hb.2
  refine h.trans_eq ?_
  ring

theorem physical_axial_cutoff_derivative_bound_of_curvatureSq_le (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (x t : ℝ) (ht : t ∈ J)
    (huniq : UniqueDiffWithinAt ℝ J t) {C B K τ r : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B) (hK : 0 ≤ K) (hτ : 0 < τ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcurv : c.curvatureSq g lambda x t ≤ K / τ)
    (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (center : ℝ) :
    let γ := fun y σ => c.physicalLift lambda y σ
    let G := coverProductMetric (g t) 1 zero_lt_one
    let W := fun y σ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y σ))
    let d := r / (8 * C)
    let φ := fun y σ => ballCutoff center (d / 2) d (L (W y σ))
    γ x t ∈ (chartAt (ModelProd H ℝ) β).source →
    (∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ x t),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ x t) V)‖ ≤ C * Real.sqrt (G.inner (γ x t) V V)) →
    (∀ u v : E × ℝ,
      ‖A (chartChristoffelContraction G β u v (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ x t)))‖ ≤
        B * ‖A u‖ * ‖A v‖) →
    ‖derivWithin (φ x) J t‖ + ‖c.ds g lambda (c.ds g lambda φ) x t‖ ≤
      (64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r) / Real.sqrt τ +
        (1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * B * C ^ 3) / r ^ 2 := by
  dsimp only
  intro hβ hupper hΓ
  have hd : 0 < r / (8 * C) := by positivity
  have h := c.physical_axial_cutoff_derivative_bound g lambda hlambda hc A β x t ht huniq hC.le hB
    L hL center (r / (8 * C)) hd hβ hupper hΓ
  have hk : c.curvature g lambda x t ≤ Real.sqrt K / Real.sqrt τ := by
    rw [← Real.sqrt_div hK]
    exact Real.sqrt_le_sqrt hcurv
  have hcoef : 0 ≤ 8 * CutoffProfile.derivBound * C / (r / (8 * C)) := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) CutoffProfile.derivBound_nonneg) hC.le) hd.le
  have h1 := mul_le_mul_of_nonneg_left hk hcoef
  have he₁ : (8 * CutoffProfile.derivBound * C / (r / (8 * C))) *
      (Real.sqrt K / Real.sqrt τ) =
        (64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r) / Real.sqrt τ := by
    field_simp
    ring
  have he₂ : (16 * CutoffProfile.derivBound / (r / (8 * C)) ^ 2 +
      4 * CutoffProfile.derivBound * B / (r / (8 * C))) * C ^ 2 =
        1024 * CutoffProfile.derivBound * C ^ 4 / r ^ 2 +
          32 * CutoffProfile.derivBound * B * C ^ 3 / r := by
    field_simp
    ring
  have hsmall : 32 * CutoffProfile.derivBound * B * C ^ 3 / r ≤
      32 * CutoffProfile.derivBound * B * C ^ 3 / r ^ 2 := by
    have hJ := CutoffProfile.derivBound_nonneg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  rw [he₁] at h1
  rw [he₂] at h
  have h2 : 1024 * CutoffProfile.derivBound * C ^ 4 / r ^ 2 +
      32 * CutoffProfile.derivBound * B * C ^ 3 / r ≤
        (1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * B * C ^ 3) / r ^ 2 := by
    rw [add_div]
    exact add_le_add le_rfl hsmall
  exact h.trans (add_le_add h1 h2)


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/PhysicalCoordinates.lean ======
