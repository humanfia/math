-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/MetricCompatibility/DimensionOne.lean, DifferentialGeometry/Geometry/Connection/LeviCivita/AddCircle.lean, DifferentialGeometry/Geometry/Operator/Laplacian/AddCircle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Topology.Manifold.AddCircle.LocalLift
import Submission.DG.Geometry.Connection.LeviCivita.AlongCurve
import Submission.DG.Geometry.Metric.AddCircle
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Operator.Scalar.Calculus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/MetricCompatibility/DimensionOne.lean ======
section


open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem IsMetricCompatibleOn.covariantDerivative_eq_smul_of_finrank_eq_one
    {cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)}
    {g : SmoothRiemannianMetric I M} {s : Set M}
    (hcov : IsMetricCompatibleOn cov g s) {x : M} (hx : x ∈ s)
    (hdim : Module.finrank ℝ E = 1) {e : ∀ x : M, TangentSpace I x}
    (he : MDiffAt (T% e) x) (hne : e x ≠ 0) (v : TangentSpace I x) :
    cov e x v =
      ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (e y) (e y)) x v) /
        (2 * g.inner x (e x) (e x))) • e x := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (show Module.finrank ℝ (TangentSpace I x) = 1 from hdim) hne (cov e x v)
  have hmetric := hcov.apply he he hx v
  rw [← hc, g.symm x (e x) (c • e x)] at hmetric
  simp only [map_smul, smul_apply, smul_eq_mul] at hmetric
  have hmetric' :
      (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (e y) (e y)) x v) =
        c * g.inner x (e x) (e x) + c * g.inner x (e x) (e x) := hmetric
  have hq : g.inner x (e x) (e x) ≠ 0 := (g.pos x (e x) hne).ne'
  rw [← hc]
  congr 1
  apply (eq_div_iff (mul_ne_zero (by norm_num) hq)).2
  rw [hmetric']
  ring

theorem IsMetricCompatible.covariantDerivative_eq_smul_of_finrank_eq_one
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M} (hcov : IsMetricCompatible cov g)
    (hdim : Module.finrank ℝ E = 1) {e : ∀ x : M, TangentSpace I x} {x : M}
    (he : MDiffAt (T% e) x) (hne : e x ≠ 0) (v : TangentSpace I x) :
    cov e x v =
      ((show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => g.inner y (e y) (e y)) x v) /
        (2 * g.inner x (e x) (e x))) • e x := by
  exact IsMetricCompatibleOn.covariantDerivative_eq_smul_of_finrank_eq_one
    hcov.toIsMetricCompatibleOn (s := Set.univ) (by trivial) hdim he hne v

end DifferentialGeometry.Geometry.Connection
end
-- ====== end DifferentialGeometry/Geometry/Connection/MetricCompatibility/DimensionOne.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/LeviCivita/AddCircle.lean ======
section


noncomputable section
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

namespace AddCircle

theorem LeviCivita_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) (v : TangentSpace 𝓘(ℝ, ℝ) z) :
    (LeviCivita g).toFun parameterTangent z v =
      ((show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun y => g.inner y (parameterTangent y) (parameterTangent y)) z v) /
          (2 * g.inner z (parameterTangent z) (parameterTangent z))) •
            parameterTangent z := by
  exact (LeviCivita_isMetricCompatible g).covariantDerivative_eq_smul_of_finrank_eq_one
    (Module.finrank_self ℝ)
    (contMDiff_parameterTangent.mdifferentiableAt (by decide))
    (parameterTangent_ne_zero z) v

theorem LeviCivita_parameterTangent_eq_zero (z : AddCircle (1 : ℝ))
    (v : TangentSpace 𝓘(ℝ, ℝ) z) :
    (LeviCivita flatMetric).toFun parameterTangent z v = 0 := by
  rw [LeviCivita_parameterTangent]
  have heq : (fun y => flatMetric.inner y (parameterTangent y) (parameterTangent y)) =
      fun _ => (1 : ℝ) := funext flatMetric_parameterTangent_unit
  rw [heq, mfderiv_const]
  change ((0 : ℝ) / _) • parameterTangent z = 0
  rw [zero_div, zero_smul]

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

theorem covDerivAlong_parameterTangent_eq_zero {γ : ℝ → AddCircle (1 : ℝ)} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t) :
    covDerivAlong flatMetric γ (fun s => parameterTangent (γ s)) t = 0 := by
  rw [← derivAlongWithin_leviCivita_eq_covDerivAlong flatMetric γ _
    (J := Set.univ) (by simp) hγ BoundarylessManifold.isInteriorPoint]
  rw [(LeviCivita flatMetric).derivAlongWithin_section hγ.mdifferentiableWithinAt
    (contMDiff_parameterTangent.mdifferentiableAt (by decide))]
  exact LeviCivita_parameterTangent_eq_zero _ _

theorem covDerivAlong_coe_parameterTangent_eq_zero (t : ℝ) :
    covDerivAlong flatMetric (fun s : ℝ => (s : AddCircle (1 : ℝ)))
      (fun s => parameterTangent (s : AddCircle (1 : ℝ))) t = 0 :=
  covDerivAlong_parameterTangent_eq_zero (contMDiff_coe.mdifferentiableAt (by decide))


theorem covDerivAlong_curveVelocity_of_local_lift
    {γ : ℝ → AddCircle (1 : ℝ)} {θ : ℝ → ℝ} {x : ℝ}
    (hθ : ContDiffAt ℝ 2 θ x)
    (heq : (fun y => (θ y : AddCircle (1 : ℝ))) =ᶠ[𝓝 x] γ) :
    covDerivAlong flatMetric γ
      (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ y (1 : ℝ)) x =
      deriv (deriv θ) x • parameterTangent (γ x) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ x :=
    ((contMDiff_coe.mdifferentiableAt (by decide)).comp x
      (hθ.differentiableAt (by norm_num)).mdifferentiableAt).congr_of_eventuallyEq heq.symm
  have hV : DifferentiableAt ℝ
      (chartRepAt γ (fun y => parameterTangent (γ y)) x) x := by
    apply (mdifferentiableAt_tangentField_iff.mp ?_).2
    exact (contMDiff_parameterTangent.mdifferentiableAt (by decide)).comp x hγ
  have hvel : ∀ᶠ y in 𝓝 x,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ y (1 : ℝ) : ℝ) =
        deriv θ y • parameterTangent (γ y) := by
    filter_upwards [hθ.eventually (by norm_num), heq.eventually_nhds] with y hy hyeq
    have hyeq : (fun s => (θ s : AddCircle (1 : ℝ))) =ᶠ[𝓝 y] γ := hyeq
    have hd := hy.differentiableAt (by norm_num)
    rw [hyeq.symm.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))]
    have hcomp := mfderiv_comp y
      (contMDiff_coe.mdifferentiableAt (x := θ y) (by decide)) hd.mdifferentiableAt
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      ((fun s : ℝ => (s : AddCircle (1 : ℝ))) ∘ θ) y) 1 = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) (θ y) (deriv θ y) = _
    rw [← hyeq.eq_of_nhds, parameterTangent_coe]
    let L : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) (θ y)
    change L (deriv θ y) = deriv θ y • L 1
    simpa only [smul_eq_mul, mul_one] using L.map_smul (deriv θ y) (1 : ℝ)
  rw [DifferentialGeometry.Geometry.Riemannian.covDerivAlong_congr_curve flatMetric
    (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ y (1 : ℝ))
    (fun y => deriv θ y • parameterTangent (γ y)) Filter.EventuallyEq.rfl hvel]
  rw [covDerivAlong_smulFun flatMetric γ (deriv θ) _ x
    ((hθ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)) hV,
    covDerivAlong_parameterTangent_eq_zero hγ, smul_zero, add_zero]


end AddCircle
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/LeviCivita/AddCircle.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/AddCircle.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace AddCircle

theorem gradientFun_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (f : AddCircle (1 : ℝ) → ℝ) (z : AddCircle (1 : ℝ)) :
    gradientFun g f z =
      ((show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) /
        g.inner z (parameterTangent z) (parameterTangent z)) • parameterTangent z := by
  apply inner_parameterTangent_injective g z
  dsimp only
  rw [inner_gradientFun, map_smul, smul_apply]
  change _ = (_ / _) * _
  rw [div_mul_cancel₀ _ (parameterTangent_inner_pos g z).ne']

theorem divergence_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (z : AddCircle (1 : ℝ)) :
    divergence (LeviCivita g) parameterTangent z =
      (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
        (fun y => g.inner y (parameterTangent y) (parameterTangent y)) z
        (parameterTangent z)) / (2 * g.inner z (parameterTangent z) (parameterTangent z)) := by
  let q : AddCircle (1 : ℝ) → ℝ := fun y =>
    g.inner y (parameterTangent y) (parameterTangent y)
  have heq : ((LeviCivita g).toFun parameterTangent z).toLinearMap =
      (((2 * q z)⁻¹ • mvfderiv 𝓘(ℝ, ℝ) q z).toLinearMap).smulRight
        (parameterTangent z) := by
    apply LinearMap.ext
    intro v
    change (LeviCivita g).toFun parameterTangent z v = _
    rw [LeviCivita_parameterTangent]
    change (_ / (2 * q z)) • parameterTangent z =
      ((2 * q z)⁻¹ * _) • parameterTangent z
    rw [div_eq_mul_inv, mul_comm]
    rfl
  rw [divergence, heq, LinearMap.trace_smulRight]
  change (2 * q z)⁻¹ * _ = _ / (2 * q z)
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem laplacian_parameterTangent
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {z : AddCircle (1 : ℝ)}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f z) :
    laplacian (LeviCivita g) g f z =
      (g.inner z (parameterTangent z) (parameterTangent z))⁻¹ *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y)) z
          (parameterTangent z)) -
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => g.inner y (parameterTangent y) (parameterTangent y)) z
          (parameterTangent z)) /
            (2 * (g.inner z (parameterTangent z) (parameterTangent z)) ^ 2) *
              (show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) := by
  let q : AddCircle (1 : ℝ) → ℝ := fun y =>
    g.inner y (parameterTangent y) (parameterTangent y)
  let D : AddCircle (1 : ℝ) → ℝ := fun y =>
    mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y)
  have hq : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) q z :=
    (contMDiff_parameterTangent_inner g).mdifferentiableAt (by decide)
  have hD : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) D z :=
    mdifferentiableAt_mfderiv_parameterTangent hf
  have hqne : q z ≠ 0 := (parameterTangent_inner_pos g z).ne'
  have hgrad : gradientFun g f = (D / q) • parameterTangent :=
    funext (gradientFun_parameterTangent g f)
  rw [laplacian, hgrad, divergence_smul (LeviCivita g) inferInstance (hD.div hq hqne)
    (contMDiff_parameterTangent.mdifferentiableAt (by decide)), divergence_parameterTangent]
  have hdiv : mvfderiv 𝓘(ℝ, ℝ) (D / q) z =
      (1 / q z) • mvfderiv 𝓘(ℝ, ℝ) D z - (D z / q z ^ 2) • mvfderiv 𝓘(ℝ, ℝ) q z :=
    (hD.hasMFDerivAt.div hq.hasMFDerivAt hqne).mfderiv
  change (D z / q z) * ((show ℝ from mvfderiv 𝓘(ℝ, ℝ) q z (parameterTangent z)) /
      (2 * q z)) + (show ℝ from mvfderiv 𝓘(ℝ, ℝ) (D / q) z (parameterTangent z)) = _
  rw [hdiv]
  change (D z / q z) * ((show ℝ from mvfderiv 𝓘(ℝ, ℝ) q z (parameterTangent z)) /
      (2 * q z)) + ((1 / q z) * (show ℝ from mvfderiv 𝓘(ℝ, ℝ) D z (parameterTangent z)) -
        (D z / q z ^ 2) * (show ℝ from mvfderiv 𝓘(ℝ, ℝ) q z (parameterTangent z))) =
    (q z)⁻¹ * (show ℝ from mvfderiv 𝓘(ℝ, ℝ) D z (parameterTangent z)) -
      (show ℝ from mvfderiv 𝓘(ℝ, ℝ) q z (parameterTangent z)) / (2 * q z ^ 2) * D z
  field_simp
  ring


theorem laplacian_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {x : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f (x : AddCircle (1 : ℝ))) :
    laplacian (LeviCivita g) g f (x : AddCircle (1 : ℝ)) =
      (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
        (parameterTangent (x : AddCircle (1 : ℝ))))⁻¹ *
          deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x -
        deriv (fun t : ℝ => g.inner (t : AddCircle (1 : ℝ))
          (parameterTangent (t : AddCircle (1 : ℝ)))
          (parameterTangent (t : AddCircle (1 : ℝ)))) x /
            (2 * (g.inner (x : AddCircle (1 : ℝ)) (parameterTangent (x : AddCircle (1 : ℝ)))
              (parameterTangent (x : AddCircle (1 : ℝ)))) ^ 2) *
                deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ))) x := by
  rw [deriv_deriv_comp_coe_of_contMDiffAt hf,
    deriv_comp_coe ((contMDiff_parameterTangent_inner g).mdifferentiableAt (by decide)),
    deriv_comp_coe (hf.mdifferentiableAt (by decide))]
  exact laplacian_parameterTangent g hf

noncomputable def laplacianPrincipalCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ :=
  ⟨fun z => (metricCoefficient g z)⁻¹,
    (metricCoefficient g).contMDiff.inv₀ (fun z => (metricCoefficient_pos g z).ne')⟩

noncomputable def laplacianDriftCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) :
    C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯ where
  val z := -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (metricCoefficient g) z
    (parameterTangent z)) / (2 * metricCoefficient g z ^ 2)
  property := by
    have hD := contMDiff_mfderiv_parameterTangent (m := ∞)
      (metricCoefficient g).contMDiff (by simp) le_rfl
    exact hD.neg.div₀ (contMDiff_const.mul ((metricCoefficient g).contMDiff.pow 2))
      (fun z => mul_ne_zero two_ne_zero (pow_ne_zero 2 (metricCoefficient_pos g z).ne'))

theorem laplacianPrincipalCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient g z = (metricCoefficient g z)⁻¹ := rfl

theorem laplacianDriftCoefficient_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (z : AddCircle (1 : ℝ)) :
    laplacianDriftCoefficient g z =
      -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (metricCoefficient g) z
        (parameterTangent z)) / (2 * metricCoefficient g z ^ 2) := rfl


@[simp] theorem laplacianPrincipalCoefficient_metricOfCoefficient
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z)
    (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient (metricOfCoefficient a ha) z = (a z)⁻¹ := by
  rw [laplacianPrincipalCoefficient_apply, metricCoefficient_metricOfCoefficient]

@[simp] theorem laplacianDriftCoefficient_metricOfCoefficient
    (a : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); ℝ⟯) (ha : ∀ z, 0 < a z)
    (z : AddCircle (1 : ℝ)) :
    laplacianDriftCoefficient (metricOfCoefficient a ha) z =
      -(show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) a z (parameterTangent z)) /
        (2 * a z ^ 2) := by
  rw [laplacianDriftCoefficient_apply, metricCoefficient_metricOfCoefficient]

theorem laplacian_eq_principal_add_drift
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {f : AddCircle (1 : ℝ) → ℝ} {z : AddCircle (1 : ℝ)}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f z) :
    laplacian (LeviCivita g) g f z =
      laplacianPrincipalCoefficient g z *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ)
          (fun y => mvfderiv 𝓘(ℝ, ℝ) f y (parameterTangent y)) z (parameterTangent z)) +
      laplacianDriftCoefficient g z *
        (show ℝ from mvfderiv 𝓘(ℝ, ℝ) f z (parameterTangent z)) := by
  rw [laplacian_parameterTangent g hf, laplacianPrincipalCoefficient_apply,
    laplacianDriftCoefficient_apply]
  rw [neg_div, neg_mul, sub_eq_add_neg]
  rfl

theorem gradientFun_flatMetric (f : AddCircle (1 : ℝ) → ℝ) (z : AddCircle (1 : ℝ)) :
    gradientFun flatMetric f z =
      (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f z (parameterTangent z)) • parameterTangent z := by
  rw [gradientFun_parameterTangent, flatMetric_parameterTangent_unit, div_one]
  rfl

theorem laplacian_flatMetric
    {f : AddCircle (1 : ℝ) → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f)
    (z : AddCircle (1 : ℝ)) :
    laplacian (LeviCivita flatMetric) flatMetric f z =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f y (parameterTangent y)) z (parameterTangent z) := by
  rw [laplacian_parameterTangent flatMetric (hf z)]
  have heq : (fun y => flatMetric.inner y (parameterTangent y) (parameterTangent y)) =
      fun _ => (1 : ℝ) := funext flatMetric_parameterTangent_unit
  rw [heq, mvfderiv_const, flatMetric_parameterTangent_unit]
  change 1⁻¹ * _ - (0 : ℝ) / (2 * 1 ^ 2) * _ = _
  simp only [inv_one, one_mul, zero_div, zero_mul, sub_zero]
  rfl

theorem laplacian_flatMetric_coe
    {f : AddCircle (1 : ℝ) → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f) (x : ℝ) :
    laplacian (LeviCivita flatMetric) flatMetric f (x : AddCircle (1 : ℝ)) =
      deriv (deriv (fun t : ℝ => f (t : AddCircle (1 : ℝ)))) x := by
  rw [laplacian_flatMetric hf]
  exact (deriv_deriv_comp_coe hf x).symm


@[simp] theorem laplacianPrincipalCoefficient_graphMetric
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, F), F⟯) (z : AddCircle (1 : ℝ)) :
    laplacianPrincipalCoefficient (graphMetric f) z =
      (1 + ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f z (parameterTangent z)‖ ^ 2)⁻¹ := by
  rw [laplacianPrincipalCoefficient_apply, metricCoefficient_graphMetric,
    graphMetricCoefficient_apply]

end AddCircle
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/AddCircle.lean ======
