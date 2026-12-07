-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BufferedNeckNumerics.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereShortConnector.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderConnector.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCoreCurves.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Toponogov.ComparisonAngle
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UnitCylinderMetric
import Submission.DG.Geometry.Metric.Sphere.Round.Intrinsic
import Submission.DG.Geometry.Metric.Sphere.Polar.Basic
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Mathlib.Order.Interval.Set.ProjIcc
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeck
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckExitLength
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Submission.DG.Topology.Manifold.OpenSubtype

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BufferedNeckNumerics.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Comparison.Toponogov

theorem bufferedNeck_band_connector_bound {a : ℝ} (ha : 0 < a) :
    (13 / 12 : ℝ) * Real.sqrt ((10 * Real.pi) ^ 2 + Real.pi ^ 2) * a <
      11 * Real.pi * a := by
  let s : ℝ := Real.sqrt ((10 * Real.pi) ^ 2 + Real.pi ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 101 * Real.pi ^ 2 := by
    dsimp only [s]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hbound : s < (132 / 13 : ℝ) * Real.pi := by
    by_contra h
    have hlarge : (132 / 13 : ℝ) * Real.pi ≤ s := le_of_not_gt h
    have hprod := mul_nonneg (sub_nonneg.mpr hlarge)
      (add_nonneg hs (by positivity : 0 ≤ (132 / 13 : ℝ) * Real.pi))
    nlinarith
  have hlength : (13 / 12 : ℝ) * s < 11 * Real.pi := by nlinarith
  exact mul_lt_mul_of_pos_right hlength ha

theorem bufferedNeck_cosine_lower {a r₁ r₂ w : ℝ} (ha : 0 < a)
    (h₁ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ r₁)
    (h₂ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ r₂)
    (hw0 : 0 ≤ w) (hw : w ≤ (13 / 12 : ℝ) * Real.pi * a) :
    1 - (169 / 6050 : ℝ) ≤ (r₁ ^ 2 + r₂ ^ 2 - w ^ 2) / (2 * r₁ * r₂) := by
  let l : ℝ := (11 / 12 : ℝ) * (5 * Real.pi) * a
  let u : ℝ := (13 / 12 : ℝ) * Real.pi * a
  have hl : 0 < l := by dsimp only [l]; positivity
  have hr₁ : 0 < r₁ := hl.trans_le h₁
  have hr₂ : 0 < r₂ := hl.trans_le h₂
  have hprod : l * l ≤ r₁ * r₂ := mul_le_mul h₁ h₂ hl.le hr₁.le
  have hwSq : w ^ 2 ≤ u ^ 2 := by
    change w ^ 2 ≤ ((13 / 12 : ℝ) * Real.pi * a) ^ 2
    nlinarith [mul_self_le_mul_self hw0 hw]
  have hratio : u ^ 2 = (169 / 6050 : ℝ) * (2 * l ^ 2) := by
    dsimp only [l, u]
    ring
  have hwden : w ^ 2 ≤ (169 / 6050 : ℝ) * (2 * r₁ * r₂) := by
    nlinarith
  have hden : 0 < 2 * r₁ * r₂ := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (r₁ - r₂)]

private theorem bufferedNeck_cosine_gap :
    Real.cos (Real.pi / 6) < 1 - (169 / 6050 : ℝ) := by
  have hs : Real.sqrt 3 < (9 / 5 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  rw [Real.cos_pi_div_six]
  nlinarith

theorem bufferedNeck_comparisonAngle_lt_pi_div_six {a r₁ r₂ w : ℝ} (ha : 0 < a)
    (h₁ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ r₁)
    (h₂ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ r₂)
    (hw0 : 0 ≤ w) (hw : w ≤ (13 / 12 : ℝ) * Real.pi * a) :
    comparisonAngle r₁ r₂ w < Real.pi / 6 := by
  have hq := bufferedNeck_cosine_lower ha h₁ h₂ hw0 hw
  have hangle := Real.arccos_lt_arccos (Real.neg_one_le_cos (Real.pi / 6))
    bufferedNeck_cosine_gap (by norm_num : 1 - (169 / 6050 : ℝ) ≤ 1)
  have hpi0 : 0 ≤ Real.pi / 6 := by positivity
  have hpile : Real.pi / 6 ≤ Real.pi := by nlinarith [Real.pi_pos]
  rw [Real.arccos_cos hpi0 hpile] at hangle
  exact (Real.arccos_le_arccos hq).trans_lt hangle

theorem bufferedNeck_metricComparisonAngle_lt_pi_div_six
    {X : Type*} [MetricSpace X] {a : ℝ} (ha : 0 < a) (y z₁ z₂ : X)
    (h₁ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ dist y z₁)
    (h₂ : (11 / 12 : ℝ) * (5 * Real.pi) * a ≤ dist y z₂)
    (hw : dist z₁ z₂ ≤ (13 / 12 : ℝ) * Real.pi * a) :
    metricComparisonAngle z₁ y z₂ < Real.pi / 6 :=
  bufferedNeck_comparisonAngle_lt_pi_div_six ha h₁ h₂ dist_nonneg hw

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BufferedNeckNumerics.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereShortConnector.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff _root_.Topology RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance shortSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem sphere2_exists_unit_orthogonal (p : SpatialNeckSphere) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0 := by
  let w : TangentSpace (𝓡 2) p := EuclideanSpace.single (0 : Fin 2) 1
  have hw : w ≠ 0 := by
    intro hw
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hw
    change (1 : ℝ) = 0 at hc
    exact one_ne_zero hc
  let a : EuclideanSpace ℝ (Fin 3) := dIncl (n := 2) p w
  have ha : a ≠ 0 := by
    intro ha
    apply hw
    apply injective_mvfderiv_subtypeVal_sphere p
    exact ha.trans (map_zero (dIncl (n := 2) p)).symm
  refine ⟨‖a‖⁻¹ • a, norm_smul_inv_norm ha, ?_⟩
  rw [real_inner_smul_right, dIncl_orth, mul_zero]

theorem sphere2_greatCircle_rescaled_speed
    (p : SpatialNeckSphere) (v : EuclideanSpace ℝ (Fin 3))
    (hv : ‖v‖ = 1) (hpv : ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0)
    (L t : ℝ) :
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        (greatCircle p v hv hpv (L * t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => greatCircle p v hv hpv (L * s)) t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => greatCircle p v hv hpv (L * s)) t 1) =
      L ^ 2 := by
  let c := greatCircle p v hv hpv
  have hc := (greatCircle_smooth (n := 2) p v hv hpv).mdifferentiableAt
    (x := L * t) (by decide)
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => L * s) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hdlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => L * s) t 1 = L := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => L * s) t) (1 : ℝ) = L
    have hd := (hasDerivAt_id t).const_mul L
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_one, id_eq] using
      congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) hd.hasFDerivAt.fderiv
  have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => c (L * s)) t 1 :
      EuclideanSpace ℝ (Fin 2)) =
      L • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) 1 := by
    have hcomp := mfderiv_comp_apply t hc
      (hlin.mdifferentiableAt (by decide)) (1 : ℝ)
    have hsmul : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) L =
        L • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) 1 := by
      let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t)
      change D L = L • D (1 : ℝ)
      exact (congrArg D (mul_one L).symm).trans (map_smul D L (1 : ℝ))
    exact hcomp.trans ((congrArg
      (fun a : ℝ => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) a) hdlin).trans hsmul)
  have hinner := congrArg₂
    (fun V Z : EuclideanSpace ℝ (Fin 2) =>
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner (c (L * t)) V Z)
    hd hd
  apply hinner.trans
  have hspeed : (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
      (c (L * t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (L * t) 1) = 1 :=
    greatCircle_speed p v hv hpv (L * t)
  exact (gInner_smul_self _ _ L _).trans
    ((congrArg (fun a : ℝ => L ^ 2 * a) hspeed).trans (mul_one _))

theorem sphere2_exists_short_constant_speed_curve (p q : SpatialNeckSphere) :
    ∃ (L : ℝ) (γ : ℝ → SpatialNeckSphere),
      L ∈ Icc 0 Real.pi ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
        (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = L ^ 2 := by
  classical
  by_cases hpq : p = q
  · refine ⟨0, fun _ => p, ⟨le_rfl, Real.pi_pos.le⟩, contMDiff_const,
      rfl, hpq, ?_⟩
    intro t
    simp only [mfderiv_const, zero_apply, map_zero]
    norm_num
  have hdata : ∃ (L : ℝ) (v : EuclideanSpace ℝ (Fin 3))
      (hv : ‖v‖ = 1) (hpv : ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0),
      L ∈ Icc 0 Real.pi ∧ greatCircle p v hv hpv L = q := by
    by_cases hanti : q = -p
    · obtain ⟨v, hv, hpv⟩ := sphere2_exists_unit_orthogonal p
      refine ⟨Real.pi, v, hv, hpv, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
      apply Subtype.ext
      simp only [greatCircle_val, Real.cos_pi, Real.sin_pi, neg_one_smul,
        zero_smul, add_zero, hanti, coe_neg_sphere]
    · have hqp : (q : EuclideanSpace ℝ (Fin 3)) ≠ (p : EuclideanSpace ℝ (Fin 3)) :=
        fun heq => hpq (Subtype.ext heq).symm
      have hqnp : (q : EuclideanSpace ℝ (Fin 3)) ≠ -(p : EuclideanSpace ℝ (Fin 3)) :=
        fun heq => hanti (Subtype.ext heq)
      obtain ⟨hL, hpv, hv, heq⟩ := polar_decomp
        (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q) hqp hqnp
      refine ⟨Real.arccos ⟪(p : EuclideanSpace ℝ (Fin 3)),
        (q : EuclideanSpace ℝ (Fin 3))⟫, _, hv, hpv, ⟨hL.1.le, hL.2.le⟩, ?_⟩
      exact Subtype.ext heq
  obtain ⟨L, v, hv, hpv, hL, hend⟩ := hdata
  let γ : ℝ → SpatialNeckSphere := fun t => greatCircle p v hv hpv (L * t)
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => L * s) :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨L, γ, hL, (greatCircle_smooth (n := 2) p v hv hpv).comp hlin, ?_, ?_, ?_⟩
  · simp only [γ, mul_zero, greatCircle_zero]
  · simpa only [γ, mul_one] using hend
  · intro t
    exact sphere2_greatCircle_rescaled_speed p v hv hpv L t

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SphereShortConnector.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderConnector.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance connectorSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem unitCylinder_exists_short_connector (x y : SpatialNeckCylinder) :
    ∃ γ : ℝ → SpatialNeckCylinder,
      ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ γ ∧ γ 0 = x ∧ γ 1 = y ∧
      (∀ t : ℝ, (γ t).2 = x.2 + t * (y.2 - x.2)) ∧
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 + (y.2 - x.2) ^ 2)) := by
  obtain ⟨L, c, hL, hc, hc0, hc1, hspeed⟩ := sphere2_exists_short_constant_speed_curve x.1 y.1
  let δ := y.2 - x.2
  let z : ℝ → ℝ := fun t => x.2 + t * δ
  let γ : ℝ → SpatialNeckCylinder := fun t => (c t, z t)
  have hz : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ z :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  have hγ : ContMDiff 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ γ := hc.prodMk hz
  have hprodSpeed (t : ℝ) : unitCylinderMetric.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1)
      (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1) = L ^ 2 + δ ^ 2 := by
    have hdlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) z t 1 = δ := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ z t) (1 : ℝ) = δ
      have hdz : HasDerivAt z δ t := by
        exact ((hasDerivAt_const t x.2).add ((hasDerivAt_id t).mul_const δ)).congr_deriv
          (by ring)
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) hdz.hasFDerivAt.fderiv
    have hdprod := mfderiv_prodMk
      (hc.mdifferentiableAt (x := t) (by decide))
      (hz.mdifferentiableAt (x := t) (by decide))
    have hdvalue := congrArg
      (fun D : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) => D 1) hdprod
    change (mfderiv 𝓘(ℝ, ℝ) SpatialNeckCylinderModel γ t 1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) z t 1) at hdvalue
    have hd := hdvalue.trans (congrArg
      (fun a : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1, a)) hdlin)
    have hinner := congrArg₂
      (fun V Z : EuclideanSpace ℝ (Fin 2) × ℝ => unitCylinderMetric.inner (γ t) V Z) hd hd
    apply hinner.trans
    have hu := unitCylinderMetric_inner (c t) (z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t 1) δ δ
    exact hu.trans ((congrArg (fun a : ℝ => a + δ * δ) (hspeed t)).trans (by ring))
  have hlength : metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 =
      ENNReal.ofReal (Real.sqrt (L ^ 2 + δ ^ 2)) := by
    rw [metricPathELength_eq]
    simp only [hprodSpeed]
    rw [setLIntegral_const, Real.volume_Ioo]
    norm_num
  refine ⟨γ, hγ, ?_, ?_, fun _ => rfl, ?_⟩
  · simp only [γ, z, hc0, zero_mul, add_zero, Prod.mk.eta]
  · apply Prod.ext
    · exact hc1
    · change x.2 + 1 * (y.2 - x.2) = y.2
      ring
  · apply hlength.trans_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    dsimp only [δ]
    nlinarith [hL.1, hL.2, Real.pi_pos]

private theorem cylinder_affine_mem_Icc {r a b t : ℝ}
    (ha : a ∈ Icc (-r) r) (hb : b ∈ Icc (-r) r) (ht : t ∈ Icc 0 1) :
    a + t * (b - a) ∈ Icc (-r) r := by
  have hloA := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1)
  have hloB := mul_nonneg ht.1 (sub_nonneg.mpr hb.1)
  have hhiA := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2)
  have hhiB := mul_nonneg ht.1 (sub_nonneg.mpr hb.2)
  constructor <;> nlinarith

theorem unitCylinder_exists_short_core_connector (epsilon : ℝ)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon) :
    ∃ β : ℝ → spatialNeckBuffer epsilon,
      ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc 0 1) ∧
      β 0 = x ∧ β 1 = y ∧ (∀ t : ℝ, β t ∈ spatialNeckClosedCore epsilon) ∧
      metricPathELength (I := SpatialNeckCylinderModel)
          (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) β 0 1 ≤
        ENNReal.ofReal (Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2)) := by
  obtain ⟨γ, hγ, hγ0, hγ1, haxial, hlength⟩ := unitCylinder_exists_short_connector x.val y.val
  have hheight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ t).2 ∈ Icc (-epsilon⁻¹) epsilon⁻¹ := by
    rw [haxial]
    exact cylinder_affine_mem_Icc hx hy ht
  let τ : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let β : ℝ → spatialNeckBuffer epsilon := fun t =>
    ⟨γ (τ t), by
      have hh := hheight (τ t) (τ t).property
      change -epsilon⁻¹ - 1 < (γ (τ t)).2 ∧ (γ (τ t)).2 < epsilon⁻¹ + 1
      constructor <;> linarith [hh.1, hh.2]⟩
  have hβcore (t : ℝ) : β t ∈ spatialNeckClosedCore epsilon :=
    hheight (τ t) (τ t).property
  have hβval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (β t).val = γ t := by
    change γ (Set.projIcc 0 1 zero_le_one t) = γ t
    rw [Set.projIcc_of_mem zero_le_one ht]
  have hvalSmooth : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞
      ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) (Icc 0 1) :=
    hγ.contMDiffOn.congr hβval
  have hβsmooth : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel ∞ β (Icc 0 1) := by
    intro t ht
    exact (ContMDiffWithinAt.subtypeVal_comp_iff (spatialNeckBuffer epsilon) β
      (Icc (0 : ℝ) 1) t).mp (hvalSmooth t ht)
  have hlift : metricPathELength (I := SpatialNeckCylinderModel)
        (unitCylinderMetric.restrictOpen (spatialNeckBuffer epsilon)) β 0 1 =
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric
        ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) 0 1 :=
    unitCylinder_metricPathELength_restrict_open (spatialNeckBuffer epsilon)
      (hβsmooth.of_le (by decide))
  have hsame : metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric
        ((Subtype.val : spatialNeckBuffer epsilon → SpatialNeckCylinder) ∘ β) 0 1 =
      metricPathELength (I := SpatialNeckCylinderModel) unitCylinderMetric γ 0 1 := by
    let _ : RiemannianBundle (fun q : SpatialNeckCylinder => TangentSpace SpatialNeckCylinderModel q) :=
      ⟨unitCylinderMetric.toRiemannianMetric⟩
    exact Manifold.pathELength_congr hβval
  refine ⟨β, hβsmooth.of_le (by decide), ?_, ?_, hβcore, (hlift.trans hsame).trans_le hlength⟩
  · exact Subtype.ext ((hβval 0 ⟨le_rfl, zero_le_one⟩).trans hγ0)
  · exact Subtype.ext ((hβval 1 ⟨zero_le_one, le_rfl⟩).trans hγ1)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UnitCylinderConnector.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCoreCurves.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

private local instance coreCurveSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance coreCurveC1 : IsManifold I 1 N :=
  IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace SpatialNeckWitness

variable {h : SmoothRiemannianMetric I N} {yStar : SpatialNeckSphere}
  {p : N} {epsilon : ℝ} (W : SpatialNeckWitness h yStar p epsilon)

theorem lift_core_curve {γ : ℝ → N} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hcore : ∀ t ∈ Icc a b, γ t ∈ W.core) :
    ∃ β : ℝ → spatialNeckBuffer epsilon,
      ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc a b) ∧
      (∀ t ∈ Icc a b, β t ∈ spatialNeckClosedCore epsilon) ∧
      (∀ t ∈ Icc a b, W.embedding (β t) = γ t) := by
  let _ : Nonempty (spatialNeckBuffer epsilon) :=
    ⟨spatialNeckCentralPoint epsilon W.epsilon_pos yStar⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E := by
    simpa [Module.finrank_prod] using W.dimension_three.symm
  have hlocal : IsLocalDiffeomorph SpatialNeckCylinderModel I ∞ W.embedding := fun x =>
    immersionAt_isLocalDiffeomorphAt_of_finrank_eq hdim
      (W.smooth_embedding.isImmersion.isImmersionAt x)
  let F := partialDiffeomorphOfInjectiveLocalDiffeomorph W.embedding hlocal
    W.smooth_embedding.isEmbedding.injective
  have hsource : F.source = univ := partialDiffeomorphOfInjectiveLocalDiffeomorph_source _ _ _
  have htarget : F.target = W.image := partialDiffeomorphOfInjectiveLocalDiffeomorph_target _ _ _
  have hleft (x : spatialNeckBuffer epsilon) : F.symm (W.embedding x) = x :=
    F.toPartialEquiv.left_inv (by rw [hsource]; trivial)
  have htarget_curve (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ F.target := by
    rw [htarget]
    obtain ⟨x, _hx, heq⟩ := hcore t ht
    exact ⟨x, heq⟩
  let β : ℝ → spatialNeckBuffer epsilon := (F.symm : N → spatialNeckBuffer epsilon) ∘ γ
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ) SpatialNeckCylinderModel 1 β (Icc a b) :=
    (F.contMDiffOn_invFun.of_le (by decide)).comp hγ htarget_curve
  refine ⟨β, hβ, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, heq⟩ := hcore t ht
    change F.symm (γ t) ∈ spatialNeckClosedCore epsilon
    rw [← heq, hleft]
    exact hx
  · intro t ht
    exact F.toPartialEquiv.right_inv (htarget_curve t ht)

omit [I.Boundaryless] in
theorem exists_core_connector (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon) :
    ∃ γ : ℝ → N, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      γ 0 = W.embedding x ∧ γ 1 = W.embedding y ∧
      (∀ t : ℝ, γ t ∈ W.core) ∧
      metricPathELength (I := I) h γ 0 1 ≤
        ENNReal.ofReal ((13 / 12 * spatialNeckScale h p) *
          Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2)) := by
  obtain ⟨β, hβ, hβ0, hβ1, hβcore, hβlength⟩ :=
    unitCylinder_exists_short_core_connector epsilon x y hx hy
  let γ : ℝ → N := (W.embedding : spatialNeckBuffer epsilon → N) ∘ β
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (W.smooth_embedding.contMDiff.of_le (by decide)).comp_contMDiffOn hβ
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hl := (W.pathELength_bilipschitz hsmall hβ (fun t _ => hβcore t)).2
  have hbound := hl.trans (mul_le_mul_of_nonneg_left hβlength
    (zero_le : 0 ≤ ENNReal.ofReal (13 / 12 * spatialNeckScale h p)))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 13 / 12 * spatialNeckScale h p)] at hbound
  exact ⟨γ, hγ, congrArg W.embedding hβ0, congrArg W.embedding hβ1,
    fun t => ⟨β t, hβcore t, rfl⟩, hbound⟩

omit [I.Boundaryless] in
theorem core_edist_upper (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : x ∈ spatialNeckClosedCore epsilon) (hy : y ∈ spatialNeckClosedCore epsilon) :
    riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) ≤
      ENNReal.ofReal ((13 / 12 * spatialNeckScale h p) *
        Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2)) := by
  obtain ⟨γ, hγ, hγ0, hγ1, _hcore, hlength⟩ := W.exists_core_connector hsmall x y hx hy
  let _ : RiemannianBundle (fun q : N => TangentSpace I q) := ⟨h.toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one).trans hlength

private theorem band_mem_core (hepsilon : 0 < epsilon)
    (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x : spatialNeckBuffer epsilon) (hx : |x.val.2| ≤ 5 * Real.pi) :
    x ∈ spatialNeckClosedCore epsilon := by
  have hgap := spatialNeckControlEpsilon_inverse_gap hepsilon hsmall
  have hbounds := abs_le.mp hx
  change -epsilon⁻¹ ≤ x.val.2 ∧ x.val.2 ≤ epsilon⁻¹
  constructor <;> linarith [Real.pi_pos]

omit [I.Boundaryless] in
theorem band_edist_lt (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi) :
    riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y) <
      ENNReal.ofReal (11 * Real.pi * spatialNeckScale h p) := by
  have hscale := spatialNeckScale_pos h p W.scalar_pos
  have hupper := W.core_edist_upper hsmall x y (band_mem_core W.epsilon_pos hsmall x hx)
    (band_mem_core W.epsilon_pos hsmall y hy)
  have htriangle := abs_sub_le y.val.2 0 x.val.2
  simp only [sub_zero, zero_sub, abs_neg] at htriangle
  have hdelta : |y.val.2 - x.val.2| ≤ 10 * Real.pi := by linarith
  have hsqrt : Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2) ≤
      Real.sqrt ((10 * Real.pi) ^ 2 + Real.pi ^ 2) := by
    apply Real.sqrt_le_sqrt
    have hsquare := (sq_le_sq₀ (abs_nonneg (y.val.2 - x.val.2))
      (by positivity : 0 ≤ 10 * Real.pi)).mpr hdelta
    nlinarith [sq_abs (y.val.2 - x.val.2)]
  have hreal : (13 / 12 * spatialNeckScale h p) *
      Real.sqrt (Real.pi ^ 2 + (y.val.2 - x.val.2) ^ 2) <
      11 * Real.pi * spatialNeckScale h p := by
    calc
      _ ≤ (13 / 12 * spatialNeckScale h p) *
          Real.sqrt ((10 * Real.pi) ^ 2 + Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (13 / 12 : ℝ) * Real.sqrt ((10 * Real.pi) ^ 2 + Real.pi ^ 2) *
          spatialNeckScale h p := by ring
      _ < _ := bufferedNeck_band_connector_bound hscale
  exact hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal)

theorem minimizing_curve_stays_core (hsmall : epsilon ≤ spatialNeckControlEpsilon)
    (x y : spatialNeckBuffer epsilon)
    (hx : |x.val.2| ≤ 5 * Real.pi) (hy : |y.val.2| ≤ 5 * Real.pi)
    {γ : ℝ → N} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hstart : γ 0 = W.embedding x)
    (hmin : metricPathELength (I := I) h γ 0 1 =
      riemannianEDistOf (I := I) h (W.embedding x) (W.embedding y)) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W.core := by
  apply W.short_curve_stays_core hsmall x hx hγ hstart
  rw [hmin]
  exact (W.band_edist_lt hsmall x y hx hy).le

end SpatialNeckWitness

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SpatialNeckCoreCurves.lean ======
