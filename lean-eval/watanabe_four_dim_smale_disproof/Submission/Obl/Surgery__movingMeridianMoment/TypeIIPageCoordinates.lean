-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIPageCoordinates.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIPageCoordinates.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIVolume
import Submission.Obl.Surgery__movingMeridianMoment.TypeIICompression

/-! # Cartesian coordinates and an inverse on the contributing type-II collar -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageCoordinates

open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIThirdMeridian TypeIIVertexChart TypeIIVolume
open TypeIICompression
open scoped ContDiff unitInterval

noncomputable section

theorem unitVector_onSphere {p : ℂ × ℝ} (hp : p ≠ 0) : onSphere (unitVector p) := by
  let x := WithLp.toLp 2 p
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa [x] using hp)
  have he := WithLp.prod_norm_sq_eq_of_L2 x
  change ‖x‖^2 = ‖p.1‖^2+‖p.2‖^2 at he
  rw [Real.norm_eq_abs, sq_abs] at he
  change ‖‖x‖⁻¹ • p.1‖^2 + (‖x‖⁻¹ * p.2)^2 = 1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← mul_add, ← he, ← mul_pow,
    inv_mul_cancel₀ h, one_pow]

/-- On the support of the normalized angular two-form the southern parameter
recovers the given physical point of the sphere. -/
theorem inverse_sphere {p : ℂ × ℝ} (hs : onSphere p) (hw : weight p ≠ 0) :
    ‖stereo p‖ < 1/4 ∧ leaf (stereo p) = p := by
  have lo : p.2 < 0 := lt_of_not_ge (fun h ↦ hw (weight_upper h))
  have small : ‖stereo p‖ < 1/4 := by
    by_contra! h
    exact hw (by simp [weight,kernel_zero h])
  refine ⟨small,?_⟩
  have hD : 0 < 1-p.2 := by linarith
  have hB : bump (stereo p) = 1 := bump.one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr (show ‖stereo p‖ ≤ 1/2 by linarith))
  have hsq : ‖stereo p‖^2 = (1+p.2)/(1-p.2) := by
    rw [stereo_lower lo.le, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hD.ne']
    unfold onSphere at hs
    nlinarith
  have hden : denom (stereo p) = 2/(1-p.2) := by
    rw [denom,hsq,hB]
    field_simp [hD.ne']
    ring
  apply Prod.ext
  · change (2*bump (stereo p)/denom (stereo p)) • stereo p = p.1
    rw [hden, hB, stereo_lower lo.le, smul_smul]
    convert one_smul ℝ p.1 using 2
    field_simp [hD.ne']
  · change (‖stereo p‖^2-bump (stereo p)^2)/denom (stereo p) = p.2
    rw [hsq,hB,hden]
    field_simp [hD.ne']
    ring

theorem parameter_coordinate (p : ℝ × ℝ) : parameter (coordinate p) = p := by
  apply Prod.ext <;> simp [coordinate, parameter]

def domain : Set Chart := (Ioo 0 2 ×ˢ parameterInterior) ×ˢ ball 0 (1/4)

theorem domain_open : IsOpen domain := (isOpen_Ioo.prod parameterOpen).prod isOpen_ball

theorem domain_extended {p : Chart} (h : p ∈ domain) : extended p := ⟨h.1.1,h.1.2⟩

variable (K : FilledMotions)

def page : Set PageChart := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ K.vertex.region

theorem compact_page : IsCompact (page K) := (isCompact_Icc.prod isCompact_Icc).prod K.vertex.compact_region

theorem maps_to_page : MapsTo (embed K) domain (page K) := by
  intro p hp
  have h := domain_extended hp
  exact ⟨⟨⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩,
    point_in_extended_region K ⟨h.1.1.le,h.1.2.le⟩ _⟩

def inverse (q : PageChart) : Chart :=
  ((capRadius K.vertex q.2, coordinate q.1), stereo (stationaryDirection q.2))

theorem left_inverse : LeftInvOn (inverse K) (embed K) domain := by
  intro p hp
  have h := domain_extended hp
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  have hv : ‖p.2‖ < 1/4 := mem_ball_zero_iff.mp hp.2
  simp [inverse, embed, coordinate_parameter, capRadius_point K hr,
    stationary_point K hr, stereo_leaf_small (show ‖p.2‖ < 1/3 by linarith)]

theorem smooth_inverse {q : PageChart} (hq : q ∈ page K) : ContDiffAt ℝ ∞ (inverse K) q := by
  have hx := away_mark K.vertex hq.2
  have hr : ContDiffAt ℝ ∞ (capRadius K.vertex) q.2 :=
    (contDiffAt_const.mul ((smooth_radius hx).sub contDiffAt_const)).div_const _
  have hd : ContDiffAt ℝ ∞ stationaryDirection q.2 := by
    have hu := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff.contDiffAt.comp q.2
      (contDiffAt_id.sub contDiffAt_const : ContDiffAt ℝ ∞ (fun x : V ↦ x-mark) q.2)
    exact (smooth_unitVector (fun h ↦ (sub_ne_zero.mpr hx) ((WithLp.ofLp_injective 2) h))).comp q.2 hu
  exact ((hr.fun_comp (f := Prod.snd) q contDiffAt_snd).prodMk
    ((smooth_coordinate.comp contDiff_fst).contDiffAt)).prodMk
      ((smooth_stereo.contDiffAt.comp q.2 hd).fun_comp (f := Prod.snd) q contDiffAt_snd)

theorem shell_capRadius (x : V) : shell K (capRadius K.vertex x) = radius x := by
  change K.r/2 + K.r*(8*(radius x-K.r/2)/K.r)/8 = _
  field_simp [K.positive.ne']
  ring

private theorem radial_restore {x : V} (hx : x ≠ mark) :
    mark + radius x • WithLp.toLp 2 (stationaryDirection x) = x := by
  change mark + ‖x-mark‖ • (‖x-mark‖⁻¹ • (x-mark)) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)), one_smul, add_sub_cancel]

theorem image_of_weight {q : PageChart} (h : q ∈ page K)
    (hp : q.1.1 ∈ Ioo (0:ℝ) 1 ∧ q.1.2 ∈ Ioo (0:ℝ) 1)
    (hr : capRadius K.vertex q.2 ∈ Ioo (0:ℝ) 2)
    (hw : weight (stationaryDirection q.2) ≠ 0) :
    q ∈ embed K '' domain := by
  have hx := away_mark K.vertex h.2
  have hs : onSphere (stationaryDirection q.2) :=
    unitVector_onSphere (fun h ↦ (sub_ne_zero.mpr hx) ((WithLp.ofLp_injective 2) h))
  obtain ⟨hv,he⟩ := inverse_sphere hs hw
  refine ⟨inverse K q,⟨⟨hr,?_⟩,mem_ball_zero_iff.mpr hv⟩,?_⟩
  · change (parameter (coordinate q.1)).1 ∈ _ ∧ (parameter (coordinate q.1)).2 ∈ _
    rwa [parameter_coordinate]
  · change (parameter (coordinate q.1), mark+shell K (capRadius K.vertex q.2) •
      WithLp.toLp 2 (leaf (stereo (stationaryDirection q.2)))) = q
    rw [parameter_coordinate, shell_capRadius, he, radial_restore hx]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageCoordinates
