import Submission.Obl.Surgery__stationaryMeridianMoment.ConeMeasure

/-! # The spherical rows of the flattened stationary endpoint -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.ConeSphere
open Submission.Lib.SurgeryVertex
open Area.StationaryConeChart ConeMeasure Set Function Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

private def reflect : (ℂ × ℝ) →L[ℝ] Space :=
  Coordinates.vec3.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℂ ℝ))))

variable (S : Stationary)

def field (w : ℂ) : Space := reflect (Radial.plane (Readouts.scale S • w))

theorem smooth_field : ContDiff ℝ ∞ (field S) :=
  reflect.contDiff.comp (Radial.smooth_plane.comp ((Readouts.scale S • ContinuousLinearMap.id ℝ ℂ).contDiff))

theorem germ {x : X} (hx : x ∈ domain S) :
    (End.v S ∘ chart S) =ᶠ[𝓝 x] field S ∘ slopeL := by
  filter_upwards [(smooth_altitude S).continuous.continuousAt.eventually (lt_mem_nhds (altitude_pos S hx))]
    with y hy
  have hp : (pagePoint (chart S y)).2.fst = altitude S y • slopeL y := by
    apply Complex.ext
    · rw [Complex.smul_re,smul_eq_mul]; rfl
    · rw [Complex.smul_im,smul_eq_mul]; rfl
  change Coordinates.vec3 (Cap.direction _ (pagePoint (chart S y)).2) = _
  rw [Cap.direction,show (pagePoint (chart S y)).2.snd = altitude S y from rfl,ite_eq_left hy,hp,smul_smul]
  change Coordinates.vec3 (Cap.patch ((Readouts.scale S / altitude S y * altitude S y) • slopeL y)) = _
  rw [div_mul_cancel₀ _ hy.ne']
  rfl

private theorem reflect_area (p a b : ℂ × ℝ) :
    sphereRows (reflect p) 0 (reflect a) * sphereRows (reflect p) 1 (reflect b) -
    sphereRows (reflect p) 0 (reflect b) * sphereRows (reflect p) 1 (reflect a) =
    -(Radial.sphereArea p a b / (4*Real.pi)) := by
  rw [MeridianForm.sphere_minor]
  change (4*Real.pi)⁻¹ * (p.1.re*(a.1.im*(-b.2) - b.1.im*(-a.2)) +
    p.1.im*((-a.2)*b.1.re - (-b.2)*a.1.re) + (-p.2)*(a.1.re*b.1.im-b.1.re*a.1.im)) = _
  unfold Radial.sphereArea Radial.cross
  ring

def row (w : ℂ) (i : Fin 2) := (sphereRows (field S w) i).comp (fderiv ℝ (field S) w)

theorem minor (w : ℂ) :
    row S w 0 1 * row S w 1 Complex.I - row S w 0 Complex.I * row S w 1 1 = weight S w := by
  let L := Readouts.scale S
  let T : ℂ →L[ℝ] ℂ := L • ContinuousLinearMap.id ℝ ℂ
  have hd : HasFDerivAt (field S)
      (reflect.comp ((fderiv ℝ Radial.plane (T w)).comp T)) w :=
    reflect.hasFDerivAt.comp w ((Radial.smooth_plane.differentiable (by simp) (T w)).hasFDerivAt.comp w T.hasFDerivAt)
  simp only [row,hd.fderiv,ContinuousLinearMap.comp_apply]
  rw [show field S w = reflect (Radial.plane (T w)) from rfl,reflect_area,Radial.plane_area,neg_neg]
  have he : Radial.cross (T 1) (T Complex.I) = L^2 := by
    simp [T,Radial.cross,pow_two]
  rw [he]
  exact mul_comm _ _

theorem chart_row {x : X} (hx : x ∈ domain S) (i : Fin 2) :
    pullSphere (End.v S ∘ chart S) x i = (row S (slopeL x) i).comp slopeL := by
  have he := germ S hx
  have hd := (smooth_field S).differentiable (by simp) (slopeL x)
  unfold pullSphere
  rw [he.eq_of_nhds,he.fderiv_eq,fderiv_comp x hd slopeL.differentiableAt,ContinuousLinearMap.fderiv]
  rfl

private theorem flat_germ {x : X} (hx : x ∈ physical S) (hout : x ∉ chart S '' domain S) :
    End.v S =ᶠ[𝓝 x] fun _ ↦ Coordinates.vec3 Cap.south := by
  let v := (pagePoint x).2
  let L := Readouts.scale S
  have hL : 0 < L := Readouts.scale_pos S
  have hn : 0 < ‖v‖ := (half_pos S.push.positive).trans_le (hx.2 .mark)
  have h : v.snd < 4*L*‖v.fst‖ := by
    by_cases hz : 0 < v.snd
    · have hcap : S.push.R * ‖slopeOf (pagePoint x)‖ > 1/4 := by
        apply lt_of_not_ge
        intro hh
        exact hout ((chart_image S).symm ▸ ⟨hx,hz,hh⟩)
      change 1/4 < S.push.R * ‖v.snd⁻¹ • v.fst‖ at hcap
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz)] at hcap
      have hb : (1/4)*v.snd < S.push.R*‖v.fst‖ := by
        apply (lt_div_iff₀ hz).mp
        simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hcap
      have hl := mul_le_mul_of_nonneg_right (Readouts.scale_room S) (norm_nonneg v.fst)
      dsimp only [L]
      linarith
    · rcases lt_or_eq_of_le (le_of_not_gt hz) with hl | he
      · exact hl.trans_le (by positivity)
      · have hf : v.fst ≠ 0 := fun hf ↦ norm_pos_iff.mp hn ((WithLp.equiv 2 _).injective (Prod.ext hf he))
        rw [he]
        exact mul_pos (mul_pos (by norm_num) hL) (norm_pos_iff.mpr hf)
  have hv := Coordinates.smooth_page.snd.continuous
  have hp := (WithLp.continuous_fst 2 ℂ ℝ).comp hv
  have ht := (WithLp.continuous_snd 2 ℂ ℝ).comp hv
  filter_upwards [Filter.Tendsto.eventually_lt ht.continuousAt
    ((continuous_const.mul hp.norm).continuousAt) h] with y hy
  exact congrArg Coordinates.vec3 (Cap.flat hL hy.le)

theorem density_outside (F : S.Flags) (x : X) (hx : x ∈ physical S \ chart S '' domain S) :
    End.density S F x = 0 := by
  have h := flat_germ S hx.1 hx.2
  have hv : fderiv ℝ (End.v S) x = 0 := by rw [h.fderiv_eq]; simp
  unfold End.density rowDet
  apply Matrix.det_eq_zero_of_row_eq_zero 2
  intro j
  change (sphereRows (End.v S x) 0) (fderiv ℝ (End.v S) x _) = 0
  rw [hv]
  exact map_zero _

end
end Submission.Obl.Surgery__stationaryMeridianMoment.ConeSphere
