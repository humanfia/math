import Submission.Lib.RoundTubeGeometry.Model
import Submission.Lib.SquareTubeGeometry.Model
import Submission.Lib.SolidTorusSlopes

/-! Match the square and Euclidean round models, including their central curves. -/

namespace Submission.Lib.RoundTubeGeometry

open LeanEval.KnotTheory Set Metric Function Filter
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Lib.PolyhedralTorus
open Submission.Lib.SquareTubeGeometry
open scoped Topology ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preserve the radius on each ray when changing the norm used on a meridian disk. -/
private def radial (e : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖e x‖) • e x

private theorem radial_norm (e : E ≃L[ℝ] F) (x : E) : ‖radial e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [radial,hx]
  · have he : e x ≠ 0 := by simpa using hx
    have h := norm_ne_zero_iff.mpr he
    rw [radial,norm_smul,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ h]

private theorem radial_inverse (e : E ≃L[ℝ] F) (x : E) : radial e.symm (radial e x) = x := by
  by_cases hx : x = 0
  · simp [radial,hx]
  have hy : e x ≠ 0 := by rwa [← map_zero e,ne_eq,e.injective.eq_iff]
  have hp : 0 < ‖x‖ / ‖e x‖ := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have he : e.symm (radial e x) = (‖x‖ / ‖e x‖) • x := by simp [radial]
  rw [radial,radial_norm,he,norm_smul,Real.norm_of_nonneg hp.le,smul_smul]
  have hh : ‖x‖ / ((‖x‖ / ‖e x‖) * ‖x‖) * (‖x‖ / ‖e x‖) = 1 := by
    field_simp [norm_ne_zero_iff.mpr hx,norm_ne_zero_iff.mpr hy]
  rw [hh,one_smul]

private theorem radial_continuous (e : E ≃L[ℝ] F) : Continuous (radial e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,show radial e 0 = 0 by simp [radial],tendsto_zero_iff_norm_tendsto_zero]
    simpa only [radial_norm,norm_zero] using (continuous_norm.tendsto (0:E))
  · exact ((continuous_norm.continuousAt.div (e.continuous.norm.continuousAt)
      (by simpa using hx : ‖e x‖ ≠ 0)).smul e.continuous.continuousAt)

private def radialEquiv (e : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := radial e
  invFun := radial e.symm
  left_inv := radial_inverse e
  right_inv := radial_inverse e.symm
  continuous_toFun := radial_continuous e
  continuous_invFun := radial_continuous e.symm

/-- Product coordinates on the complement of the vertical axis. -/
def polarChart : OpenPartialHomeomorph (Circle × ℂ) R3 where
  toFun q := place q.1 q.2
  invFun x := (phase (base x),normal x)
  source := {q | 0 < 1+q.2.re}
  target := {x | base x ≠ 0}
  map_source' := by
    intro q hq
    change (1+q.2.re) • (q.1 : ℂ) ≠ 0
    exact smul_ne_zero (ne_of_gt hq) q.1.coe_ne_zero
  map_target' := by
    intro x hx
    change 0 < 1 + (‖base x‖-1)
    rw [add_sub_cancel]
    exact norm_pos_iff.mpr hx
  left_inv' := fun q hq => Prod.ext (phase_place q.1 hq) (normal_place q.1 (le_of_lt hq))
  right_inv' := fun x _ => place_phase_normal x
  open_source := isOpen_lt continuous_const (continuous_const.add (Complex.continuous_re.comp continuous_snd))
  open_target := isOpen_ne.preimage base.continuous
  continuousOn_toFun := by
    have cu : Continuous (fun p : Circle × ℂ => (p.1 : ℂ)) := continuous_subtype_val.comp continuous_fst
    exact (place_smooth.continuous.comp (f := fun q : Circle × ℂ => ((q.1:ℂ),q.2))
      (cu.prodMk continuous_snd)).continuousOn
  continuousOn_invFun := by
    intro x hx
    have c : ContinuousAt (fun y => (phase (base y) : ℂ)) x :=
      (phase_smooth hx).continuousAt.comp (f := base) base.continuous.continuousAt
    have cu : ContinuousAt (fun y => phase (base y)) x := tendsto_subtype_rng.mpr c
    exact (cu.prodMk normal_cont.continuousAt).continuousWithinAt

def squareAngle : Square ≃ₜ Circle :=
  Submission.Lib.SolidTorusSlopes.squareParam.symm.trans (AddCircle.homeomorphCircle one_ne_zero)

private def fromSquare (r : ℝ) (hr : 0 < r) : Square × Plane ≃ₜ Circle × ℂ :=
  squareAngle.prodCongr ((radialEquiv Complex.equivRealProdCLM.symm).trans (Homeomorph.smulOfNeZero r hr.ne'))

private theorem fromSquare_norm {r : ℝ} (hr : 0 < r) (p : Square × Plane) :
    ‖(fromSquare r hr p).2‖ = r * ‖p.2‖ := by
  change ‖r • radial Complex.equivRealProdCLM.symm p.2‖ = _
  rw [norm_smul,Real.norm_of_nonneg hr.le,radial_norm]

/-- An open change of model defined on the entire closed square solid torus. -/
def squareRound {r : ℝ} (hr : 0 < r) : OpenPartialHomeomorph R3 R3 :=
  (squareChart.symm.transHomeomorph (fromSquare r hr)).trans polarChart

theorem squareRound_source {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    tube ⊆ (squareRound hr).source := by
  intro x hx
  have hx' : x ∈ squareChart.target := sublevel_target (by norm_num : (1:ℝ)<2) hx
  let p := squareChart.symm x
  have hp : p ∈ squareChart.source := squareChart.map_target hx'
  have hd : depth x = ‖p.2‖ := by simpa only [p,squareChart.right_inv hx'] using squareChart_depth hp
  have hp' : ‖p.2‖ ≤ 1 := hd ▸ hx
  refine ⟨hx',?_⟩
  let v := (fromSquare r hr p).2
  change 0 < 1 + v.re
  have hv : ‖v‖ ≤ r := (fromSquare_norm hr p).le.trans ((mul_le_mul_of_nonneg_left hp' hr.le).trans_eq (mul_one r))
  linarith [neg_abs_le v.re, Complex.abs_re_le_norm v]

theorem normal_squareRound {r : ℝ} (hr : 0 < r) (hr' : r < 1) {x : R3} (hx : x ∈ tube) :
    ‖normal (squareRound hr x)‖ = r * depth x := by
  let p := squareChart.symm x
  let q := fromSquare r hr p
  have hs := squareRound_source hr hr' hx
  have hq : q ∈ polarChart.source := hs.2
  change ‖normal (place q.1 q.2)‖ = _
  rw [normal_place q.1 (le_of_lt hq),fromSquare_norm]
  have ht : x ∈ squareChart.target := hs.1
  rw [← squareChart_depth (squareChart.map_target ht),squareChart.right_inv ht]

theorem squareRound_image {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    squareRound hr '' tube = Tube r := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply (mem_tube hr.le).mpr
    rw [normal_squareRound hr hr' hx]
    exact (mul_le_mul_of_nonneg_left (show depth x ≤ 1 from hx) hr.le).trans_eq (mul_one r)
  · intro x hx
    let q := polarChart.symm x
    let p := (fromSquare r hr).symm q
    have hq : x ∈ polarChart.target := positive_base ((mem_tube hr.le).mp hx) hr'
    have he : fromSquare r hr p = q := (fromSquare r hr).apply_symm_apply q
    have hp : ‖p.2‖ ≤ 1 := by
      have h := fromSquare_norm hr p
      rw [he] at h
      have hx' : ‖q.2‖ ≤ r := (mem_tube hr.le).mp hx
      nlinarith [hr]
    have hps : p ∈ squareChart.source := productDisk_source (r := 1) (by norm_num)
      ⟨trivial,mem_closedBall_zero_iff.mpr hp⟩
    refine ⟨squareChart p,(squareChart_depth hps).le.trans hp,?_⟩
    change polarChart (fromSquare r hr (squareChart.symm (squareChart p))) = x
    rw [squareChart.left_inv hps,he,polarChart.right_inv hq]

theorem squareRound_core {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    squareRound hr '' core = redCircle := by
  have ht : core ⊆ tube := fun z hz => (show depth z = 0 from hz).le.trans zero_le_one
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    apply normal_zero.mp
    apply norm_eq_zero.mp
    rw [normal_squareRound hr hr' (ht hx),show depth x = 0 from hx,mul_zero]
  · intro x hx
    have hx' : x ∈ Tube r := self_subset_cthickening redCircle hx
    obtain ⟨y,hy,rfl⟩ := (squareRound_image hr hr').symm ▸ hx'
    refine ⟨y,?_,rfl⟩
    have h := normal_squareRound hr hr' hy
    rw [normal_zero.mpr hx,norm_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr.ne'

/-- The ordinary complex direction of an angle measured in turns. -/
def anglePoint : Submission.Lib.SolidTorusSlopes.Angle ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

theorem squareAngle_param (t : Submission.Lib.SolidTorusSlopes.Angle) :
    squareAngle (SolidTorusSlopes.squareParam t) = anglePoint t :=
  congrArg anglePoint (SolidTorusSlopes.squareParam.symm_apply_apply t)

private theorem radial_on_square (u : Square) :
    radial Complex.equivRealProdCLM.symm u.val = (squareAngle u : ℂ) := by
  rw [radial,mem_sphere_zero_iff_norm.mp u.property,one_div]
  change _ = ((anglePoint (anglePoint.symm _)) : ℂ)
  rw [anglePoint.apply_symm_apply]
  rfl

/-- Boundary coordinates of the square are carried to the longitude and
meridian of the round model, with the same angles. -/
theorem squareRound_boundaryPoint {r : ℝ} (hr : 0 < r) (z : SolidTorusSlopes.Torus) :
    squareRound hr (SolidTorusSlopes.boundaryPoint z).val =
      place (anglePoint z.1) (r • (anglePoint z.2 : ℂ)) := by
  let p : Square × Plane := (SolidTorusSlopes.squareParam z.1, (SolidTorusSlopes.squareParam z.2).val)
  have hs : p ∈ squareChart.source := productDisk_source (r := 1) (by norm_num)
    ⟨trivial, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (SolidTorusSlopes.squareParam z.2).property).le⟩
  change polarChart (fromSquare r hr (squareChart.symm (squareChart p))) = _
  rw [squareChart.left_inv hs]
  change place (squareAngle (SolidTorusSlopes.squareParam z.1))
    (r • radial Complex.equivRealProdCLM.symm (SolidTorusSlopes.squareParam z.2).val) = _
  rw [radial_on_square, squareAngle_param, squareAngle_param]

end
end Submission.Lib.RoundTubeGeometry
