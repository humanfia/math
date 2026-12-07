-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIVertexChart.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIVertexChart.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIThirdMeridian

/-! # A chart for the actual type-II marked spherical collar -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIVertexChart

open Set Metric Filter Topology TypeIISurface TypeIIPush TypeIIFlux TypeIIMeridians TypeIICap
open TypeIICollar TypeIIThirdMeridian
open scoped unitInterval ContDiff

noncomputable section

abbrev Chart := Domain × ℂ
abbrev PageChart := (ℝ × ℝ) × V

def parameter (w : ℂ) : ℝ × ℝ := ((w.re+8)/16,(w.im+8)/16)

theorem smooth_parameter : ContDiff ℝ ∞ parameter :=
  ((Complex.reCLM.contDiff.add contDiff_const).div_const _).prodMk
    ((Complex.imCLM.contDiff.add contDiff_const).div_const _)

theorem coordinate_parameter (w : ℂ) : coordinate (parameter w) = w := by
  apply Complex.ext <;> simp [coordinate, parameter] <;> ring

variable (K : FilledMotions)

def shell (r : ℝ) := K.r/2 + K.r*r/8

def point (r : ℝ) (v : ℂ) : V := mark + shell K r • WithLp.toLp 2 (leaf v)

def embed (p : Chart) : PageChart := (parameter p.1.2, point K p.1.1 p.2)

theorem smooth_embed : ContDiff ℝ ∞ (embed K) := by
  have hs : ContDiff ℝ ∞ (shell K) :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _)
  have hl : ContDiff ℝ ∞ leaf := smooth_horiz.prodMk smooth_height
  have hu : ContDiff ℝ ∞ (fun v : ℂ ↦ WithLp.toLp 2 (leaf v)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp hl
  exact (smooth_parameter.comp (contDiff_snd.comp contDiff_fst)).prodMk
    (contDiff_const.add ((hs.comp (contDiff_fst.comp contDiff_fst)).smul (hu.comp contDiff_snd)))

theorem norm_leaf (v : ℂ) : ‖WithLp.toLp 2 (leaf v)‖ = 1 := by
  have he := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (leaf v))
  change _ = ‖horiz v‖^2 + ‖height v‖^2 at he
  rw [Real.norm_eq_abs, sq_abs, on_sphere] at he
  nlinarith [norm_nonneg (WithLp.toLp 2 (leaf v))]

theorem shell_bounds {r : ℝ} (hr : r ∈ Icc 0 1) :
    K.r/2 ≤ shell K r ∧ shell K r ≤ 5*K.r/8 := by
  unfold shell
  constructor
  · linarith [mul_nonneg K.positive.le hr.1]
  · nlinarith [mul_nonneg K.positive.le (sub_nonneg.mpr hr.2)]

theorem shell_extended {r : ℝ} (hr : r ∈ Icc 0 2) :
    K.r/2 ≤ shell K r ∧ shell K r ≤ 3*K.r/4 := by
  unfold shell
  constructor
  · linarith [mul_nonneg K.positive.le hr.1]
  · nlinarith [mul_nonneg K.positive.le (sub_nonneg.mpr hr.2)]

theorem radius_point_extended {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) : radius (point K r v) = shell K r := by
  have hp := (half_pos K.positive).le.trans (shell_extended K hr).1
  simp [radius, point, norm_smul, Real.norm_of_nonneg hp, norm_leaf]

theorem point_in_extended_region {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) : point K r v ∈ K.vertex.region := by
  have hb := shell_extended K hr
  obtain ⟨hh,ha,hp⟩ := distance_bounds (point K r v)
  rw [radius_point_extended K hr] at hh ha hp
  change 0 ≤ K.vertex.clearance _
  unfold Model.clearance
  simp only [le_min_iff, sub_nonneg]
  change ‖point K r v‖ ≤ K.R ∧ K.r ≤ ‖(point K r v).fst‖ ∧
    K.r ≤ ‖point K r v - peg‖ ∧ K.r/2 ≤ radius _
  rw [radius_point_extended K hr]
  exact ⟨by linarith [K.room, hb.2, K.positive], by linarith [K.small, hb.2],
    by linarith [K.small, hb.2], hb.1⟩

theorem radius_point {r : ℝ} (hr : r ∈ Icc 0 1) (v : ℂ) :
    radius (point K r v) = shell K r :=
  radius_point_extended K ⟨hr.1, by linarith [hr.2]⟩ v

theorem point_in_region {r : ℝ} (hr : r ∈ Icc 0 1) (v : ℂ) :
    point K r v ∈ K.vertex.region :=
  point_in_extended_region K ⟨hr.1, by linarith [hr.2]⟩ v

def active (p : Chart) : Prop := p.1.1 ∈ Ioo (0:ℝ) 1 ∧
  (parameter p.1.2).1 ∈ Ioo (0:ℝ) 1 ∧ (parameter p.1.2).2 ∈ Ioo (0:ℝ) 1

theorem active_open : IsOpen {p : Chart | active p} := by
  have hp : Continuous (fun p : Chart ↦ parameter p.1.2) :=
    smooth_parameter.continuous.comp (continuous_snd.comp continuous_fst)
  exact (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage hp.fst).inter (isOpen_Ioo.preimage hp.snd))

def extended (p : Chart) : Prop := p.1.1 ∈ Ioo (0:ℝ) 2 ∧
  (parameter p.1.2).1 ∈ Ioo (0:ℝ) 1 ∧ (parameter p.1.2).2 ∈ Ioo (0:ℝ) 1

theorem active_extended {p : Chart} (h : active p) : extended p :=
  ⟨⟨h.1.1, by linarith [h.1.2]⟩,h.2⟩

theorem extended_open : IsOpen {p : Chart | extended p} := by
  have hp : Continuous (fun p : Chart ↦ parameter p.1.2) :=
    smooth_parameter.continuous.comp (continuous_snd.comp continuous_fst)
  exact (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_Ioo.preimage hp.fst).inter (isOpen_Ioo.preimage hp.snd))

theorem capRadius_point {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) :
    capRadius K.vertex (point K r v) = r := by
  change 8*(radius (point K r v)-K.r/2)/K.r = _
  rw [radius_point_extended K hr]
  unfold shell
  field_simp [K.positive.ne']
  ring

theorem stationary_point {r : ℝ} (hr : r ∈ Icc 0 2) (v : ℂ) :
    stationaryDirection (point K r v) = leaf v := by
  have h := (half_pos K.positive).trans_le (shell_extended K hr).1
  rw [stationaryDirection, point, add_sub_cancel_left]
  change ‖shell K r • WithLp.toLp 2 (leaf v)‖⁻¹ • (shell K r • leaf v) = _
  rw [norm_smul, Real.norm_of_nonneg h.le, norm_leaf, mul_one, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]

theorem moving_on_extended_chart {p : Chart} (h : extended p) :
    moving K.vertex (embed K p).1 (embed K p).2 = pair p.1.1 p.1.2 := by
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1, h.2.1.1.le, h.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2, h.2.2.1.le, h.2.2.2.le⟩
  have hd : radius (point K p.1.1 p.2) ≤ 3*K.vertex.r/4 := by
    rw [radius_point_extended K hr]
    exact (shell_extended K hr).2
  have he := moving_inner K.vertex s t hd
  change moving K.vertex (parameter p.1.2) _ = pair _ (coordinate (parameter p.1.2)) at he
  change moving K.vertex (parameter p.1.2) (point K p.1.1 p.2) = _
  rw [he, coordinate_parameter, capRadius_point K hr]

theorem third_on_extended_chart {p : Chart} (h : extended p) :
    direction K (embed K p).1 (embed K p).2 = leaf p.2 := by
  have hr : p.1.1 ∈ Icc (0:ℝ) 2 := ⟨h.1.1.le,h.1.2.le⟩
  let s : I := ⟨(parameter p.1.2).1, h.2.1.1.le, h.2.1.2.le⟩
  let t : I := ⟨(parameter p.1.2).2, h.2.2.1.le, h.2.2.2.le⟩
  have hd : radius (point K p.1.1 p.2) ≤ K.r := by
    rw [radius_point_extended K hr]
    linarith [(shell_extended K hr).2, K.positive]
  exact (direction_inner K s t hd).trans (stationary_point K hr _)

theorem moving_on_chart {p : Chart} (h : active p) :
    moving K.vertex (embed K p).1 (embed K p).2 = pair p.1.1 p.1.2 :=
  moving_on_extended_chart K (active_extended h)

theorem third_on_chart {p : Chart} (h : active p) :
    direction K (embed K p).1 (embed K p).2 = leaf p.2 :=
  third_on_extended_chart K (active_extended h)

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIVertexChart
