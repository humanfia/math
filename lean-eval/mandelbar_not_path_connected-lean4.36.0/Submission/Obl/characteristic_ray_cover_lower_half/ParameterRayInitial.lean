import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.ParameterRayGrid

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height

/-! Initial ray enclosures, uniform for every Mandelbar parameter. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

lemma exp_green_small_norm_two {c z : ℂ} (hc : ‖c‖ ≤ 2)
    (hz : ‖z‖ ≤ escR c) : Real.exp (green c z) < 65536 := by
  have hR : escR c ≤ 6 := by unfold escR; linarith
  have hR0 := escR_pos c
  have hg := Real.exp_le_exp.mpr (green_le_of_norm_le hz)
  have he : Real.exp (Real.log (escR c) + greenConst c) =
      2 * Real.exp 1 * escR c ^ 4 := by
    unfold greenConst
    rw [Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log hR0, Real.exp_log (by positivity : 0 < 2 * escR c ^ 2)]
    ring
  rw [he] at hg
  have hbound : 2 * Real.exp 1 * escR c ^ 4 < 6 * (6 : ℝ) ^ 4 := by
    calc
      _ ≤ 2 * Real.exp 1 * 6 ^ 4 := by gcongr
      _ < 6 * 6 ^ 4 := by nlinarith [Real.exp_one_lt_three]
  norm_num at hbound
  linarith

lemma bpt_sub_rpt_le_two_mandelbar {c : ℂ} (hc : c ∈ Mandelbar) {u θ : ℝ} (hu : 0 < u)
    (hlarge : 65536 ≤ Real.exp u) : ‖bpt c u θ - rpt u θ‖ ≤ 2 := by
  have hc2 : ‖c‖ ≤ 2 := by
    simpa only [mem_closedBall, dist_zero_right] using mandelbar_subset_closedBall hc
  have hg := green_bpt hc hu θ
  have hz : escR c < ‖bpt c u θ‖ := by
    by_contra h
    have := exp_green_small_norm_two hc2 (le_of_not_gt h)
    rw [hg] at this
    linarith
  have hb := norm_bott_sub_le hc hz
  have hcoord : bott c (bpt c u θ) = rpt u θ := by
    rw [← bchart_apply, bchart_bpt hc hu θ]
  rw [hcoord, norm_sub_rev] at hb
  refine hb.trans ?_
  rw [div_le_iff₀ ((escR_pos c).trans hz)]
  unfold escR at hz
  linarith

lemma parameter_bpt_radial_disk {c : ℂ} (hc : c ∈ Mandelbar) {u R : ℝ} (hR : 65536 ≤ R)
    (hu : Real.exp u = R) (j : Fin 10) :
    ‖bpt c u (traceAngle j) - (R : ℂ) * (traceUnit j).center‖ ≤ 2 + R / 1000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero, hu]; linarith
    exact Real.exp_lt_exp.mp this
  have hlarge : 65536 ≤ Real.exp u := hu ▸ hR
  have h1 := bpt_sub_rpt_le_two_mandelbar hc (θ := traceAngle j) hu0 hlarge
  have h2 := norm_rpt_sub_scaled_unit_le hu (by linarith : 0 ≤ R)
    (by simp : |R - R| ≤ 0) (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (rpt u (traceAngle j)) ((R : ℂ) * (traceUnit j).center)
  linarith

lemma parameter_bpt_annular_disk {c : ℂ} (hc : c ∈ Mandelbar) {u R : ℝ} (hR : 65536 ≤ R)
    (hu : R ≤ Real.exp u ∧ Real.exp u ≤ 2 * R) (j : Fin 10) :
    ‖bpt c u (traceAngle j) - ((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center‖ ≤
      R / 2 + 2 + 3 * R / 2000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero]; linarith [hu.1]
    exact Real.exp_lt_exp.mp this
  have h1 := bpt_sub_rpt_le_two_mandelbar hc (θ := traceAngle j) hu0 (hR.trans hu.1)
  have hd : |Real.exp u - 3 * R / 2| ≤ R / 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have h2 := norm_rpt_sub_scaled_unit_le (u := u) rfl (by linarith : 0 ≤ 3 * R / 2)
    hd (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (rpt u (traceAngle j)) (((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center)
  linarith

def parameterInitialRadius (i : Fin 16) : ℚ := 2 ^ (16 + i.val)

def parameterDisks_0 : ParameterRayRow := fun i j =>
  ⟨3 * parameterInitialRadius i / 2 * (traceUnit j).x,
    3 * parameterInitialRadius i / 2 * (traceUnit j).y,
    parameterInitialRadius i / 2 + 2 + 3 * parameterInitialRadius i / 2000⟩

def parameterEndpoints_0 : ParameterRayRow := fun i j =>
  ⟨parameterInitialRadius i * (traceUnit j).x,
    parameterInitialRadius i * (traceUnit j).y,
    2 + parameterInitialRadius i / 1000⟩

lemma exp_parameterGridTime (i : ℕ) : Real.exp (parameterGridTime i) = 2 ^ (16 + i) := by
  unfold parameterGridTime
  rw [show (16 + (i : ℝ)) = ((16 + i : ℕ) : ℝ) by norm_cast,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem parameterBounds_0 {c : ℂ} (hc : c ∈ Mandelbar) : ParameterTraceBounds c 0 parameterDisks_0 parameterEndpoints_0 := by
  intro i j
  have hR : (65536 : ℝ) ≤ parameterInitialRadius i := by
    dsimp [parameterInitialRadius]
    push_cast
    calc
      (65536 : ℝ) = 2 ^ (16 : ℕ) := by norm_num
      _ ≤ 2 ^ (16 + i.val) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : (parameterDisks_0 i j).center =
      ((3 * (parameterInitialRadius i : ℝ) / 2 : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [parameterDisks_0, RationalRayDisk.center]
  have he : (parameterEndpoints_0 i j).center =
      ((parameterInitialRadius i : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [parameterEndpoints_0, RationalRayDisk.center]
  constructor
  · intro t ht
    have hut : (parameterInitialRadius i : ℝ) ≤ Real.exp t ∧ Real.exp t ≤ 2 * parameterInitialRadius i := by
      have hl := Real.exp_le_exp.mpr ht.1
      have hh := Real.exp_le_exp.mpr ht.2
      rw [exp_parameterGridTime] at hl hh
      dsimp [parameterInitialRadius]
      push_cast
      constructor
      · exact hl
      · convert hh using 1
        rw [show 16 + (i.val + 1) = (16 + i.val) + 1 by omega, pow_succ]
        ring
    have h := parameter_bpt_annular_disk hc hR hut j
    rw [hd]
    simpa only [parameterTraceCurve, pow_zero, div_one, parameterDisks_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using h
  · have hut : Real.exp (parameterGridTime i.val) = (parameterInitialRadius i : ℝ) := by
      rw [exp_parameterGridTime]
      simp [parameterInitialRadius]
    have h := parameter_bpt_radial_disk hc hR hut j
    rw [he]
    simpa only [parameterTraceCurve, pow_zero, div_one, parameterEndpoints_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h


end Submission.Obl.characteristic_ray_cover_lower_half
