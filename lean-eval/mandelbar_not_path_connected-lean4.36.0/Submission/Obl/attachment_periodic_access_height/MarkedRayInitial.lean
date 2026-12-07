import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.MarkedRayGrid

-- v4.36 port: noncomputable section
noncomputable section


/-! Initial large-potential disk bounds for the marked ray grid. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma rpt_eq_mul_unit (u θ : ℝ) : rpt u θ = (Real.exp u : ℂ) * rpt 0 θ := by
  unfold rpt
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  simp

lemma norm_rpt_sub_scaled_unit_le {u θ R M δ e : ℝ} {q : ℂ}
    (hR : Real.exp u = R) (hM : 0 ≤ M) (hd : |R - M| ≤ δ)
    (hq : ‖rpt 0 θ - q‖ ≤ e) : ‖rpt u θ - (M : ℂ) * q‖ ≤ δ + M * e := by
  rw [rpt_eq_mul_unit, hR]
  have he : (R : ℂ) * rpt 0 θ - (M : ℂ) * q =
      ((R - M : ℝ) : ℂ) * rpt 0 θ + (M : ℂ) * (rpt 0 θ - q) := by
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖((R - M : ℝ) : ℂ) * rpt 0 θ‖ + ‖(M : ℂ) * (rpt 0 θ - q)‖ := norm_add_le _ _
    _ = |R - M| + M * ‖rpt 0 θ - q‖ := by
      rw [norm_mul, norm_mul, norm_rpt, Real.exp_zero, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
    _ ≤ δ + M * e := add_le_add hd (mul_le_mul_of_nonneg_left hq hM)

lemma marked_bpt_radial_disk {u R : ℝ} (hR : 4096 ≤ R)
    (hu : Real.exp u = R) (j : Fin 10) :
    ‖bpt cW u (traceAngle j) - (R : ℂ) * (traceUnit j).center‖ ≤ 2 + R / 1000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero, hu]; linarith
    exact Real.exp_lt_exp.mp this
  have hlarge : 4096 ≤ Real.exp u := hu ▸ hR
  have h1 := marked_bpt_sub_rpt_le_two (θ := traceAngle j) hu0 hlarge
  have h2 := norm_rpt_sub_scaled_unit_le hu (by linarith : 0 ≤ R)
    (by simp : |R - R| ≤ 0) (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt cW u (traceAngle j))
    (rpt u (traceAngle j)) ((R : ℂ) * (traceUnit j).center)
  linarith

lemma marked_bpt_annular_disk {u R : ℝ} (hR : 4096 ≤ R)
    (hu : R ≤ Real.exp u ∧ Real.exp u ≤ 2 * R) (j : Fin 10) :
    ‖bpt cW u (traceAngle j) - ((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center‖ ≤
      R / 2 + 2 + 3 * R / 2000 := by
  have hu0 : 0 < u := by
    have : Real.exp 0 < Real.exp u := by rw [Real.exp_zero]; linarith [hu.1]
    exact Real.exp_lt_exp.mp this
  have h1 := marked_bpt_sub_rpt_le_two (θ := traceAngle j) hu0 (hR.trans hu.1)
  have hd : |Real.exp u - 3 * R / 2| ≤ R / 2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have h2 := norm_rpt_sub_scaled_unit_le (u := u) rfl (by linarith : 0 ≤ 3 * R / 2)
    hd (trace_unit_error j)
  have h := norm_sub_le_norm_sub_add_norm_sub (bpt cW u (traceAngle j))
    (rpt u (traceAngle j)) (((3 * R / 2 : ℝ) : ℂ) * (traceUnit j).center)
  linarith

def traceInitialRadius (i : Fin 12) : ℚ := 2 ^ (12 + i.val)

def traceDisks_0 : RayDiskRow := fun i j =>
  ⟨3 * traceInitialRadius i / 2 * (traceUnit j).x,
    3 * traceInitialRadius i / 2 * (traceUnit j).y,
    traceInitialRadius i / 2 + 2 + 3 * traceInitialRadius i / 2000⟩

def traceEndpoints_0 : RayDiskRow := fun i j =>
  ⟨traceInitialRadius i * (traceUnit j).x,
    traceInitialRadius i * (traceUnit j).y,
    2 + traceInitialRadius i / 1000⟩

lemma exp_traceGridTime (i : ℕ) : Real.exp (traceGridTime i) = 2 ^ (12 + i) := by
  unfold traceGridTime
  rw [show (12 + (i : ℝ)) = ((12 + i : ℕ) : ℝ) by norm_cast,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem traceBounds_0 : TraceRowBounds 0 traceDisks_0 traceEndpoints_0 := by
  intro i j
  have hR : (4096 : ℝ) ≤ traceInitialRadius i := by
    dsimp [traceInitialRadius]
    push_cast
    calc
      (4096 : ℝ) = 2 ^ (12 : ℕ) := by norm_num
      _ ≤ 2 ^ (12 + i.val) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : (traceDisks_0 i j).center =
      ((3 * (traceInitialRadius i : ℝ) / 2 : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [traceDisks_0, RationalRayDisk.center]
  have he : (traceEndpoints_0 i j).center =
      ((traceInitialRadius i : ℝ) : ℂ) * (traceUnit j).center := by
    apply Complex.ext <;> simp [traceEndpoints_0, RationalRayDisk.center]
  constructor
  · intro t ht
    have hut : (traceInitialRadius i : ℝ) ≤ Real.exp t ∧ Real.exp t ≤ 2 * traceInitialRadius i := by
      have hl := Real.exp_le_exp.mpr ht.1
      have hh := Real.exp_le_exp.mpr ht.2
      rw [exp_traceGridTime] at hl hh
      dsimp [traceInitialRadius]
      push_cast
      constructor
      · exact hl
      · convert hh using 1
        rw [show 12 + (i.val + 1) = (12 + i.val) + 1 by omega, pow_succ]
        ring
    have h := marked_bpt_annular_disk hR hut j
    rw [hd]
    simpa only [traceCurve, pow_zero, div_one, traceDisks_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using h
  · have hut : Real.exp (traceGridTime i.val) = (traceInitialRadius i : ℝ) := by
      rw [exp_traceGridTime]
      simp [traceInitialRadius]
    have h := marked_bpt_radial_disk hR hut j
    rw [he]
    simpa only [traceCurve, pow_zero, div_one, traceEndpoints_0,
      Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h

end Submission.Obl.attachment_periodic_access_height
