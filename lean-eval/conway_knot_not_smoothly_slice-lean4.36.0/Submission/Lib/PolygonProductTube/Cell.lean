import Submission.Lib.PolygonMotion

/-! Piecewise affine coordinates for a solid prism following one polygon edge. -/

namespace Submission.Lib.PolygonProductTube

open LeanEval.KnotTheory Set
noncomputable section

/-- Transfer the transverse coordinate to the terminal frame inside two planes
through the initial edge center. -/
def bend (ε t u : ℝ) : ℝ := max (-(ε*t)) (min (ε*t) u)

theorem bend_zero_time (ε u : ℝ) : bend ε 0 u = 0 := by
  simp [bend]

theorem bend_zero_width (ε t : ℝ) (ht : 0 ≤ ε*t) : bend ε t 0 = 0 := by
  simp [bend, min_eq_right ht, max_eq_right (neg_nonpos.mpr ht)]

theorem bend_one_time {ε u : ℝ} (hu : |u| ≤ ε) : bend ε 1 u = u := by
  rcases abs_le.mp hu with ⟨hl,hr⟩
  simp [bend, hr, hl]

theorem abs_bend_le {ε t : ℝ} (ht : 0 ≤ ε*t) (u : ℝ) : |bend ε t u| ≤ ε*t := by
  exact abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

theorem abs_sub_bend_le {ε t u : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) (hu : |u| ≤ ε) :
    |u - bend ε t u| ≤ ε*(1-t) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have hprod := mul_nonneg hε ht.1
  have hspan := mul_nonneg hε (sub_nonneg.mpr ht.2)
  unfold bend
  rw [max_def, min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem bend_sub_le {ε : ℝ} (hε : 0 ≤ ε) (t s u : ℝ) :
    |bend ε t u - bend ε s u| ≤ ε * |t-s| := by
  have h : |ε*t-ε*s| = ε * |t-s| := by rw [← mul_sub, abs_mul, abs_of_nonneg hε]
  apply (abs_max_sub_max_le_max ..).trans
  apply max_le
  · rw [show -(ε*t) - -(ε*s) = -(ε*t-ε*s) by ring, abs_neg, h]
  · refine (abs_min_sub_min_le_max ..).trans ?_
    simp [h, mul_nonneg hε (abs_nonneg (t-s))]

/-- A linear functional measuring transverse displacement can have different
positive scales on the two end frames. Its value still determines the bend
coordinate once the longitudinal parameter is given. -/
theorem bend_rescale {ε t c : ℝ} (ht : 0 ≤ ε*t) (hc : 0 < c) (u : ℝ) :
    bend ε t ((u + (c-1)*bend ε t u)/c) = bend ε t u := by
  by_cases hl : u ≤ -(ε*t)
  · have hb : bend ε t u = -(ε*t) := by
      unfold bend
      exact max_eq_left ((min_le_right ..).trans hl)
    rw [hb]
    unfold bend
    apply max_eq_left
    apply (min_le_right ..).trans
    apply (div_le_iff₀ hc).2
    linarith
  by_cases hr : ε*t ≤ u
  · have hn : -(ε*t) ≤ ε*t := by linarith
    have hb : bend ε t u = ε*t := by simp [bend, min_eq_left hr, max_eq_right hn]
    rw [hb]
    unfold bend
    rw [min_eq_left, max_eq_right hn]
    apply (le_div_iff₀ hc).2
    linarith
  have hb : bend ε t u = u := by
    simp [bend, min_eq_right (le_of_not_ge hr), max_eq_right (le_of_not_ge hl)]
  rw [hb, show (u+(c-1)*u)/c = u by field_simp; ring, hb]

/-- The start and end cross-sections are spanned by `w₀,d` and `w₁,d`. -/
def point (p e w₀ w₁ d : R3) (ε t u v : ℝ) : R3 :=
  p + t • e + u • w₀ + bend ε t u • (w₁-w₀) + v • d

theorem point_start (p e w₀ w₁ d : R3) (ε u v : ℝ) :
    point p e w₀ w₁ d ε 0 u v = p + u • w₀ + v • d := by
  simp [point, bend_zero_time]

theorem point_end (p e w₀ w₁ d : R3) (ε u v : ℝ) (hu : |u| ≤ ε) :
    point p e w₀ w₁ d ε 1 u v = (p+e) + u • w₁ + v • d := by
  rw [point, bend_one_time hu, one_smul]
  module

theorem point_core (p e w₀ w₁ d : R3) {ε t : ℝ} (ht : 0 ≤ ε*t) :
    point p e w₀ w₁ d ε t 0 0 = p + t • e := by simp [point, bend_zero_width ε t ht]

theorem continuous_point (p e w₀ w₁ d : R3) (ε : ℝ) :
    Continuous (fun x : ℝ × ℝ × ℝ => point p e w₀ w₁ d ε x.1 x.2.1 x.2.2) := by
  unfold point bend
  fun_prop

/-- Positive transverse widths on both cross-sections, together with a small
width in the longitudinal coordinate, give a globally injective prism. -/
theorem point_injective {p e w₀ w₁ d : R3} {ε : ℝ}
    (L K : R3 →ₗ[ℝ] ℝ) (hLe : L e = 0) (hLd : L d = 0) (hLw : L w₀ = 1)
    (hLw' : 0 < L w₁) (hKe : K e = 1) (hKd : K d = 0) (hKw : K w₀ = 0)
    (hd : d ≠ 0) (hε : 0 ≤ ε) (hsmall : |K w₁| * ε < 1)
    {t s u z v r : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : point p e w₀ w₁ d ε t u v = point p e w₀ w₁ d ε s z r) :
    t = s ∧ u = z ∧ v = r := by
  have hL := congrArg L h
  have hK := congrArg K h
  simp only [point, map_add, map_smul, map_sub, smul_eq_mul, hLe, hLd, hLw, hKe, hKd,
    hKw, mul_zero, mul_one, add_zero, sub_zero] at hL hK
  let y := u + (L w₁ - 1)*bend ε t u
  have hys : y = z + (L w₁ - 1)*bend ε s z := by dsimp [y]; linarith
  have hbt : bend ε t (y/L w₁) = bend ε t u :=
    bend_rescale (mul_nonneg hε ht) hLw' u
  have hbs : bend ε s (y/L w₁) = bend ε s z := by
    rw [hys]; exact bend_rescale (mul_nonneg hε hs) hLw' z
  have hbound := bend_sub_le hε t s (y/L w₁)
  rw [hbt,hbs] at hbound
  have heq : t-s = -(K w₁ *(bend ε t u - bend ε s z)) := by linarith
  have habs := congrArg abs heq
  simp only [abs_neg,abs_mul] at habs
  have hts : t = s := by
    by_contra hne
    have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hle := mul_le_mul_of_nonneg_left hbound (abs_nonneg (K w₁))
    have hlt := mul_lt_mul_of_pos_right hsmall hpos
    nlinarith
  subst s
  have hb : bend ε t u = bend ε t z := hbt.symm.trans hbs
  have huz : u = z := by rw [hb] at hL; linarith
  subst z
  have hv : v • d = r • d := add_left_cancel h
  exact ⟨rfl,rfl, (smul_left_injective ℝ hd) hv⟩

/-- The end planes strictly separate the interior from adjacent prisms. -/
theorem start_side {p e w₀ w₁ d : R3} {ε t : ℝ} (A : R3 →ₗ[ℝ] ℝ)
    (hA : A w₀ = 0) (hD : A d = 0) (hε : 0 ≤ ε) (ht : 0 < t)
    (hsmall : |A w₁| * ε < A e) (u v : ℝ) :
    0 < A (point p e w₀ w₁ d ε t u v - p) := by
  have hb := abs_bend_le (mul_nonneg hε ht.le) u
  have hle := mul_le_mul_of_nonneg_left hb (abs_nonneg (A w₁))
  have hneg := neg_abs_le (bend ε t u * A w₁)
  rw [abs_mul] at hneg
  simp only [point, map_sub, map_add, map_smul, hA, hD, smul_eq_mul, mul_zero, add_zero, sub_zero]
  nlinarith [mul_lt_mul_of_pos_right hsmall ht]

theorem end_side {p e w₀ w₁ d : R3} {ε t u : ℝ} (A : R3 →ₗ[ℝ] ℝ)
    (hA : A w₁ = 0) (hD : A d = 0) (hε : 0 ≤ ε) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : |u| ≤ ε) (hsmall : |A w₀| * ε < A e) (v : ℝ) :
    A (point p e w₀ w₁ d ε t u v - (p+e)) < 0 := by
  have hb := abs_sub_bend_le hε ⟨ht.1,ht.2.le⟩ hu
  have hle := mul_le_mul_of_nonneg_left hb (abs_nonneg (A w₀))
  have hpos := le_abs_self ((u-bend ε t u)*A w₀)
  rw [abs_mul] at hpos
  simp only [point, map_sub, map_add, map_smul, hA, hD, smul_eq_mul, mul_zero, add_zero, zero_sub]
  nlinarith [mul_lt_mul_of_pos_right hsmall (sub_pos.mpr ht.2)]

end
end Submission.Lib.PolygonProductTube
