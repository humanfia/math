import Submission.CM163EqualJ
import Submission.CM163RadicalBounds

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

def guilleraSmallFactor (u v : ℂ) : ℂ :=
  u ^ 8 * v ^ 4 + u ^ 4 * v ^ 8 + 16

def guilleraLargeFactor (u v : ℂ) : ℂ :=
  u ^ 16 * v ^ 8 - u ^ 12 * v ^ 12 + u ^ 8 * v ^ 16 -
    16 * u ^ 8 * v ^ 4 - 16 * u ^ 4 * v ^ 8 + 256

theorem weberInvariant_cross_factorization (u v : ℂ) :
    u ^ 12 * (v ^ 12 - 16) ^ 3 -
        v ^ 12 * (u ^ 12 - 16) ^ 3 =
      -(u - v) * (u + v) * (u ^ 2 + v ^ 2) *
        (u ^ 2 - u * v + v ^ 2) * (u ^ 2 + u * v + v ^ 2) *
        (u ^ 4 - u ^ 2 * v ^ 2 + v ^ 4) *
        guilleraSmallFactor u v * guilleraLargeFactor u v := by
  unfold guilleraSmallFactor guilleraLargeFactor
  ring

theorem guilleraUAnalytic_sub_V_ne_zero :
    guilleraUAnalytic - guilleraVAnalytic ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [guilleraUAnalytic_im] at hi
  linarith [guilleraVAnalytic_rectangle.2.2.2]

theorem guilleraUAnalytic_add_V_ne_zero :
    guilleraUAnalytic + guilleraVAnalytic ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [guilleraUAnalytic_im] at hi
  linarith [guilleraVAnalytic_rectangle.2.2.2]

theorem guilleraAnalytic_sum_squares_ne_zero :
    guilleraUAnalytic ^ 2 + guilleraVAnalytic ^ 2 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [pow_two, Complex.mul_im, guilleraUAnalytic_im] at hi
  nlinarith [guilleraVAnalytic_rectangle.1,
    guilleraVAnalytic_rectangle.2.2.2]

theorem guilleraAnalytic_minus_mixed_ne_zero :
    guilleraUAnalytic ^ 2 - guilleraUAnalytic * guilleraVAnalytic +
      guilleraVAnalytic ^ 2 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [pow_two, Complex.mul_im, guilleraUAnalytic_im] at hi
  nlinarith [guilleraUAnalytic_sharp_bounds.1,
    guilleraUAnalytic_sharp_bounds.2, guilleraVAnalytic_rectangle.1,
    guilleraVAnalytic_rectangle.2.2.2]

theorem guilleraAnalytic_plus_mixed_ne_zero :
    guilleraUAnalytic ^ 2 + guilleraUAnalytic * guilleraVAnalytic +
      guilleraVAnalytic ^ 2 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [pow_two, Complex.mul_im, guilleraUAnalytic_im] at hi
  nlinarith [guilleraUAnalytic_sharp_bounds.1,
    guilleraUAnalytic_sharp_bounds.2, guilleraVAnalytic_rectangle.1,
    guilleraVAnalytic_rectangle.2.2.2]

theorem guilleraAnalytic_quartic_factor_ne_zero :
    guilleraUAnalytic ^ 4 - guilleraUAnalytic ^ 2 * guilleraVAnalytic ^ 2 +
      guilleraVAnalytic ^ 4 ≠ 0 := by
  intro h
  let u := guilleraUAnalytic.re
  let r := guilleraVAnalytic.re
  let y := guilleraVAnalytic.im
  have huim := guilleraUAnalytic_im
  have hrlo : (2 : ℝ) < r := guilleraVAnalytic_rectangle.1
  have hrhi : r < (21 : ℝ) / 10 := guilleraVAnalytic_rectangle.2.1
  have hylo : (-5 : ℝ) < y := guilleraVAnalytic_rectangle.2.2.1
  have hyhi : y < (-24 : ℝ) / 5 := guilleraVAnalytic_rectangle.2.2.2
  have hr2hi : r ^ 2 < (441 : ℝ) / 100 := by nlinarith
  have hy2lo : (576 : ℝ) / 25 < y ^ 2 := by nlinarith
  have hbracket : 2 * (r ^ 2 - y ^ 2) - u ^ 2 < 0 := by
    nlinarith [sq_nonneg u]
  have hi := congrArg Complex.im h
  norm_num [pow_succ, Complex.mul_im, huim] at hi
  have hfactor : 2 * r * y * (2 * (r ^ 2 - y ^ 2) - u ^ 2) = 0 := by
    dsimp [u, r, y]
    linear_combination hi
  have : 0 < 2 * r * y * (2 * (r ^ 2 - y ^ 2) - u ^ 2) := by
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith : 0 < r))
        (by linarith : y < 0))
      hbracket
  linarith

theorem guilleraLargeFactor_rewrite (u v : ℂ) :
    guilleraLargeFactor u v =
      ((u ^ 8 * v ^ 4 + u ^ 4 * v ^ 8) - 8) ^ 2 + 192 -
        3 * (u ^ 4 * v ^ 4) ^ 3 := by
  unfold guilleraLargeFactor
  ring

theorem fourth_power_norm_product_lt_tenth {u : ℝ} {v : ℂ}
    (hu : u ^ 4 < (3 : ℝ) / 100000) (hv : ‖v‖ < 6) :
    u ^ 4 * ‖v‖ ^ 4 < (1 : ℝ) / 10 := by
  have hv4 : ‖v‖ ^ 4 < (6 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hv (norm_nonneg _) (by norm_num)
  have h1 : u ^ 4 * ‖v‖ ^ 4 ≤
      ((3 : ℝ) / 100000) * ‖v‖ ^ 4 :=
    mul_le_mul_of_nonneg_right hu.le (by positivity)
  have h2 : ((3 : ℝ) / 100000) * ‖v‖ ^ 4 <
      ((3 : ℝ) / 100000) * ((6 : ℝ) ^ 4) :=
    mul_lt_mul_of_pos_left hv4 (by norm_num)
  exact (h1.trans_lt h2).trans (by norm_num)

theorem sub_eight_sq_gt_289 {x : ℝ} (hx : x < -9) :
    (17 : ℝ) ^ 2 < (x - 8) ^ 2 := by
  have hneg : (17 : ℝ) < -(x - 8) := by linarith
  have hp := pow_lt_pow_left₀ hneg (by norm_num)
    (by norm_num : (2 : Nat) ≠ 0)
  nlinarith only [hp]

theorem sq_lt_36_of_abs_lt_six {x : ℝ} (hx : |x| < 6) :
    x ^ 2 < (36 : ℝ) := by
  have hp := pow_lt_pow_left₀ hx (abs_nonneg _)
    (by norm_num : (2 : Nat) ≠ 0)
  rw [sq_abs] at hp
  norm_num at hp ⊢
  exact hp

theorem cube_re_abs_lt_milli {z : ℂ} (hz : ‖z‖ < (1 : ℝ) / 10) :
    |(z ^ 3).re| < (1 : ℝ) / 1000 := by
  have hle := Complex.abs_re_le_norm (z ^ 3)
  have hpow : ‖z ^ 3‖ < ((1 : ℝ) / 10) ^ 3 := by
    rw [norm_pow]
    exact pow_lt_pow_left₀ hz (norm_nonneg _)
      (by norm_num : (3 : Nat) ≠ 0)
  have hnum : ((1 : ℝ) / 10) ^ 3 = (1 : ℝ) / 1000 := by norm_num
  exact hle.trans_lt (hpow.trans_eq hnum)

/- The staged version of this bound is developed in `CM163LargeFactorBounds`.
theorem guilleraAnalytic_large_factor_ne_zero :
    guilleraLargeFactor guilleraUAnalytic guilleraVAnalytic ≠ 0 := by
  let u := guilleraUAnalytic.re
  let r := guilleraVAnalytic.re
  let y := guilleraVAnalytic.im
  let a := r ^ 2 - y ^ 2
  let b := 2 * r * y
  let R := a ^ 2 - b ^ 2
  let I := 2 * a * b
  let S := R ^ 2 - I ^ 2
  let T := 2 * R * I
  let z := guilleraUAnalytic ^ 4 * guilleraVAnalytic ^ 4
  let w := guilleraUAnalytic ^ 8 * guilleraVAnalytic ^ 4 +
    guilleraUAnalytic ^ 4 * guilleraVAnalytic ^ 8
  have huim := guilleraUAnalytic_im
  have hulo : (-71 : ℝ) / 1000 < u := guilleraUAnalytic_sharp_bounds.1
  have huhi : u < (-70 : ℝ) / 1000 := guilleraUAnalytic_sharp_bounds.2
  have hrlo : (2 : ℝ) < r := guilleraVAnalytic_rectangle.1
  have hrhi : r < (21 : ℝ) / 10 := guilleraVAnalytic_rectangle.2.1
  have hylo : (-5 : ℝ) < y := guilleraVAnalytic_rectangle.2.2.1
  have hyhi : y < (-24 : ℝ) / 5 := guilleraVAnalytic_rectangle.2.2.2
  have htlo : (7 : ℝ) / 100 < -u := by linarith
  have hthi : -u < (71 : ℝ) / 1000 := by linarith
  have hu4lo : (1 : ℝ) / 50000 < u ^ 4 := by
    have hpow := pow_lt_pow_left₀ htlo (by norm_num)
      (by norm_num : (4 : Nat) ≠ 0)
    have hnum : (1 : ℝ) / 50000 < ((7 : ℝ) / 100) ^ 4 := by norm_num
    rw [show (-u) ^ 4 = u ^ 4 by ring] at hpow
    exact hnum.trans hpow
  have hu4hi : u ^ 4 < (3 : ℝ) / 100000 := by
    have hpow := pow_lt_pow_left₀ hthi (by linarith : 0 ≤ -u)
      (by norm_num : (4 : Nat) ≠ 0)
    have hnum : ((71 : ℝ) / 1000) ^ 4 < (3 : ℝ) / 100000 := by norm_num
    rw [show (-u) ^ 4 = u ^ 4 by ring] at hpow
    exact hpow.trans hnum
  have hu8hi : u ^ 8 < (1 : ℝ) / 1000000000 := by
    have hsq : (u ^ 4) ^ 2 < ((3 : ℝ) / 100000) ^ 2 :=
      pow_lt_pow_left₀ hu4hi (by positivity)
        (by norm_num : (2 : Nat) ≠ 0)
    rw [show (u ^ 4) ^ 2 = u ^ 8 by ring] at hsq
    exact hsq.trans (by norm_num)
  have hu8nonneg : 0 ≤ u ^ 8 := by positivity
  have hr2lo : (4 : ℝ) < r ^ 2 := by nlinarith
  have hr2hi : r ^ 2 < (441 : ℝ) / 100 := by nlinarith
  have hy2lo : (576 : ℝ) / 25 < y ^ 2 := by nlinarith
  have hy2hi : y ^ 2 < (25 : ℝ) := by nlinarith
  have halo : (-21 : ℝ) < a := by dsimp [a]; linarith
  have hahi : a < (-93 : ℝ) / 5 := by dsimp [a]; linarith
  let t := -y
  have htYlo : (24 : ℝ) / 5 < t := by dsimp [t]; linarith
  have htYhi : t < 5 := by dsimp [t]; linarith
  have htYpos : 0 < t := (by norm_num : (0 : ℝ) < 24 / 5).trans htYlo
  have hrpos : 0 < r := (by norm_num : (0 : ℝ) < 2).trans hrlo
  have hrtlo : (48 : ℝ) / 5 < r * t := by
    have h1 : (2 : ℝ) * ((24 : ℝ) / 5) < 2 * t :=
      mul_lt_mul_of_pos_left htYlo (by norm_num)
    have h2 : 2 * t < r * t := mul_lt_mul_of_pos_right hrlo htYpos
    linarith
  have hrthi : r * t < (21 : ℝ) / 2 := by
    have h1 : r * t < ((21 : ℝ) / 10) * t :=
      mul_lt_mul_of_pos_right hrhi htYpos
    have h2 : ((21 : ℝ) / 10) * t < ((21 : ℝ) / 10) * 5 :=
      mul_lt_mul_of_pos_left htYhi (by norm_num)
    linarith
  have hblo : (-21 : ℝ) < b := by
    dsimp [b, t] at hrthi ⊢
    nlinarith only [hrthi]
  have hbhi : b < (-96 : ℝ) / 5 := by
    dsimp [b, t] at hrtlo ⊢
    nlinarith
  have ha2lo : ((93 : ℝ) / 5) ^ 2 < a ^ 2 := by
    nlinarith only [hahi, sq_nonneg (a + 93 / 5)]
  have ha2hi : a ^ 2 < (441 : ℝ) := by
    nlinarith only [halo, hahi, sq_nonneg (a + 21)]
  have hb2lo : ((96 : ℝ) / 5) ^ 2 < b ^ 2 := by
    nlinarith only [hbhi, sq_nonneg (b + 96 / 5)]
  have hb2hi : b ^ 2 < (441 : ℝ) := by
    nlinarith only [hblo, hbhi, sq_nonneg (b + 21)]
  have hRlo : (-96 : ℝ) < R := by dsimp [R]; nlinarith
  have hRhi : R < (73 : ℝ) := by dsimp [R]; nlinarith
  have hApos : 0 < -a := by linarith
  have hBpos : 0 < -b := by linarith
  have hABlo : ((93 : ℝ) / 5) * ((96 : ℝ) / 5) < (-a) * (-b) := by
    have h1 : ((93 : ℝ) / 5) * ((96 : ℝ) / 5) <
        (-a) * ((96 : ℝ) / 5) :=
      mul_lt_mul_of_pos_right (by linarith : (93 : ℝ) / 5 < -a) (by norm_num)
    have h2 : (-a) * ((96 : ℝ) / 5) < (-a) * (-b) :=
      mul_lt_mul_of_pos_left (by linarith : (96 : ℝ) / 5 < -b) hApos
    exact h1.trans h2
  have hABhi : (-a) * (-b) < (21 : ℝ) * 21 := by
    have h1 : (-a) * (-b) < 21 * (-b) :=
      mul_lt_mul_of_pos_right (by linarith : -a < (21 : ℝ)) hBpos
    have h2 : (21 : ℝ) * (-b) < 21 * 21 :=
      mul_lt_mul_of_pos_left (by linarith : -b < (21 : ℝ)) (by norm_num)
    exact h1.trans h2
  have hIlo : (714 : ℝ) < I := by
    dsimp [I]
    nlinarith
  have hIhi : I < (882 : ℝ) := by
    dsimp [I]
    nlinarith
  have hRabs : |R| < (96 : ℝ) := abs_lt.2 ⟨hRlo, hRhi.trans (by norm_num)⟩
  have hIpos : 0 < I := (by norm_num : (0 : ℝ) < 714).trans hIlo
  have hR2 : R ^ 2 < (96 : ℝ) ^ 2 := by
    have hp := pow_lt_pow_left₀ hRabs (abs_nonneg R)
      (by norm_num : (2 : Nat) ≠ 0)
    simpa only [sq_abs] using hp
  have hI2 : (714 : ℝ) ^ 2 < I ^ 2 :=
    pow_lt_pow_left₀ hIlo (by norm_num) (by norm_num)
  have hS : S < (-500000 : ℝ) := by
    dsimp [S]
    nlinarith only [hR2, hI2]
  have hTabs : |T| < (170000 : ℝ) := by
    have hRI : |R| * |I| < (96 : ℝ) * 882 := by
      have h1 : |R| * |I| < 96 * |I| :=
        mul_lt_mul_of_pos_right hRabs (abs_pos.mpr (ne_of_gt hIpos))
      have h2 : (96 : ℝ) * |I| < 96 * 882 := by
        rw [abs_of_pos hIpos]
        exact mul_lt_mul_of_pos_left hIhi (by norm_num)
      exact h1.trans h2
    dsimp [T]
    rw [abs_mul, abs_mul]
    norm_num
    nlinarith only [hRI]
  have hv4re : (guilleraVAnalytic ^ 4).re = R := by
    dsimp [R, I, a, b, r, y]
    norm_num [pow_succ, Complex.mul_re]
    ring
  have hv4im : (guilleraVAnalytic ^ 4).im = I := by
    dsimp [R, I, a, b, r, y]
    norm_num [pow_succ, Complex.mul_im]
    ring
  have hv8re : (guilleraVAnalytic ^ 8).re = S := by
    rw [show guilleraVAnalytic ^ 8 =
      guilleraVAnalytic ^ 4 * guilleraVAnalytic ^ 4 by ring,
      Complex.mul_re, hv4re, hv4im]
    dsimp [S]
    ring
  have hv8im : (guilleraVAnalytic ^ 8).im = T := by
    rw [show guilleraVAnalytic ^ 8 =
      guilleraVAnalytic ^ 4 * guilleraVAnalytic ^ 4 by ring,
      Complex.mul_im, hv4re, hv4im]
    dsimp [T]
    ring
  have hu_eq : guilleraUAnalytic = (u : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [u] using huim
  have hu4re : (guilleraUAnalytic ^ 4).re = u ^ 4 := by
    rw [hu_eq, ← Complex.ofReal_pow]
    rfl
  have hu4im : (guilleraUAnalytic ^ 4).im = 0 := by
    rw [hu_eq, ← Complex.ofReal_pow]
    rfl
  have hu8re : (guilleraUAnalytic ^ 8).re = u ^ 8 := by
    rw [hu_eq, ← Complex.ofReal_pow]
    rfl
  have hu8im : (guilleraUAnalytic ^ 8).im = 0 := by
    rw [hu_eq, ← Complex.ofReal_pow]
    rfl
  have hwre : w.re = u ^ 8 * R + u ^ 4 * S := by
    dsimp only [w]
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re,
      hu8re, hu8im, hu4re, hu4im, hv4re, hv4im, hv8re, hv8im]
    ring
  have hwim : w.im = u ^ 8 * I + u ^ 4 * T := by
    dsimp only [w]
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im,
      hu8re, hu8im, hu4re, hu4im, hv4re, hv4im, hv8re, hv8im]
    ring
  have hu8R : u ^ 8 * R < 1 := by
    have habs : |u ^ 8 * R| < (1 : ℝ) / 10000000 := by
      rw [abs_mul, abs_of_nonneg hu8nonneg]
      have hp : u ^ 8 * |R| < ((1 : ℝ) / 1000000000) * 96 := by
        have h1 : u ^ 8 * |R| ≤ ((1 : ℝ) / 1000000000) * |R| :=
          mul_le_mul_of_nonneg_right hu8hi.le (abs_nonneg R)
        have h2 : ((1 : ℝ) / 1000000000) * |R| <
            ((1 : ℝ) / 1000000000) * 96 :=
          mul_lt_mul_of_pos_left hRabs (by norm_num)
        exact h1.trans_lt h2
      exact hp.trans (by norm_num)
    exact (le_abs_self _).trans_lt habs |>.trans (by norm_num)
  have hu4S : u ^ 4 * S < (-10 : ℝ) := by
    have hu4pos : 0 < u ^ 4 := by positivity
    have h1 : u ^ 4 * S < u ^ 4 * (-500000) :=
      mul_lt_mul_of_pos_left hS hu4pos
    have h2 : u ^ 4 * (-500000) < ((1 : ℝ) / 50000) * (-500000) :=
      mul_lt_mul_of_neg_right hu4lo (by norm_num)
    have := h1.trans h2
    norm_num at this ⊢
    exact this
  have hwrelt : w.re < (-9 : ℝ) := by rw [hwre]; linarith
  have hu8Iabs : |u ^ 8 * I| < (1 : ℝ) / 1000 := by
    rw [abs_mul, abs_of_nonneg hu8nonneg, abs_of_pos hIpos]
    have h1 : u ^ 8 * I < ((1 : ℝ) / 1000000000) * I :=
      mul_lt_mul_of_pos_right hu8hi hIpos
    have h2 : ((1 : ℝ) / 1000000000) * I <
        ((1 : ℝ) / 1000000000) * 882 :=
      mul_lt_mul_of_pos_left hIhi (by norm_num)
    exact (h1.trans h2).trans (by norm_num)
  have hu4Tabs : |u ^ 4 * T| < (51 : ℝ) / 10 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 4)]
    have h1 : u ^ 4 * |T| ≤ ((3 : ℝ) / 100000) * |T| :=
      mul_le_mul_of_nonneg_right hu4hi.le (abs_nonneg T)
    have h2 : ((3 : ℝ) / 100000) * |T| <
        ((3 : ℝ) / 100000) * 170000 :=
      mul_lt_mul_of_pos_left hTabs (by norm_num)
    exact (h1.trans_lt h2).trans_eq (by norm_num)
  have hwimabs : |w.im| < (6 : ℝ) := by
    rw [hwim]
    calc
      |u ^ 8 * I + u ^ 4 * T| ≤ |u ^ 8 * I| + |u ^ 4 * T| := abs_add_le _ _
      _ < (1 : ℝ) / 1000 + (51 : ℝ) / 10 :=
        add_lt_add hu8Iabs hu4Tabs
      _ < 6 := by norm_num
  have hvnorm : ‖guilleraVAnalytic‖ < (6 : ℝ) := by
    have hsquare := Complex.sq_norm guilleraVAnalytic
    rw [Complex.normSq_apply] at hsquare
    have hrsum : r ^ 2 + y ^ 2 < (36 : ℝ) := by
      dsimp [r, y] at hr2hi hy2hi ⊢
      linarith
    have hn := norm_nonneg guilleraVAnalytic
    dsimp [r, y] at hrsum
    nlinarith only [hsquare, hrsum, hn]
  have hzNorm : ‖z‖ < (1 : ℝ) / 10 := by
    dsimp only [z]
    rw [norm_mul, norm_pow, norm_pow]
    have huNorm : ‖guilleraUAnalytic‖ ^ 4 = u ^ 4 := by
      rw [show ‖guilleraUAnalytic‖ = -u by
        have hreal := Complex.abs_re_eq_norm.mpr huim
        rw [abs_of_neg (by linarith : u < 0)] at hreal
        exact hreal.symm]
      ring
    rw [huNorm]
    exact fourth_power_norm_product_lt_tenth hu4hi hvnorm
  intro hlarge
  have hre := congrArg Complex.re hlarge
  rw [guilleraLargeFactor_rewrite] at hre
  change ((w - 8) ^ 2 + 192 - 3 * z ^ 3).re = 0 at hre
  norm_num [pow_two, Complex.mul_re] at hre
  have hwsq : (17 : ℝ) ^ 2 < (w.re - 8) ^ 2 :=
    sub_eight_sq_gt_289 hwrelt
  have hwimsq : w.im ^ 2 < (36 : ℝ) := sq_lt_36_of_abs_lt_six hwimabs
  have hzre : |(z ^ 3).re| < (1 : ℝ) / 1000 := cube_re_abs_lt_milli hzNorm
  nlinarith only [hre, hwsq, hwimsq, (abs_lt.mp hzre).1,
    (abs_lt.mp hzre).2]
-/

end CM163Certificate
