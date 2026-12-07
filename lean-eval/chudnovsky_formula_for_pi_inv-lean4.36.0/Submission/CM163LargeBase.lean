import Submission.CM163CrossFactor

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

def largeU : ℝ := guilleraUAnalytic.re
def largeR : ℝ := guilleraVAnalytic.re
def largeY : ℝ := guilleraVAnalytic.im
def largeA : ℝ := largeR ^ 2 - largeY ^ 2
def largeB : ℝ := 2 * largeR * largeY
def largeR4 : ℝ := largeA ^ 2 - largeB ^ 2
def largeI4 : ℝ := 2 * largeA * largeB
def largeR8 : ℝ := largeR4 ^ 2 - largeI4 ^ 2
def largeI8 : ℝ := 2 * largeR4 * largeI4

def largeZ : ℂ := guilleraUAnalytic ^ 4 * guilleraVAnalytic ^ 4
def largeW : ℂ := guilleraUAnalytic ^ 8 * guilleraVAnalytic ^ 4 +
  guilleraUAnalytic ^ 4 * guilleraVAnalytic ^ 8

theorem largeU_bounds :
    (-71 : ℝ) / 1000 < largeU ∧ largeU < (-70 : ℝ) / 1000 :=
  guilleraUAnalytic_sharp_bounds

theorem largeU_fourth_lower : (1 : ℝ) / 50000 < largeU ^ 4 := by
  have ht : (7 : ℝ) / 100 < -largeU := by linarith [largeU_bounds.2]
  have hp := pow_lt_pow_left₀ ht (by norm_num)
    (by norm_num : (4 : Nat) ≠ 0)
  rw [show (-largeU) ^ 4 = largeU ^ 4 by ring] at hp
  exact (by norm_num : (1 : ℝ) / 50000 < ((7 : ℝ) / 100) ^ 4).trans hp

theorem largeU_fourth_upper : largeU ^ 4 < (3 : ℝ) / 100000 := by
  have ht : -largeU < (71 : ℝ) / 1000 := by linarith [largeU_bounds.1]
  have hp := pow_lt_pow_left₀ ht (by linarith [largeU_bounds.2] : 0 ≤ -largeU)
    (by norm_num : (4 : Nat) ≠ 0)
  rw [show (-largeU) ^ 4 = largeU ^ 4 by ring] at hp
  exact hp.trans (by norm_num)

theorem largeU_eighth_upper : largeU ^ 8 < (1 : ℝ) / 1000000000 := by
  have hp : (largeU ^ 4) ^ 2 < ((3 : ℝ) / 100000) ^ 2 :=
    pow_lt_pow_left₀ largeU_fourth_upper (by positivity)
      (by norm_num : (2 : Nat) ≠ 0)
  rw [show (largeU ^ 4) ^ 2 = largeU ^ 8 by ring] at hp
  exact hp.trans (by norm_num)

theorem largeA_bounds :
    (-21 : ℝ) < largeA ∧ largeA < (-93 : ℝ) / 5 := by
  have hrlo : (2 : ℝ) < largeR := guilleraVAnalytic_rectangle.1
  have hrhi : largeR < (21 : ℝ) / 10 := guilleraVAnalytic_rectangle.2.1
  have hylo : (-5 : ℝ) < largeY := guilleraVAnalytic_rectangle.2.2.1
  have hyhi : largeY < (-24 : ℝ) / 5 := guilleraVAnalytic_rectangle.2.2.2
  have hr2lo : (4 : ℝ) < largeR ^ 2 := by nlinarith
  have hr2hi : largeR ^ 2 < (441 : ℝ) / 100 := by nlinarith
  have hy2lo : (576 : ℝ) / 25 < largeY ^ 2 := by nlinarith
  have hy2hi : largeY ^ 2 < (25 : ℝ) := by nlinarith
  dsimp only [largeA]
  constructor <;> linarith

theorem largeB_bounds :
    (-21 : ℝ) < largeB ∧ largeB < (-96 : ℝ) / 5 := by
  let t := -largeY
  have hrlo : (2 : ℝ) < largeR := guilleraVAnalytic_rectangle.1
  have hrhi : largeR < (21 : ℝ) / 10 := guilleraVAnalytic_rectangle.2.1
  have htlo : (24 : ℝ) / 5 < t := by
    dsimp [t, largeY]
    linarith [guilleraVAnalytic_rectangle.2.2.2]
  have hthi : t < 5 := by
    dsimp [t, largeY]
    linarith [guilleraVAnalytic_rectangle.2.2.1]
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 24 / 5).trans htlo
  have hrtlo : (48 : ℝ) / 5 < largeR * t := by
    have h1 : (2 : ℝ) * ((24 : ℝ) / 5) < 2 * t :=
      mul_lt_mul_of_pos_left htlo (by norm_num)
    have h2 : 2 * t < largeR * t := mul_lt_mul_of_pos_right hrlo htpos
    linarith
  have hrthi : largeR * t < (21 : ℝ) / 2 := by
    have h1 : largeR * t < ((21 : ℝ) / 10) * t :=
      mul_lt_mul_of_pos_right hrhi htpos
    have h2 : ((21 : ℝ) / 10) * t < ((21 : ℝ) / 10) * 5 :=
      mul_lt_mul_of_pos_left hthi (by norm_num)
    linarith
  dsimp [largeB, t] at ⊢
  constructor <;> nlinarith

theorem largeR4_bounds :
    (-96 : ℝ) < largeR4 ∧ largeR4 < (73 : ℝ) := by
  have ha2lo : ((93 : ℝ) / 5) ^ 2 < largeA ^ 2 := by
    nlinarith only [largeA_bounds.2, sq_nonneg (largeA + 93 / 5)]
  have ha2hi : largeA ^ 2 < (441 : ℝ) := by
    nlinarith only [largeA_bounds.1, largeA_bounds.2, sq_nonneg (largeA + 21)]
  have hb2lo : ((96 : ℝ) / 5) ^ 2 < largeB ^ 2 := by
    nlinarith only [largeB_bounds.2, sq_nonneg (largeB + 96 / 5)]
  have hb2hi : largeB ^ 2 < (441 : ℝ) := by
    nlinarith only [largeB_bounds.1, largeB_bounds.2, sq_nonneg (largeB + 21)]
  dsimp only [largeR4]
  constructor <;> nlinarith

theorem largeI4_bounds :
    (714 : ℝ) < largeI4 ∧ largeI4 < (882 : ℝ) := by
  have hApos : 0 < -largeA := by linarith [largeA_bounds.2]
  have hBpos : 0 < -largeB := by linarith [largeB_bounds.2]
  have hlo : ((93 : ℝ) / 5) * ((96 : ℝ) / 5) <
      (-largeA) * (-largeB) := by
    have h1 : ((93 : ℝ) / 5) * ((96 : ℝ) / 5) <
        (-largeA) * ((96 : ℝ) / 5) :=
      mul_lt_mul_of_pos_right (by linarith [largeA_bounds.2]) (by norm_num)
    have h2 : (-largeA) * ((96 : ℝ) / 5) < (-largeA) * (-largeB) :=
      mul_lt_mul_of_pos_left (by linarith [largeB_bounds.2]) hApos
    exact h1.trans h2
  have hhi : (-largeA) * (-largeB) < (21 : ℝ) * 21 := by
    have h1 : (-largeA) * (-largeB) < 21 * (-largeB) :=
      mul_lt_mul_of_pos_right (by linarith [largeA_bounds.1]) hBpos
    have h2 : (21 : ℝ) * (-largeB) < 21 * 21 :=
      mul_lt_mul_of_pos_left (by linarith [largeB_bounds.1]) (by norm_num)
    exact h1.trans h2
  dsimp only [largeI4]
  constructor <;> nlinarith

theorem largeR8_upper : largeR8 < (-500000 : ℝ) := by
  have hRabs : |largeR4| < (96 : ℝ) :=
    abs_lt.2 ⟨largeR4_bounds.1, largeR4_bounds.2.trans (by norm_num)⟩
  have hR2 : largeR4 ^ 2 < (96 : ℝ) ^ 2 := by
    have hp := pow_lt_pow_left₀ hRabs (abs_nonneg largeR4)
      (by norm_num : (2 : Nat) ≠ 0)
    simpa only [sq_abs] using hp
  have hI2 : (714 : ℝ) ^ 2 < largeI4 ^ 2 :=
    pow_lt_pow_left₀ largeI4_bounds.1 (by norm_num) (by norm_num)
  dsimp only [largeR8]
  nlinarith only [hR2, hI2]

theorem largeI8_abs_upper : |largeI8| < (170000 : ℝ) := by
  have hRabs : |largeR4| < (96 : ℝ) :=
    abs_lt.2 ⟨largeR4_bounds.1, largeR4_bounds.2.trans (by norm_num)⟩
  have hIpos : 0 < largeI4 := (by norm_num : (0 : ℝ) < 714).trans largeI4_bounds.1
  have hRI : |largeR4| * |largeI4| < (96 : ℝ) * 882 := by
    have h1 : |largeR4| * |largeI4| < 96 * |largeI4| :=
      mul_lt_mul_of_pos_right hRabs (abs_pos.mpr (ne_of_gt hIpos))
    have h2 : (96 : ℝ) * |largeI4| < 96 * 882 := by
      rw [abs_of_pos hIpos]
      exact mul_lt_mul_of_pos_left largeI4_bounds.2 (by norm_num)
    exact h1.trans h2
  dsimp only [largeI8]
  rw [abs_mul, abs_mul]
  norm_num
  nlinarith only [hRI]

end CM163Certificate
