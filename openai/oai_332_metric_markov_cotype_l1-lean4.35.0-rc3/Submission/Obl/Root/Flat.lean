import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Root

open Finset

noncomputable def cubic (r : ℝ) : ℝ := 3 * r ^ 2 - 2 * r ^ 3

lemma cubic_zero : cubic 0 = 0 := by norm_num [cubic]
lemma cubic_one : cubic 1 = 1 := by norm_num [cubic]
lemma cubic_compl (r : ℝ) : cubic (1-r) = 1-cubic r := by unfold cubic; ring

lemma cubic_increment_zero {u v : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) :
    |cubic v - cubic u| ≤ 6 * |u| * |v-u| + 3 * (v-u)^2 := by
  let c := 3 * (u+v) - 2 * (u^2 + u*v + v^2)
  have hc : 0 ≤ c := by
    dsimp [c]
    have : u*v ≤ (u+v)/2 := by
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hv.2),
        mul_nonneg hv.1 (sub_nonneg.mpr hu.2)]
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2),
      mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  have hc' : c ≤ 3*(u+v) := by
    dsimp [c]
    nlinarith [sq_nonneg u, sq_nonneg v, mul_nonneg hu.1 hv.1]
  have heq : cubic v - cubic u = (v-u)*c := by dsimp [cubic, c]; ring
  rw [heq, abs_mul, abs_of_nonneg hc, abs_of_nonneg hu.1]
  have hvu : v ≤ u + |v-u| := by linarith [le_abs_self (v-u)]
  have ha := abs_nonneg (v-u)
  have hmul := mul_le_mul_of_nonneg_left hc' ha
  have hmul' := mul_le_mul_of_nonneg_left hvu (by positivity : 0 ≤ 3*|v-u|)
  nlinarith [sq_abs (v-u)]

lemma cubic_increment {u v e : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hv : v ∈ Set.Icc 0 1) (he : e = 0 ∨ e = 1) :
    |cubic v - cubic u| ≤ 6 * |u-e| * |v-u| + 3 * (v-u)^2 := by
  rcases he with rfl | rfl
  · simpa using cubic_increment_zero hu hv
  · have h := cubic_increment_zero (u := 1-u) (v := 1-v)
      (by constructor <;> linarith [hu.1, hu.2])
      (by constructor <;> linarith [hv.1, hv.2])
    rw [cubic_compl, cubic_compl] at h
    have h1 : (1-v)-(1-u) = -(v-u) := by ring
    have h2 : (1-cubic v)-(1-cubic u) = -(cubic v-cubic u) := by ring
    have h3 : 1-u = -(u-1) := by ring
    rw [h1, h2, h3, abs_neg, abs_neg, abs_neg, neg_sq] at h
    exact h

variable {B : Type*} [Fintype B]

noncomputable def wnorm (w : B → ℝ) (u : B → ℝ) : ℝ := ∑ b, w b * |u b|
noncomputable def quadratic (w : B → ℝ) (u : B → ℝ) : ℝ := ∑ b, w b * u b ^ 2
noncomputable def pairing (w : B → ℝ) (u v : B → ℝ) : ℝ := ∑ b, w b * u b * v b
noncomputable def potential (w : B → ℝ) (e u : B → ℝ) : ℝ := quadratic w (u-e) ^ 2

lemma quadratic_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (u : B → ℝ) :
    0 ≤ quadratic w u := sum_nonneg fun b _ => mul_nonneg (hw b) (sq_nonneg _)

lemma wnorm_nonneg {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (u : B → ℝ) :
    0 ≤ wnorm w u := sum_nonneg fun b _ => mul_nonneg (hw b) (abs_nonneg _)

lemma weighted_cauchy {w : B → ℝ} (hw : ∀ b, 0 ≤ w b) (u v : B → ℝ) :
    pairing w u v ^ 2 ≤ quadratic w u * quadratic w v := by
  unfold pairing quadratic
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun b _ => mul_nonneg (hw b) (sq_nonneg (u b)))
    (fun b _ => mul_nonneg (hw b) (sq_nonneg (v b)))
    (fun b _ => le_of_eq (by ring))

lemma quadratic_add (w : B → ℝ) (u v : B → ℝ) :
    quadratic w (u+v) = quadratic w u + 2*pairing w u v + quadratic w v := by
  simp only [quadratic, pairing, Pi.add_apply, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  ring

/-- Lemma 3.1 of the supplied paper, in weighted coordinate form. -/
lemma flat_estimate {w : B → ℝ} (hw : ∀ b, 0 ≤ w b)
    (u v e : B → ℝ) (hu : ∀ b, u b ∈ Set.Icc 0 1)
    (hv : ∀ b, v b ∈ Set.Icc 0 1) (he : ∀ b, e b = 0 ∨ e b = 1) :
    wnorm w (fun b => cubic (v b)-cubic (u b)) ^ 2 ≤
      108 * (potential w e v - potential w e u -
        4 * quadratic w (u-e) * pairing w (u-e) (v-u)) := by
  let a := u-e
  let d := v-u
  let A := quadratic w a
  let D := quadratic w d
  let I := pairing w a d
  let S := pairing w (fun b => |a b|) (fun b => |d b|)
  let L := wnorm w (fun b => cubic (v b)-cubic (u b))
  let R := 2*A*D + (2*I+D)^2
  have hA : 0 ≤ A := quadratic_nonneg hw _
  have hD : 0 ≤ D := quadratic_nonneg hw _
  have hS : 0 ≤ S := sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hw b) (abs_nonneg _)) (abs_nonneg _)
  have hL : 0 ≤ L := wnorm_nonneg hw _
  have hI : I^2 ≤ A*D := weighted_cauchy hw a d
  have hS2 : S^2 ≤ A*D := by
    have h := weighted_cauchy hw (fun b => |a b|) (fun b => |d b|)
    simpa only [S, A, D, quadratic, sq_abs] using h
  have hinc : L ≤ 6*S+3*D := by
    calc
      L ≤ ∑ b, w b * (6 * |a b| * |d b| + 3 * (d b)^2) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (cubic_increment (hu b) (hv b) (he b)) (hw b)
      _ = 6*S+3*D := by
        dsimp [S, D, quadratic, pairing]
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro b _
        ring
  have hL2 : L^2 ≤ 72*A*D+18*D^2 := by
    have hh : L^2 ≤ (6*S+3*D)^2 := pow_le_pow_left₀ hL hinc 2
    nlinarith [sq_nonneg (6*S-3*D)]
  have hD2 : D^2 ≤ 4*R := by
    dsimp [R]
    nlinarith [sq_nonneg (2*I+D), sq_nonneg (2*I+2*D)]
  have hR : 2*A*D ≤ R := by dsimp [R]; nlinarith [sq_nonneg (2*I+D)]
  have hpot : potential w e v - potential w e u -
      4*quadratic w (u-e)*pairing w (u-e) (v-u) = R := by
    have heq : v-e = a+d := by dsimp [a, d]; abel
    rw [potential, potential, heq, quadratic_add]
    change (A+2*I+D)^2 - A^2 - 4*A*I = R
    dsimp [R]
    ring
  rw [hpot]
  change L^2 ≤ 108*R
  nlinarith

end Submission.Obl.Root
