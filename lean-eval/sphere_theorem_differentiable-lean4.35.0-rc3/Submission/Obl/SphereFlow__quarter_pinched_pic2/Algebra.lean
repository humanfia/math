import Mathlib

/-!
The algebraic Berger estimate and the strict PIC2 inequality. Our convention is
`R u v w z = ⟨curv u v w, z⟩`, so sectional curvature is `R u v v u`.
Eight planes spanned by sums and differences of an orthonormal four-frame recover
24 times the mixed component. Their sectional numerators lie between 4 and 16.
-/
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__quarter_pinched_pic2

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
local instance : AddCommGroup (V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup
local instance : AddCommGroup (V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) := LinearMap.addCommGroup

variable (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
  (hfirst : ∀ u v w z, R u v w z = -R v u w z)
  (hlast : ∀ u v w z, R u v w z = -R u v z w)
  (hcyc : ∀ u v w z, R u v w z + R v w u z + R w u v z = 0)

include hfirst hlast hcyc

lemma pair_exchange (u v w z : V) : R u v w z = R w z u v := by
  have h1 := hcyc u v w z
  have h2 := hcyc u v z w
  have h3 := hcyc u w z v
  have h4 := hcyc v w z u
  have hf1 := hfirst w u v z
  have hf2 := hfirst z u v w
  have hf3 := hfirst z u w v
  have hf4 := hfirst z v w u
  have hl1 := hlast u v z w
  have hl2 := hlast v w z u
  have hl3 := hlast w z v u
  have hl4 := hlast u w z v
  have hl5 := hlast u z v w
  have hl6 := hlast v z w u
  linarith

lemma polarization (u v w z : V) :
    R (u + z) (v + w) (v + w) (u + z) +
    R (u - z) (v - w) (v - w) (u - z) -
    R (u + z) (v - w) (v - w) (u + z) -
    R (u - z) (v + w) (v + w) (u - z) =
      8 * (R u v w z + R u w v z) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  have h1 := pair_exchange R hfirst hlast hcyc z w v u
  have h2 := pair_exchange R hfirst hlast hcyc z v w u
  have h3 := hfirst v u z w
  have h4 := hfirst w u z v
  have h5 := hlast u v z w
  have h6 := hlast u w z v
  linarith

lemma berger_identity (u v w z : V) :
    R (u + z) (v + w) (v + w) (u + z) +
    R (u - z) (v - w) (v - w) (u - z) -
    R (u + z) (v - w) (v - w) (u + z) -
    R (u - z) (v + w) (v + w) (u - z) -
    (R (u + w) (v + z) (v + z) (u + w) +
    R (u - w) (v - z) (v - z) (u - w) -
    R (u + w) (v - z) (v - z) (u + w) -
    R (u - w) (v + z) (v + z) (u - w)) = 24 * R u v w z := by
  rw [polarization R hfirst hlast hcyc, polarization R hfirst hlast hcyc]
  have h1 := hcyc u v w z
  have h2 := hfirst w u v z
  have h3 := hlast u v z w
  have h4 := pair_exchange R hfirst hlast hcyc v w u z
  linarith


omit hfirst hlast hcyc in
lemma sectional_bound_of_norm_two (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpinch : ∀ u v, q u u = 1 → q v v = 1 → q u v = 0 →
      1 < R u v v u ∧ R u v v u ≤ 4)
    (u v : V) (hu : q u u = 2) (hv : q v v = 2) (huv : q u v = 0) :
    4 ≤ R u v v u ∧ R u v v u ≤ 16 := by
  let t : ℝ := Real.sqrt (1 / 2)
  have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ht4 : t ^ 4 = 1 / 4 := by nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
  have hqu : q (t • u) (t • u) = 1 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu]
    nlinarith
  have hqv : q (t • v) (t • v) = 1 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hv]
    nlinarith
  have hquv : q (t • u) (t • v) = 0 := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, huv, mul_zero]
  have hp := hpinch (t • u) (t • v) hqu hqv hquv
  have hs : R (t • u) (t • v) (t • v) (t • u) = (1 / 4) * R u v v u := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    calc
      _ = t ^ 4 * R u v v u := by ring
      _ = _ := by rw [ht4]
  rw [hs] at hp
  constructor <;> linarith

lemma berger_bound (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hpinch : ∀ u v, q u u = 1 → q v v = 1 → q u v = 0 →
      1 < R u v v u ∧ R u v v u ≤ 4)
    (X : Fin 4 → V) (hframe : ∀ i j, q (X i) (X j) = if i = j then 1 else 0) :
    |R (X 0) (X 1) (X 3) (X 2)| ≤ 2 := by
  have h1 : 4 ≤ R (X 0 + X 2) (X 1 + X 3) (X 1 + X 3) (X 0 + X 2) ∧ R (X 0 + X 2) (X 1 + X 3) (X 1 + X 3) (X 0 + X 2) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h2 : 4 ≤ R (X 0 - X 2) (X 1 - X 3) (X 1 - X 3) (X 0 - X 2) ∧ R (X 0 - X 2) (X 1 - X 3) (X 1 - X 3) (X 0 - X 2) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h3 : 4 ≤ R (X 0 + X 2) (X 1 - X 3) (X 1 - X 3) (X 0 + X 2) ∧ R (X 0 + X 2) (X 1 - X 3) (X 1 - X 3) (X 0 + X 2) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h4 : 4 ≤ R (X 0 - X 2) (X 1 + X 3) (X 1 + X 3) (X 0 - X 2) ∧ R (X 0 - X 2) (X 1 + X 3) (X 1 + X 3) (X 0 - X 2) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h5 : 4 ≤ R (X 0 + X 3) (X 1 + X 2) (X 1 + X 2) (X 0 + X 3) ∧ R (X 0 + X 3) (X 1 + X 2) (X 1 + X 2) (X 0 + X 3) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h6 : 4 ≤ R (X 0 - X 3) (X 1 - X 2) (X 1 - X 2) (X 0 - X 3) ∧ R (X 0 - X 3) (X 1 - X 2) (X 1 - X 2) (X 0 - X 3) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h7 : 4 ≤ R (X 0 + X 3) (X 1 - X 2) (X 1 - X 2) (X 0 + X 3) ∧ R (X 0 + X 3) (X 1 - X 2) (X 1 - X 2) (X 0 + X 3) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have h8 : 4 ≤ R (X 0 - X 3) (X 1 + X 2) (X 1 + X 2) (X 0 - X 3) ∧ R (X 0 - X 3) (X 1 + X 2) (X 1 + X 2) (X 0 - X 3) ≤ 16 := by
    apply sectional_bound_of_norm_two R q hpinch
    all_goals norm_num [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hframe]
  have hid := berger_identity R hfirst hlast hcyc (X 0) (X 1) (X 3) (X 2)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
    h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

end Algebra

/-- The scalar PIC2 estimate, valid for arbitrary real parameters. -/
lemma pic2_polynomial (k02 k03 k12 k13 r a b : ℝ)
    (h02 : 1 < k02) (h03 : 1 < k03) (h12 : 1 < k12) (h13 : 1 < k13)
    (hr : |r| ≤ 2) :
    0 < k02 + a ^ 2 * k03 + b ^ 2 * k12 + a ^ 2 * b ^ 2 * k13 - 2 * a * b * r := by
  have h03' : 0 ≤ a ^ 2 * (k03 - 1) := mul_nonneg (sq_nonneg a) (by linarith)
  have h12' : 0 ≤ b ^ 2 * (k12 - 1) := mul_nonneg (sq_nonneg b) (by linarith)
  have h13' : 0 ≤ a ^ 2 * b ^ 2 * (k13 - 1) :=
    mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg b)) (by linarith)
  have habs : 2 * a * b * r ≤ 4 * |a * b| := by
    have hmul := mul_le_mul_of_nonneg_left hr (abs_nonneg (a * b))
    have hle := le_abs_self (a * b * r)
    rw [abs_mul] at hle
    nlinarith
  have hbase : 4 * |a * b| ≤ 1 + a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2 := by
    rcases le_total 0 (a * b) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [sq_nonneg (a - b), sq_nonneg (a * b - 1)]
    · rw [abs_of_nonpos h]
      nlinarith [sq_nonneg (a + b), sq_nonneg (a * b + 1)]
  nlinarith

end Submission.Obl.SphereFlow__quarter_pinched_pic2
