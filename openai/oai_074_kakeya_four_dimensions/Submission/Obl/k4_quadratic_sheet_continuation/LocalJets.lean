import Submission.Obl.k4_quadratic_sheet_continuation.LocalNorm
import Submission.Obl.k4_quadratic_sheet_continuation.TaylorControl
import Submission.Obl.k4_quadratic_sheet_continuation.CauchyEstimates

/-!
# Local polynomial norm and finite-jet comparison

The relation degree is a parameter, and no coefficient lower bound is used.
-/

namespace Submission.Obl.k4_quadratic_sheet_continuation

open Set Metric Filter
open scoped Topology ContDiff

/-- Local algebraic norm bounds and finite Fréchet jets compare with a fixed
power loss at scale `1/A`. -/
theorem local_algebraic_norm_jet_comparison (n D s : ℕ) :
    ∃ q : ℕ, ∃ L : ℝ, s ≤ q ∧ 0 < L ∧
      ∀ (A : ℝ), 2 ≤ A →
        ∀ (a : EuclideanSpace ℂ (Fin n))
          (P : MvPolynomial (Fin (n + 1)) ℂ)
          (f : EuclideanSpace ℂ (Fin n) → ℂ),
          P ≠ 0 → P.totalDegree ≤ D →
          ContDiffOn ℂ ∞ f (ball a A⁻¹) →
          (∀ z ∈ ball a A⁻¹,
            MvPolynomial.eval (Fin.snoc (fun j => z j) (f z)) P = 0) →
          ∀ V : ℝ, 0 ≤ V →
            ((∀ z ∈ closedBall a ((8 * A)⁻¹), ‖f z‖ ≤ V) →
              ∀ j : ℕ, j ≤ q → ‖iteratedFDeriv ℂ j f a‖ ≤ A ^ L * V) ∧
            ((∀ j : ℕ, j ≤ q → ‖iteratedFDeriv ℂ j f a‖ ≤ V) →
              ∀ z ∈ closedBall a ((8 * A)⁻¹), ‖f z‖ ≤ A ^ L * V) := by
  classical
  obtain ⟨B, hB, hdoubling⟩ := exists_local_sheet_doubling n D
  obtain ⟨q, C, hsq, hC, hjets⟩ := finite_jet_control_of_local_norm_comparison B hB s
  choose c hc hcauchy using fun i : Fin (q + 1) => exists_iteratedFDeriv_ball_bound (i : ℕ)
  let T := ∑ i : Fin (q + 1), c i * (8 : ℝ) ^ (i : ℕ)
  let K := max 1 (C + T)
  have hT : 0 ≤ T := by
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hc i).le (by positivity))
  have hCK : C ≤ K := by
    exact (le_add_of_nonneg_right hT).trans (le_max_right _ _)
  have hciK (i : Fin (q + 1)) : c i * (8 : ℝ) ^ (i : ℕ) ≤ K := by
    have hi := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (q + 1) => c j * (8 : ℝ) ^ (j : ℕ))
      (fun j _ => mul_nonneg (hc j).le (by positivity)) (Finset.mem_univ i)
    have hsum : c i * (8 : ℝ) ^ (i : ℕ) ≤ T := hi
    exact hsum.trans ((le_add_of_nonneg_left hC.le).trans (le_max_right _ _))
  obtain ⟨t, ht, ht'⟩ := exists_nat_pow_near (le_max_left 1 (C + T))
    (by norm_num : (1 : ℝ) < 2)
  let L : ℕ := q + (t + 1)
  refine ⟨q, (L : ℝ), hsq, by dsimp [L]; positivity, ?_⟩
  intro A hA a P f hP hdeg hf hroot V hV
  have hApos : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  let r := (8 * A)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hrhalf : r ≤ (1 : ℝ) / 2 := by
    have hprod : (8 * A) * r = 1 := by
      dsimp [r]
      rw [mul_inv_cancel₀ (by positivity : 8 * A ≠ 0)]
    nlinarith [mul_le_mul_of_nonneg_right hA hr.le]
  have h8r : 8 * r = A⁻¹ := by dsimp [r]; field_simp
  have hf8 : ContDiffOn ℂ ∞ f (ball a (8 * r)) := by rwa [h8r]
  have hroot8 : ∀ z ∈ ball a (8 * r),
      MvPolynomial.eval (Fin.snoc (fun j => z j) (f z)) P = 0 := by rwa [h8r]
  have hKpow : K ≤ A ^ (t + 1) :=
    ht'.le.trans (pow_le_pow_left₀ (by norm_num) hA _)
  have hKL : K ≤ A ^ L := hKpow.trans
    (pow_le_pow_right₀ hA1 (by dsimp [L]; omega))
  rw [Real.rpow_natCast]
  constructor
  · intro hnorm j hj
    let i : Fin (q + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hf2 : ContDiffOn ℂ ∞ f (ball a (2 * r)) :=
      hf8.mono (ball_subset_ball (by linarith))
    have hnorm' : ∀ z ∈ ball a r, ‖f z‖ ≤ V :=
      fun z hz => hnorm z (ball_subset_closedBall hz)
    have hder := hcauchy i f a r V hr hV hf2 hnorm'
    have hscale : c i * V / r ^ j = (c i * 8 ^ j) * A ^ j * V := by
      simp [r, div_eq_mul_inv, inv_pow, mul_pow]
      ring
    change ‖iteratedFDeriv ℂ j f a‖ ≤ _ at hder
    rw [hscale] at hder
    calc
      ‖iteratedFDeriv ℂ j f a‖ ≤ (c i * 8 ^ j) * A ^ j * V := hder
      _ ≤ K * A ^ q * V := by
        gcongr
        exact hciK i
      _ ≤ A ^ (t + 1) * A ^ q * V := by gcongr
      _ = A ^ L * V := by dsimp [L]; rw [pow_add]; ring
  · intro hjet z hz
    have hlocal := hjets f a r V hr hrhalf hV hf8
      (fun M hM hnorm => hdoubling P f a r hr hP hdeg
        (hf8.differentiableOn (by simp)) hroot8 M hM hnorm) hjet z hz
    exact hlocal.trans (mul_le_mul_of_nonneg_right (hCK.trans hKL) hV)

end Submission.Obl.k4_quadratic_sheet_continuation
