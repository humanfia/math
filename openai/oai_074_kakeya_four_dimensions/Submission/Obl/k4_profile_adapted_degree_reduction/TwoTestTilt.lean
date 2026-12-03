import Submission.Lib.K4CubicTests.PolynomialTaylor
import Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets

/-!
# Two quadratic tests along one segment: the tilt strip (x1100, C Step 2a)

A line on which two degree-two tests `T` and `R` (in the four variables `(t, y₁, y₂, x₃)`) both stay
small for a time `h` has its visible velocity in a strip determined by the two tests at its
starting point: the hidden velocity cancels between them.

* `quadratic_coeffs_le`: a quadratic bounded by `ε` at `0, h/2, h` has linear coefficient at most
  `8ε/h` and quadratic coefficient at most `8ε/h²`.
* `eval_line_of_totalDegree_le_two`: a degree-two polynomial along a line is exactly its quadratic
  Taylor polynomial (`K4CubicTests.polynomialDirectionalDerivative`).
* `directional_le_of_line_bound`: hence `|D_d F(c)| ≤ 8ε/h` and `|D_d² F(c)| ≤ 16ε/h²`.
* `tilt_strip_of_two_tests`: with hidden derivatives `|∂₃T(c)| ≥ mT`, `|∂₃R(c)| ≥ mR` and direction
  `d = (1, v₁, v₂, w)`, the tilt vector `Δ = ∇_base T/∂₃T - ∇_base R/∂₃R` satisfies
  `|Δ · (1, v₁, v₂)| ≤ 8εT/(h mT) + 8εR/(h mR)`, independently of the hidden velocity `w`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MvPolynomial Set
open Submission.Lib.K4CubicTests

noncomputable section

/-- Three samples of a quadratic control its coefficients. -/
theorem quadratic_coeffs_le {a b c ε h : ℝ} (hh : 0 < h)
    (h0 : |a| ≤ ε) (h1 : |a + b * (h / 2) + c * (h / 2) ^ 2| ≤ ε)
    (h2 : |a + b * h + c * h ^ 2| ≤ ε) :
    |b| ≤ 8 * ε / h ∧ |c| ≤ 8 * ε / h ^ 2 := by
  have hb : b * h = 4 * (a + b * (h / 2) + c * (h / 2) ^ 2) - 3 * a - (a + b * h + c * h ^ 2) := by
    ring
  have hc : c * h ^ 2 = 2 * (a + b * h + c * h ^ 2) - 4 * (a + b * (h / 2) + c * (h / 2) ^ 2) +
      2 * a := by ring
  have hb' : |b| * h ≤ 8 * ε := by
    rw [← abs_of_pos hh, ← abs_mul, hb]
    calc _ ≤ |4 * (a + b * (h / 2) + c * (h / 2) ^ 2)| + |3 * a| + |a + b * h + c * h ^ 2| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = 4 * |a + b * (h / 2) + c * (h / 2) ^ 2| + 3 * |a| + |a + b * h + c * h ^ 2| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 4 * ε + 3 * ε + ε := by gcongr
      _ = 8 * ε := by ring
  have hc' : |c| * h ^ 2 ≤ 8 * ε := by
    have hh2 : 0 < h ^ 2 := by positivity
    rw [← abs_of_pos hh2, ← abs_mul, hc]
    calc _ ≤ |2 * (a + b * h + c * h ^ 2)| + |4 * (a + b * (h / 2) + c * (h / 2) ^ 2)| + |2 * a| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = 2 * |a + b * h + c * h ^ 2| + 4 * |a + b * (h / 2) + c * (h / 2) ^ 2| + 2 * |a| := by
          rw [abs_mul, abs_mul, abs_mul]; norm_num
      _ ≤ 2 * ε + 4 * ε + 2 * ε := by gcongr
      _ = 8 * ε := by ring
  constructor
  · rw [le_div_iff₀ hh]; exact hb'
  · rw [le_div_iff₀ (by positivity)]; exact hc'

variable {ι : Type*} [Fintype ι]

theorem directionalDerivative_smul (s : ℝ) (v : ι → ℝ) (F : MvPolynomial ι ℝ) :
    polynomialDirectionalDerivative (fun i => s * v i) F =
      C s * polynomialDirectionalDerivative v F := by
  unfold polynomialDirectionalDerivative
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul, mul_assoc]

theorem directionalDerivative_C_mul (s : ℝ) (v : ι → ℝ) (F : MvPolynomial ι ℝ) :
    polynomialDirectionalDerivative v (C s * F) = C s * polynomialDirectionalDerivative v F := by
  unfold polynomialDirectionalDerivative
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
  ring

/-- The third directional derivative of a polynomial of total degree at most two vanishes. -/
theorem directional_cube_eq_zero {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (hF : F.totalDegree ≤ 2)
    (v : Fin n → ℝ) :
    polynomialDirectionalDerivative v (polynomialDirectionalDerivative v
      (polynomialDirectionalDerivative v F)) = 0 := by
  have h2 : (polynomialDirectionalDerivative v (polynomialDirectionalDerivative v F)).totalDegree
      ≤ 0 := by
    have h1 : (polynomialDirectionalDerivative v F).totalDegree ≤ 1 :=
      Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets.directional_degree_drop F
        (by simpa using hF) v
    exact Submission.Lib.K4PotentialPlaneMenus.TopDegreeJets.directional_degree_drop _
      (by simpa using h1) v
  rw [Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at h2
  rw [h2]
  unfold polynomialDirectionalDerivative
  simp

/-- Along a line a polynomial of degree at most two is its quadratic Taylor polynomial. -/
theorem eval_line_of_totalDegree_le_two {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F.totalDegree ≤ 2) (c v : Fin n → ℝ) (s : ℝ) :
    eval (fun i => c i + s * v i) F =
      eval c F + s * eval c (polynomialDirectionalDerivative v F) +
        s ^ 2 * eval c (polynomialDirectionalDerivative v (polynomialDirectionalDerivative v F)) /
          2 := by
  have h := polynomial_line_quadratic_taylor_abs_le F c (fun i => s * v i) 0 le_rfl (by
    intro t _
    rw [directional_cube_eq_zero F hF]
    simp)
  rw [abs_nonpos_iff, sub_eq_zero] at h
  rw [h, directionalDerivative_smul, directionalDerivative_smul, directionalDerivative_C_mul]
  simp only [map_mul, eval_C]
  ring

/-- **Directional derivatives from a whole segment.** -/
theorem directional_le_of_line_bound {n : ℕ} (F : MvPolynomial (Fin n) ℝ)
    (hF : F.totalDegree ≤ 2) (c v : Fin n → ℝ) {ε h : ℝ} (hh : 0 < h)
    (hline : ∀ s ∈ Icc 0 h, |eval (fun i => c i + s * v i) F| ≤ ε) :
    |eval c (polynomialDirectionalDerivative v F)| ≤ 8 * ε / h ∧
      |eval c (polynomialDirectionalDerivative v (polynomialDirectionalDerivative v F))| ≤
        16 * ε / h ^ 2 := by
  set a := eval c F
  set b := eval c (polynomialDirectionalDerivative v F)
  set q := eval c (polynomialDirectionalDerivative v (polynomialDirectionalDerivative v F))
  have hs (s : ℝ) : eval (fun i => c i + s * v i) F = a + b * s + (q / 2) * s ^ 2 := by
    rw [eval_line_of_totalDegree_le_two F hF c v s]
    ring
  have h0 := hline 0 ⟨le_rfl, hh.le⟩
  have h1 := hline (h / 2) ⟨by positivity, by linarith⟩
  have h2 := hline h ⟨hh.le, le_rfl⟩
  rw [hs] at h0 h1 h2
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
  obtain ⟨hb, hq⟩ := quadratic_coeffs_le hh h0 h1 h2
  refine ⟨hb, ?_⟩
  have : |q| = 2 * |q / 2| := by rw [abs_div, abs_two]; ring
  rw [this]
  calc 2 * |q / 2| ≤ 2 * (8 * ε / h ^ 2) := by gcongr
    _ = 16 * ε / h ^ 2 := by ring

/-- The directional derivative of a polynomial in `Fin 4` variables, written out. -/
theorem eval_directional_fin4 (F : MvPolynomial (Fin 4) ℝ) (c d : Fin 4 → ℝ) :
    eval c (polynomialDirectionalDerivative d F) =
      ∑ i : Fin 3, eval c (pderiv i.castSucc F) * d i.castSucc + eval c (pderiv 3 F) * d 3 := by
  simp only [polynomialDirectionalDerivative, Fin.sum_univ_four, Fin.sum_univ_three, map_add,
    map_mul, eval_C]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  have h2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  rw [h2]
  ring

/-- **Tilt strip.** Two degree-two tests that are both small along a whole segment force the
segment's base direction into the strip of their tilt, whatever its hidden velocity. -/
theorem tilt_strip_of_two_tests (T R : MvPolynomial (Fin 4) ℝ) (hT : T.totalDegree ≤ 2)
    (hR : R.totalDegree ≤ 2) (c d : Fin 4 → ℝ) {εT εR h mT mR : ℝ} (hh : 0 < h)
    (hmT : 0 < mT) (hmR : 0 < mR)
    (hT3 : mT ≤ |eval c (pderiv 3 T)|) (hR3 : mR ≤ |eval c (pderiv 3 R)|)
    (hTline : ∀ s ∈ Icc 0 h, |eval (fun i => c i + s * d i) T| ≤ εT)
    (hRline : ∀ s ∈ Icc 0 h, |eval (fun i => c i + s * d i) R| ≤ εR) :
    |∑ i : Fin 3, (eval c (pderiv i.castSucc T) / eval c (pderiv 3 T) -
        eval c (pderiv i.castSucc R) / eval c (pderiv 3 R)) * d i.castSucc| ≤
      8 * εT / (h * mT) + 8 * εR / (h * mR) := by
  have hεT : 0 ≤ εT := (abs_nonneg _).trans (hTline 0 ⟨le_rfl, hh.le⟩)
  have hεR : 0 ≤ εR := (abs_nonneg _).trans (hRline 0 ⟨le_rfl, hh.le⟩)
  have hT0 : eval c (pderiv 3 T) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hT3; linarith
  have hR0 : eval c (pderiv 3 R) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hR3; linarith
  have hTd := (directional_le_of_line_bound T hT c d hh hTline).1
  have hRd := (directional_le_of_line_bound R hR c d hh hRline).1
  rw [eval_directional_fin4] at hTd hRd
  set gT := eval c (pderiv 3 T)
  set gR := eval c (pderiv 3 R)
  -- divide each directional derivative by its hidden derivative
  have hT' : |(∑ i : Fin 3, eval c (pderiv i.castSucc T) * d i.castSucc) / gT + d 3| ≤
      8 * εT / (h * mT) := by
    have he : (∑ i : Fin 3, eval c (pderiv i.castSucc T) * d i.castSucc) / gT + d 3 =
        ((∑ i : Fin 3, eval c (pderiv i.castSucc T) * d i.castSucc) + gT * d 3) / gT := by
      field_simp
    rw [he, abs_div]
    calc _ ≤ (8 * εT / h) / mT := by
          apply div_le_div₀ (by positivity) hTd hmT hT3
      _ = 8 * εT / (h * mT) := by rw [div_div]
  have hR' : |(∑ i : Fin 3, eval c (pderiv i.castSucc R) * d i.castSucc) / gR + d 3| ≤
      8 * εR / (h * mR) := by
    have he : (∑ i : Fin 3, eval c (pderiv i.castSucc R) * d i.castSucc) / gR + d 3 =
        ((∑ i : Fin 3, eval c (pderiv i.castSucc R) * d i.castSucc) + gR * d 3) / gR := by
      field_simp
    rw [he, abs_div]
    calc _ ≤ (8 * εR / h) / mR := by
          apply div_le_div₀ (by positivity) hRd hmR hR3
      _ = 8 * εR / (h * mR) := by rw [div_div]
  have hid : (∑ i : Fin 3, (eval c (pderiv i.castSucc T) / gT -
        eval c (pderiv i.castSucc R) / gR) * d i.castSucc) =
      ((∑ i : Fin 3, eval c (pderiv i.castSucc T) * d i.castSucc) / gT + d 3) -
        ((∑ i : Fin 3, eval c (pderiv i.castSucc R) * d i.castSucc) / gR + d 3) := by
    simp only [Finset.sum_div, sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div]
    ring
  rw [hid]
  exact (abs_sub _ _).trans (add_le_add hT' hR')

end

end Submission.Obl.k4_profile_adapted_degree_reduction
