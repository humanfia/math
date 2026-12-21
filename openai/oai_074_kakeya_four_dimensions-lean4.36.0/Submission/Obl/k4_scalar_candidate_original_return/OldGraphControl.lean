import Submission.Obl.k4_scalar_candidate_original_return.CoordinateFormat
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return

open MvPolynomial Set

noncomputable section

def rectanglePolynomial (P : Poly) (t₀ Δ u v w : ℝ) : Poly :=
  let τ : Poly := C t₀ + C Δ * X 0
  aeval ![τ, C u + C v * τ + C w * X 1] P

lemma rectanglePolynomial_eval (P : Poly) (t₀ Δ u v w : ℝ) (z : Fin 2 → ℝ) :
    eval z (rectanglePolynomial P t₀ Δ u v w) =
      eval ![t₀ + Δ * z 0, u + v * (t₀ + Δ * z 0) + w * z 1] P := by
  rw [rectanglePolynomial, k4_eligibility_sign_description.eval_aeval_real]
  have hfun : (fun i => eval z
      (![C t₀ + C Δ * X 0, C u + C v * (C t₀ + C Δ * X 0) + C w * X 1] i)) =
      ![t₀ + Δ * z 0, u + v * (t₀ + Δ * z 0) + w * z 1] := by
    funext i
    fin_cases i <;> simp
  rw [hfun]

lemma rectanglePolynomial_degree (P : Poly) (t₀ Δ u v w : ℝ) :
    (rectanglePolynomial P t₀ Δ u v w).totalDegree ≤ P.totalDegree := by
  have hτ : (C t₀ + C Δ * X 0 : Poly).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    exact (totalDegree_mul _ _).trans (by simp)
  have hη : (C u + C v * (C t₀ + C Δ * X 0) + C w * X 1 : Poly).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      apply max_le (by simp)
      exact (totalDegree_mul _ _).trans (by simpa using hτ)
    · exact (totalDegree_mul _ _).trans (by simp)
  have h := substitution_degree P
    (![C t₀ + C Δ * X 0, C u + C v * (C t₀ + C Δ * X 0) + C w * X 1] : Fin 2 → Poly)
    (by intro i; fin_cases i; exact hτ; exact hη)
  simpa only [Nat.mul_one, rectanglePolynomial] using h

lemma eval₂_complex_ofReal (P : Poly) (z : Fin 2 → ℝ) :
    eval₂ (algebraMap ℝ ℂ) (fun i => (z i : ℂ)) P = (eval z P : ℂ) := by
  simpa only [eval₂_id, RingHom.comp_id, Function.comp_def, Complex.coe_algebraMap] using
    (eval₂_comp_left (algebraMap ℝ ℂ) (RingHom.id ℝ) z P).symm

/-- Bounded old graphs on a small moving rectangle have an original
coefficient bound with a fixed polynomial cost in its inverse width. -/
theorem old_graph_original_coeff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Poly), P.totalDegree ≤ 2 →
      ∀ K Δ t₀ u v : ℝ, 1 ≤ K → 0 < Δ → Δ ≤ 1 → 0 ≤ t₀ → t₀ ≤ 1 →
        |u| + |v| ≤ K →
        (∀ z ∈ Icc (0 : Fin 2 → ℝ) 1,
          |eval ![t₀ + Δ * z 0, u + v * (t₀ + Δ * z 0) + Δ * z 1] P| ≤ K) →
        ∀ d, |P.coeff d| ≤ C * K ^ 3 / Δ ^ 2 := by
  obtain ⟨C₀, hC₀, hcoeff⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 2
  obtain ⟨C₁, hC₁, hcomplex⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_complex_bound_from_real_cube 2 2
  refine ⟨4 * C₀ * C₁, by positivity, ?_⟩
  intro P hP K Δ t₀ u v hK hΔ hΔ1 ht₀ ht₀1 huv hrect d
  let Q := rectanglePolynomial P t₀ Δ u v Δ
  have hQ : Q.totalDegree ≤ 2 := (rectanglePolynomial_degree P _ _ _ _ _).trans hP
  have hQbound : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1, |eval z Q| ≤ K := by
    intro z hz
    rw [rectanglePolynomial_eval]
    exact hrect z hz
  have hR : 1 ≤ 2 * K / Δ := by
    apply (le_div_iff₀ hΔ).mpr
    nlinarith only [hK, hΔ1]
  have hPbound : ∀ z ∈ Icc (0 : Fin 2 → ℝ) 1,
      |eval z P| ≤ C₁ * (2 * K / Δ) ^ 2 * K := by
    intro z hz
    have hzlo : ∀ i, 0 ≤ z i := hz.1
    have hzhi : ∀ i, z i ≤ 1 := hz.2
    let w : Fin 2 → ℝ := ![(z 0 - t₀) / Δ, (z 1 - u - v * z 0) / Δ]
    have hw : ∀ i, |w i| ≤ 2 * K / Δ := by
      intro i
      fin_cases i
      · change |(z 0 - t₀) / Δ| ≤ _
        rw [abs_div, abs_of_pos hΔ]
        apply div_le_div_of_nonneg_right _ hΔ.le
        have hh : |z 0 - t₀| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith only [hzlo 0, hzhi 0, ht₀, ht₀1]
        exact hh.trans (by linarith only [hK])
      · change |(z 1 - u - v * z 0) / Δ| ≤ _
        rw [abs_div, abs_of_pos hΔ]
        apply div_le_div_of_nonneg_right _ hΔ.le
        have hz0 : |z 0| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hzlo 0], hzhi 0⟩
        have hz1 : |z 1| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [hzlo 1], hzhi 1⟩
        have hvbound : |v * z 0| ≤ |v| := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hz0 (abs_nonneg v)
        calc
          _ ≤ |z 1 - u| + |v * z 0| := abs_sub _ _
          _ ≤ (|z 1| + |u|) + |v * z 0| := by gcongr; exact abs_sub _ _
          _ ≤ 1 + |u| + |v| := add_le_add (add_le_add hz1 le_rfl) hvbound
          _ ≤ _ := by linarith only [huv, hK]
    have hc := hcomplex Q hQ K (by linarith only [hK]) hQbound (2 * K / Δ) hR
      (fun i => (w i : ℂ)) (fun i => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw i)
    rw [eval₂_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, rectanglePolynomial_eval] at hc
    have heq : ![t₀ + Δ * w 0, u + v * (t₀ + Δ * w 0) + Δ * w 1] = z := by
      ext i
      fin_cases i <;> dsimp [w] <;> field_simp [hΔ.ne'] <;> ring
    rw [heq] at hc
    exact hc
  apply (hcoeff P hP _ (by positivity) hPbound d).trans_eq
  field_simp
  ring

end

end Submission.Obl.k4_scalar_candidate_original_return
