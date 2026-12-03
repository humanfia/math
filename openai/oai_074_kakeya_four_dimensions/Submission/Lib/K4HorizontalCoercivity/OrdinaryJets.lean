import Submission.Lib.K4HorizontalCoercivity.LocalHorizontal

/-!
Adapted from: here:o107

Transfer ordinary derivative bounds on the three horizontal Hessians to coercivity. -/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open scoped ContDiff

theorem field_operator_first_second_bound
    (V W : HorizontalBase → HorizontalBase) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (f : smoothSpace HorizontalBase) (q : HorizontalBase)
    (K E : ℝ) (hE : 0 ≤ E) (hVK : ‖V q‖ ≤ K) (hWK : ‖W q‖ ≤ K)
    (hDW : ‖fderiv ℝ W q‖ ≤ 1)
    (hD : ‖fderiv ℝ (f : HorizontalBase → ℝ) q‖ ≤ E)
    (hH : ‖smoothHessian f q‖ ≤ E) :
    |smoothEval q (fieldOperator V hV f)| ≤ E * K ∧
    |smoothEval q (fieldOperator V hV (fieldOperator W hW f))| ≤ E * K * K + E * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hVK
  refine ⟨?_, ?_⟩
  · change |fderiv ℝ (f : HorizontalBase → ℝ) q (V q)| ≤ _
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (f : HorizontalBase → ℝ) q).le_opNorm (V q)).trans
      (mul_le_mul hD hVK (norm_nonneg _) hE)
  · rw [fieldOperator_second_apply]
    have hA : |smoothHessian f q (V q) (W q)| ≤ E * K * K := by
      rw [← Real.norm_eq_abs]
      refine ((smoothHessian f q).le_opNorm₂ (V q) (W q)).trans ?_
      gcongr
    have hB : |fderiv ℝ (f : HorizontalBase → ℝ) q (fderiv ℝ W q (V q))| ≤ E * K := by
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ‖fderiv ℝ (f : HorizontalBase → ℝ) q‖ * ‖fderiv ℝ W q (V q)‖ :=
          (fderiv ℝ (f : HorizontalBase → ℝ) q).le_opNorm _
        _ ≤ ‖fderiv ℝ (f : HorizontalBase → ℝ) q‖ *
            (‖fderiv ℝ W q‖ * ‖V q‖) := by
          gcongr
          exact (fderiv ℝ W q).le_opNorm _
        _ ≤ E * (1 * K) := by gcongr
        _ = _ := by ring
    exact (abs_add_le _ _).trans (add_le_add hA hB)

theorem horizontal_field_norm_bounds (q : HorizontalBase) (K : ℝ)
    (hK : 1 ≤ K) (ht : |q 0| ≤ K) (hz : |q 1| ≤ K) :
    ‖horizontalFieldX q‖ ≤ K ∧ ‖horizontalFieldZ q‖ ≤ K ∧
      ‖fderiv ℝ horizontalFieldX q‖ ≤ 1 ∧ ‖fderiv ℝ horizontalFieldZ q‖ ≤ 1 := by
  have hK0 : 0 ≤ K := by linarith
  have hDX : ‖horizontalFieldDX‖ ≤ 1 := by
    apply horizontalFieldDX.opNorm_le_bound zero_le_one
    intro u
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
    intro i
    fin_cases i <;> simp [horizontalFieldDX]
    exact norm_le_pi_norm u 1
  have hDZ : ‖horizontalFieldDZ‖ ≤ 1 := by
    apply horizontalFieldDZ.opNorm_le_bound zero_le_one
    intro u
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2
    intro i
    fin_cases i <;> simp [horizontalFieldDZ]
    exact norm_le_pi_norm u 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hK0).2
    intro i
    fin_cases i <;> simp [horizontalFieldX_eq, Real.norm_eq_abs, hK, hK0, hz]
  · apply (pi_norm_le_iff_of_nonneg hK0).2
    intro i
    fin_cases i <;> simp [horizontalFieldZ_eq, Real.norm_eq_abs, hK, hK0, ht]
  · rwa [(horizontalFieldX_hasFDerivAt q).fderiv]
  · rwa [(horizontalFieldZ_hasFDerivAt q).fderiv]

/-- Ordinary value, gradient and Hessian bounds imply all horizontal word bounds of order at most two. -/
theorem smooth_horizontal_word_bounds (f : smoothSpace HorizontalBase) (q : HorizontalBase)
    (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E) (ht : |q 0| ≤ K) (hz : |q 1| ≤ K)
    (h0 : |smoothEval q f| ≤ E)
    (h1 : ‖fderiv ℝ (f : HorizontalBase → ℝ) q‖ ≤ E) (h2 : ‖smoothHessian f q‖ ≤ E) :
    |smoothEval q f| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalX f)| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalZ f)| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalX (smoothHorizontalX f))| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalX (smoothHorizontalZ f))| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalZ (smoothHorizontalX f))| ≤ 2 * K ^ 2 * E ∧
    |smoothEval q (smoothHorizontalZ (smoothHorizontalZ f))| ≤ 2 * K ^ 2 * E := by
  obtain ⟨hX, hZ, hDX, hDZ⟩ := horizontal_field_norm_bounds q K hK ht hz
  have hXX := field_operator_first_second_bound horizontalFieldX horizontalFieldX
    contDiff_horizontalFieldX contDiff_horizontalFieldX f q K E hE hX hX hDX h1 h2
  have hXZ := field_operator_first_second_bound horizontalFieldX horizontalFieldZ
    contDiff_horizontalFieldX contDiff_horizontalFieldZ f q K E hE hX hZ hDZ h1 h2
  have hZX := field_operator_first_second_bound horizontalFieldZ horizontalFieldX
    contDiff_horizontalFieldZ contDiff_horizontalFieldX f q K E hE hZ hX hDX h1 h2
  have hZZ := field_operator_first_second_bound horizontalFieldZ horizontalFieldZ
    contDiff_horizontalFieldZ contDiff_horizontalFieldZ f q K E hE hZ hZ hDZ h1 h2
  have hK0 : 0 ≤ K := by linarith
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hKE := mul_le_mul_of_nonneg_right hK hE
  have hKE2 := mul_le_mul_of_nonneg_right hK2 hE
  have hsmall : E ≤ 2 * K ^ 2 * E := by nlinarith
  have hfirst : E * K ≤ 2 * K ^ 2 * E := by nlinarith
  have hsecond : E * K * K + E * K ≤ 2 * K ^ 2 * E := by nlinarith
  exact ⟨h0.trans hsmall, hXX.1.trans hfirst, hZZ.1.trans hfirst,
    hXX.2.trans hsecond, hXZ.2.trans hsecond, hZX.2.trans hsecond, hZZ.2.trans hsecond⟩

def horizontalHessianComponents (f : smoothSpace HorizontalBase) :
    Fin 3 → smoothSpace HorizontalBase :=
  ![smoothHorizontalX (smoothHorizontalX f), smoothHorizontalZ (smoothHorizontalZ f),
    smoothHorizontalX (smoothHorizontalZ f) + smoothHorizontalZ (smoothHorizontalX f)]

/-- Remez-style ordinary C2 bounds on the three horizontal Hessian functions
suffice for the full ordinary Hessian estimate. -/
theorem smooth_horizontal_coercivity_of_ordinary_jets (f : smoothSpace HorizontalBase)
    (q : HorizontalBase) (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (ht : |q 0| ≤ K) (hz : |q 1| ≤ K)
    (h : ∀ i : Fin 3, |smoothEval q (horizontalHessianComponents f i)| ≤ E ∧
      ‖fderiv ℝ (horizontalHessianComponents f i : HorizontalBase → ℝ) q‖ ≤ E ∧
      ‖smoothHessian (horizontalHessianComponents f i) q‖ ≤ E) :
    ∀ i j : Fin 3, |smoothHessian f q (Pi.single i 1) (Pi.single j 1)| ≤ 16 * K ^ 4 * E := by
  have h0 := smooth_horizontal_word_bounds (horizontalHessianComponents f 0) q K E hK hE ht hz
    (h 0).1 (h 0).2.1 (h 0).2.2
  have h1 := smooth_horizontal_word_bounds (horizontalHessianComponents f 1) q K E hK hE ht hz
    (h 1).1 (h 1).2.1 (h 1).2.2
  have h2 := smooth_horizontal_word_bounds (horizontalHessianComponents f 2) q K E hK hE ht hz
    (h 2).1 (h 2).2.1 (h 2).2.2
  simp only [horizontalHessianComponents] at h0 h1 h2
  have hh := smooth_horizontal_coercivity f q K (2 * K ^ 2 * E) hK (by positivity) ht hz
    ⟨h0.1, h1.1, h2.1⟩
    ⟨h2.2.1, h0.2.2.1, h2.2.2.1, h1.2.1⟩
    ⟨h1.2.2.2.1, h0.2.2.2.2.2.2, h2.2.2.2.2.1, h2.2.2.2.2.2.1⟩
  intro i j
  convert hh i j using 1 <;> ring

end

end Submission.Lib.K4HorizontalCoercivity
