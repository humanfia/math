/- Adapted from same-tree o119, session x0401, commit 19d6f4b3eda81f6d7228948a9996d889733ab672,
   Submission/Obl/k4_finite_width_critical_contradiction/ChartPolynomial.lean (namespace renamed; any
   earlier provenance is kept below). -/
/- Adapted from same-tree o105, session x0351, commit 735310f,
   Submission/Obl/k4_critical_path_framework/ChartPolynomial.lean. -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Definitions
import Submission.Obl.k4_eligibility_sign_description.Families

/-! Affine normalization of the native quadratic test, retaining its hidden derivatives. -/

namespace Submission.Obl.k4_finite_width_path_realization

open MvPolynomial

/-- The old space-time point as an affine function of normalized coordinates.
The hidden coordinate stays unchanged in the second model. -/
noncomputable def chartSubstitution (t₀ q : ℝ) (c u : Spatial) (Q : Frame) : Fin 4 → Test :=
  ![C t₀ + C q * X 0,
    C (c 0) + (C t₀ + C q * X 0) * C (u 0) + C (Q 0 0) * X 1 + C (Q 0 1) * X 2,
    C (c 1) + (C t₀ + C q * X 0) * C (u 1) + C (Q 1 0) * X 1 + C (Q 1 1) * X 2,
    X 3]

theorem chartSubstitution_degree (t₀ q : ℝ) (c u : Spatial) (Q : Frame) (i : Fin 4) :
    (chartSubstitution t₀ q c u Q i).totalDegree ≤ 1 := by
  have hC (a : ℝ) : (C a : Test).totalDegree ≤ 1 := by simp
  have hX (i : Fin 4) : (X i : Test).totalDegree ≤ 1 := by simp
  have hmul (a : ℝ) (p : Test) (hp : p.totalDegree ≤ 1) :
      (C a * p).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simpa using hp)
  have hadd (p r : Test) (hp : p.totalDegree ≤ 1) (hr : r.totalDegree ≤ 1) :
      (p + r).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hp hr)
  have ht : (C t₀ + C q * X (0 : Fin 4) : Test).totalDegree ≤ 1 :=
    hadd _ _ (hC _) (hmul _ _ (hX _))
  fin_cases i
  · exact ht
  · change (_ + _ + _ + _ : Test).totalDegree ≤ 1
    apply hadd
    · apply hadd
      · apply hadd
        · exact hC _
        · simpa only [mul_comm] using hmul (u 0) _ ht
      · exact hmul _ _ (hX _)
    · exact hmul _ _ (hX _)
  · change (_ + _ + _ + _ : Test).totalDegree ≤ 1
    apply hadd
    · apply hadd
      · apply hadd
        · exact hC _
        · simpa only [mul_comm] using hmul (u 1) _ ht
      · exact hmul _ _ (hX _)
    · exact hmul _ _ (hX _)
  · exact hX _

/-- The affine space-time map represented by `chartSubstitution`. -/
def chartPoint (t₀ q : ℝ) (c u : Spatial) (Q : Frame) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![t₀ + q * z 0,
    c 0 + (t₀ + q * z 0) * u 0 + Q 0 0 * z 1 + Q 0 1 * z 2,
    c 1 + (t₀ + q * z 0) * u 1 + Q 1 0 * z 1 + Q 1 1 * z 2,
    z 3]

theorem eval_chartSubstitution (t₀ q : ℝ) (c u : Spatial) (Q : Frame) (z : Fin 4 → ℝ) :
    (fun i => eval z (chartSubstitution t₀ q c u Q i)) = chartPoint t₀ q c u Q z := by
  ext i
  fin_cases i <;> simp [chartSubstitution, chartPoint]

/-- An affine substitution with the identity derivative in one coordinate
commutes with differentiation in that coordinate. -/
theorem pderiv_aeval_identity_coordinate {σ : Type*} [DecidableEq σ]
    (φ : σ → MvPolynomial σ ℝ) (i : σ)
    (hφ : ∀ j, pderiv i (φ j) = if j = i then 1 else 0) (p : MvPolynomial σ ℝ) :
    pderiv i (aeval φ p) = aeval φ (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X, hφ]
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji, Pi.single_apply, Ne.symm hji]

theorem chartSubstitution_hidden_derivative (t₀ q : ℝ) (c u : Spatial) (Q : Frame)
    (i : Fin 4) :
    pderiv (3 : Fin 4) (chartSubstitution t₀ q c u Q i) = if i = 3 then 1 else 0 := by
  fin_cases i <;> simp [chartSubstitution, pderiv_C, pderiv_mul]

/-- Divide the parent test by the fitting thickness after changing base coordinates. -/
noncomputable def normalizedTest (a t₀ q : ℝ) (c u : Spatial) (Q : Frame) (P : Test) : Test :=
  C a⁻¹ * aeval (chartSubstitution t₀ q c u Q) P

theorem normalizedTest_eval (a t₀ q : ℝ) (c u : Spatial) (Q : Frame) (P : Test)
    (z : Fin 4 → ℝ) :
    eval z (normalizedTest a t₀ q c u Q P) = a⁻¹ * eval (chartPoint t₀ q c u Q z) P := by
  simp only [normalizedTest, map_mul, eval_C,
    Submission.Obl.k4_eligibility_sign_description.eval_aeval_real, eval_chartSubstitution]

theorem normalizedTest_degree (a t₀ q : ℝ) (c u : Spatial) (Q : Frame) (P : Test) :
    (normalizedTest a t₀ q c u Q P).totalDegree ≤ P.totalDegree := by
  exact (totalDegree_mul _ _).trans (by
    simpa only [totalDegree_C, zero_add] using
      Submission.Obl.k4_eligibility_sign_description.degree_aeval_le P _
        (chartSubstitution_degree t₀ q c u Q))

theorem normalizedTest_pderiv (a t₀ q : ℝ) (c u : Spatial) (Q : Frame) (P : Test) :
    pderiv (3 : Fin 4) (normalizedTest a t₀ q c u Q P) =
      normalizedTest a t₀ q c u Q (pderiv (3 : Fin 4) P) := by
  unfold normalizedTest
  rw [pderiv_C_mul, pderiv_aeval_identity_coordinate _ _
    (chartSubstitution_hidden_derivative t₀ q c u Q)]

theorem normalizedTest_pderiv_twice (a t₀ q : ℝ) (c u : Spatial) (Q : Frame) (P : Test) :
    pderiv (3 : Fin 4) (pderiv (3 : Fin 4) (normalizedTest a t₀ q c u Q P)) =
      normalizedTest a t₀ q c u Q (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) := by
  rw [normalizedTest_pderiv, normalizedTest_pderiv]

end Submission.Obl.k4_finite_width_path_realization
