import Mathlib

/-!
# Pointwise estimates for Hamilton's scalar-gradient quantity

Write `S` for scalar curvature, `U` for the squared norm of traceless Ricci,
`G` for the squared norm of the scalar gradient, and `H` for the squared norm of
the covariant derivative of traceless Ricci. The shifted factor `S + K` lets
subquadratic pinching absorb the mixed derivative at every curvature scale.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

/-- An additive subquadratic bound supplies a single shift which absorbs the mixed
spatial derivative in `(S + K) U`. -/
theorem hamilton_shift {ι : Type*} (S U : ι → ℝ)
    (hS : ∀ i, 0 ≤ S i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ i, U i ≤ ε * S i ^ 2 + B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, 1728 * U i ≤ (S i + K) ^ 2 := by
  obtain ⟨B, hB, hb⟩ := hsmall (1 / 3456) (by norm_num)
  refine ⟨3456 * B + 1, by positivity, ?_⟩
  intro i
  have hK : 1 ≤ 3456 * B + 1 := by linarith
  have hKK : 3456 * B + 1 ≤ (3456 * B + 1) ^ 2 := by
    nlinarith [sq_nonneg (3456 * B)]
  have hcross : 0 ≤ S i * (3456 * B + 1) :=
    mul_nonneg (hS i) (by positivity)
  nlinarith [hb i, sq_nonneg (S i)]

/-- The same subquadratic estimate bounds the reaction of the gradient test quantity
above, after subtracting its negative quartic term. -/
theorem hamilton_reaction_bound {ι : Type*} (S U : ι → ℝ)
    (hS : ∀ i, 0 ≤ S i) (hU : ∀ i, 0 ≤ U i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ i, U i ≤ ε * S i ^ 2 + B)
    {L K η : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      L * (S i + K) * S i * U i - 2 * η * S i ^ 4 ≤ B := by
  let μ := η / (4 * L)
  have hμ : 0 < μ := div_pos hη (by positivity)
  have hμeq : 4 * L * μ = η := by dsimp [μ]; field_simp
  obtain ⟨D, hD, hd⟩ := hsmall μ hμ
  let Q := max K (max 1 (D / μ))
  have hQK : K ≤ Q := le_max_left _ _
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQD : D / μ ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  have hQ : 0 ≤ Q := by linarith
  refine ⟨L * (Q + K) * Q * (μ * Q ^ 2 + D), by positivity, ?_⟩
  intro i
  by_cases hi : S i ≤ Q
  · have hs2 : S i ^ 2 ≤ Q ^ 2 := sq_le_sq₀ (hS i) hQ |>.mpr hi
    have hu : U i ≤ μ * Q ^ 2 + D := (hd i).trans (by nlinarith)
    have hprod : L * (S i + K) * S i * U i ≤ L * (Q + K) * Q * (μ * Q ^ 2 + D) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) hL.le
        · exact hi
        · exact hS i
        · positivity
      · exact hu
      · exact hU i
      · positivity
    exact (sub_le_self _ (by positivity)).trans hprod
  · have hi : Q ≤ S i := (lt_of_not_ge hi).le
    have hi1 : 1 ≤ S i := hQ1.trans hi
    have hiK : K ≤ S i := hQK.trans hi
    have hDi : D ≤ μ * S i := by
      simpa only [mul_comm] using (div_le_iff₀ hμ).mp (hQD.trans hi)
    have hss : S i ≤ S i ^ 2 := by nlinarith [sq_nonneg (S i - 1)]
    have hu : U i ≤ 2 * μ * S i ^ 2 := by
      nlinarith [hd i, mul_le_mul_of_nonneg_left hss hμ.le]
    have hprod : L * (S i + K) * S i * U i ≤
        L * (2 * S i) * S i * (2 * μ * S i ^ 2) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hL.le) (hS i)
      · exact hu
      · exact hU i
      · positivity
    have heq : L * (2 * S i) * S i * (2 * μ * S i ^ 2) = η * S i ^ 4 := by
      calc
        _ = (4 * L * μ) * S i ^ 4 := by ring
        _ = _ := by rw [hμeq]
    rw [heq] at hprod
    have hneg : L * (S i + K) * S i * U i - 2 * η * S i ^ 4 ≤ 0 := by
      nlinarith [show 0 ≤ η * S i ^ 4 by positivity]
    exact hneg.trans (by positivity)

/-- Absorption of the mixed derivative using contracted Bianchi and the shifted
pinching bound. `P` denotes twice the inner product of the gradients of `S` and `U`. -/
theorem hamilton_mixed_bound {S U G H K P : ℝ}
    (hS : 0 ≤ S) (hU : 0 ≤ U) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hbianchi : G ≤ 108 * H) (hpinch : 1728 * U ≤ (S + K) ^ 2)
    (hP : P ^ 2 ≤ 16 * G * U * H) :
    -(S + K) * H ≤ P := by
  have h1 : 16 * G * U * H ≤ 1728 * U * H ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hbianchi (show 0 ≤ 16 * U * H by positivity)]
  have h2 : 1728 * U * H ^ 2 ≤ ((S + K) * H) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hpinch (sq_nonneg H)]
  have hpabs : |P| ≤ (S + K) * H :=
    (sq_le_sq₀ (abs_nonneg P) (by positivity)).mp (by simpa using hP.trans (h1.trans h2))
  have hp := (abs_le.mp hpabs).1
  nlinarith

/-- Algebraic evolution bound for
`G + 1240 * (S + K) * U - η * S^3`.
The scalar, traceless-Ricci and gradient evolution inequalities are explicit inputs. -/
theorem hamilton_pointwise_evolution
    {S U G H N K C η dS dU dG lS lU lG P : ℝ}
    (hS : 0 ≤ S) (hU : 0 ≤ U) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hNlow : S ^ 2 ≤ 3 * N) (hNup : N ≤ S ^ 2)
    (hbianchi : G ≤ 108 * H) (hpinch : 1728 * U ≤ (S + K) ^ 2)
    (hP : P ^ 2 ≤ 16 * G * U * H)
    (heS : dS - lS = 2 * N)
    (heU : dU - lU ≤ C * S * U - 2 * H)
    (heG : dG - lG ≤ 592 * S * H) :
    (dG + 1240 * ((S + K) * dU + U * dS) - η * (3 * S ^ 2 * dS)) -
      (lG + 1240 * ((S + K) * lU + U * lS + P) -
        η * (3 * S ^ 2 * lS + 6 * S * G)) ≤
      1240 * (C + 2) * (S + K) * S * U - 2 * η * S ^ 4 := by
  have hPlo := hamilton_mixed_bound hS hU hH hK hbianchi hpinch hP
  have hUa := mul_le_mul_of_nonneg_left heU (show 0 ≤ 1240 * (S + K) by positivity)
  have hNa := mul_le_mul_of_nonneg_right hNup (show 0 ≤ 2480 * U by positivity)
  have hNb := mul_le_mul_of_nonneg_right hNlow (show 0 ≤ 2 * η * S ^ 2 by positivity)
  have hGa := mul_le_mul_of_nonneg_left hbianchi (show 0 ≤ 6 * η * S by positivity)
  have hηa := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ 648 * S * H by positivity)
  have hKHa : 0 ≤ K * H := mul_nonneg hK hH
  have hKSU : 0 ≤ K * S * U := by positivity
  have he := congrArg (fun z : ℝ => 1240 * U * z - 3 * η * S ^ 2 * z) heS
  nlinarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
