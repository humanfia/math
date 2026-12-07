import Submission.Obl.k4_scalar_heavy_intercept_selection.FloorBaseCap
import Submission.Obl.k4_scalar_grid_parameter_preparation.PolynomialLipschitz
import Submission.Obl.k4_profile_density_bounds.Asymptotics

/-! Variation of the incoming polynomial on the actual normalized floor cells. -/

namespace Submission.Obl.k4_scalar_heavy_intercept_selection

open MeasureTheory Filter MvPolynomial

noncomputable section

def cellCorner (ξ : ℝ) (q : Fin 2 → ℤ) : Fin 2 → ℝ :=
  fun e => (q e : ℝ) * ξ

def polynomialLipschitzConstant (D : ℕ) : ℝ :=
  2 * ((D : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (2 * D)

theorem polynomialLipschitzConstant_nonneg (D : ℕ) :
    0 ≤ polynomialLipschitzConstant D := by
  unfold polynomialLipschitzConstant
  positivity

theorem cellCorner_coordinate_distance {ξ : ℝ} (hξ : 0 < ξ)
    {u : Fin 2 → ℝ} {q : Fin 2 → ℤ} (hq : physicalBaseCell ξ u = q) (e : Fin 2) :
    |u e - cellCorner ξ q e| ≤ ξ := by
  have hf := Int.floor_eq_iff.mp (congrFun hq e)
  change (q e : ℝ) ≤ u e / ξ ∧ u e / ξ < (q e : ℝ) + 1 at hf
  rw [le_div_iff₀ hξ, div_lt_iff₀ hξ] at hf
  change |u e - (q e : ℝ) * ξ| ≤ ξ
  rw [abs_le]
  constructor <;> nlinarith only [hf.1, hf.2, hξ]

theorem dist_cellCorner_le {ξ : ℝ} (hξ : 0 < ξ)
    {u : Fin 2 → ℝ} {q : Fin 2 → ℤ} (hq : physicalBaseCell ξ u = q) :
    dist u (cellCorner ξ q) ≤ ξ := by
  rw [dist_pi_le_iff hξ.le]
  intro e
  simpa only [Real.dist_eq] using cellCorner_coordinate_distance hξ hq e

theorem cellCorner_bound {ξ H : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hH : 1 ≤ H)
    {u : Fin 2 → ℝ} {q : Fin 2 → ℤ} (hq : physicalBaseCell ξ u = q)
    (hu : ∀ e, |u e| ≤ H) (e : Fin 2) : |cellCorner ξ q e| ≤ 2 * H := by
  have hc := cellCorner_coordinate_distance hξ hq e
  calc
    _ = |(cellCorner ξ q e - u e) + u e| := by congr 1; ring
    _ ≤ |cellCorner ξ q e - u e| + |u e| := abs_add_le _ _
    _ ≤ ξ + H := add_le_add (by simpa only [abs_sub_comm] using hc) (hu e)
    _ ≤ _ := by linarith

/-- Bounded degree and coefficients suffice; no special representation of
the incoming common potential is required. -/
theorem polynomial_cell_corner_variation (P : MvPolynomial (Fin 2) ℝ) (D : ℕ)
    {ξ H : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hH : 1 ≤ H)
    (hdeg : P.totalDegree ≤ D) (hcoeff : ∀ b, |P.coeff b| ≤ H)
    {u : Fin 2 → ℝ} {q : Fin 2 → ℤ} (hq : physicalBaseCell ξ u = q)
    (hu : ∀ e, |u e| ≤ H) :
    |eval u P - eval (cellCorner ξ q) P| ≤
      polynomialLipschitzConstant D * H ^ (2 * D + 1) * ξ := by
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have h := Submission.Obl.k4_scalar_grid_parameter_preparation.binary_polynomial_lipschitz
    P D hdeg hH₀ (by linarith : 1 ≤ 2 * H) hcoeff u (cellCorner ξ q)
    (fun e => (hu e).trans (by linarith)) (cellCorner_bound hξ hξ₁ hH hq hu)
  calc
    _ ≤ (2 * ((D : ℝ) + 1) ^ 3 * H * (2 * H) ^ (2 * D)) * ξ :=
      h.trans (mul_le_mul_of_nonneg_left (dist_cellCorner_le hξ hq) (by positivity))
    _ = _ := by
      simp only [polynomialLipschitzConstant, mul_pow, pow_succ]
      ring

/-- A single threshold covers all choices of `Z ≥ 10`, all incoming
polynomials of degree at most `D`, and every normalized point in the packet. -/
theorem eventually_polynomial_cell_corner_variation (N H : ℕ → ℝ) (D : ℕ) (c : ℝ)
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hH : ∀ k, 1 ≤ H k)
    (hHsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, H k ≤ N k ^ ε)
    (hc : c ≤ 1) :
    ∀ᶠ k in atTop, ∀ (Z : ℝ) (P : MvPolynomial (Fin 2) ℝ),
      10 ≤ Z → P.totalDegree ≤ D → (∀ b, |P.coeff b| ≤ H k) →
      ∀ u : Fin 2 → ℝ, (∀ e, |u e| ≤ H k) →
      |eval u P - eval (cellCorner (N k ^ (-Z)) (physicalBaseCell (N k ^ (-Z)) u)) P| ≤
        N k ^ (-1 - c) := by
  have hsmall := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hH hHsub (2 * D + 1) (a := -10) (b := -1 - c)
    (by linarith) (polynomialLipschitzConstant_nonneg D)
  filter_upwards [hsmall] with k hk Z P hZ hdeg hcoeff u hu
  have hN₀ : 0 < N k := zero_lt_one.trans_le (hN k)
  have hξ₀ : 0 < N k ^ (-Z) := Real.rpow_pos_of_pos hN₀ _
  have hξ₁ : N k ^ (-Z) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hN k) (by linarith)
  calc
    _ ≤ polynomialLipschitzConstant D * H k ^ (2 * D + 1) * N k ^ (-Z) :=
      polynomial_cell_corner_variation P D hξ₀ hξ₁ (hH k) hdeg hcoeff rfl hu
    _ ≤ polynomialLipschitzConstant D * H k ^ (2 * D + 1) * N k ^ (-10 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
        (mul_nonneg (polynomialLipschitzConstant_nonneg D)
          (pow_nonneg (zero_le_one.trans (hH k)) _))
    _ ≤ _ := hk.le

end

end Submission.Obl.k4_scalar_heavy_intercept_selection
