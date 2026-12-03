import Submission.Obl.k4_profile_adapted_degree_reduction.RatioRigidity

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Submission.Lib.K4CubicTests

noncomputable section

set_option maxHeartbeats 1000000

local notation "Dd" => polynomialDirectionalDerivative

theorem directional_add {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (P Q : MvPolynomial ι ℝ) : Dd d (P+Q) = Dd d P+Dd d Q := by
  simp [polynomialDirectionalDerivative, mul_add, Finset.sum_add_distrib]

theorem directional_sub {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (P Q : MvPolynomial ι ℝ) : Dd d (P-Q) = Dd d P-Dd d Q := by
  simp [polynomialDirectionalDerivative, mul_sub, Finset.sum_sub_distrib]

theorem directional_mul {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (P Q : MvPolynomial ι ℝ) : Dd d (P*Q) = Dd d P*Q+P*Dd d Q := by
  simp only [polynomialDirectionalDerivative, pderiv_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem directional_const {ι : Type*} [Fintype ι] (d : ι → ℝ) (c : ℝ) :
    Dd d (C c : MvPolynomial ι ℝ) = 0 := by
  simp [polynomialDirectionalDerivative]

/-- Differentiate the scalar pencil relation `G*A-F*B=H*σ` and eliminate
the original event intercept. No bound for that intercept is needed. -/
theorem pencil_wronskian_algebra {R : Type*} [CommRing R]
    (A A' B B' F F' G G' H H' c σ : R) :
    (F'*G-F*G')*B =
      G^2*(A'-c*B')-G*B'*(F-c*G)+(G'*H-G*H')*σ-
        G*(G'*A+G*A'-F'*B-F*B'-H'*σ)+G'*(G*A-F*B-H*σ) := by
  ring

theorem pencil_wronskian_polynomial_identity
    (A B F G H : MvPolynomial (Fin 3) ℝ) (d : Fin 3 → ℝ) (c σ : ℝ) :
    (Dd d F*G-F*Dd d G)*B =
      G^2*Dd d (A-C c*B)-G*Dd d B*(F-C c*G)+
        (Dd d G*H-G*Dd d H)*C σ-
        G*Dd d (G*A-F*B-C σ*H)+Dd d G*(G*A-F*B-C σ*H) := by
  simp only [directional_sub, directional_mul, directional_const, zero_mul, zero_add]
  ring

/-- Three conditioned directions with these estimates control all coordinate
Wronskians. The estimate uses the derivative of an ACTUAL original line's
row, the scalar pencil residual, and the global polynomial pencil defect. -/
theorem abs_pencil_wronskian_le
    {A A' B B' F F' G G' H H' c σ U β εr εs εc εz εz' : ℝ}
    (hU : 0 ≤ U) (hβ : 0 < β)
    (hεr : 0 ≤ εr) (hεs : 0 ≤ εs) (hεc : 0 ≤ εc)
    (hεz : 0 ≤ εz) (hεz' : 0 ≤ εz')
    (hG : |G| ≤ U) (hG' : |G'| ≤ U) (hB' : |B'| ≤ U)
    (hH : |H| ≤ U) (hH' : |H'| ≤ U) (hB : β ≤ |B|)
    (hr : |A'-c*B'| ≤ εr) (hs : |F-c*G| ≤ εs) (hc : |σ| ≤ εc)
    (hz : |G*A-F*B-H*σ| ≤ εz)
    (hz' : |G'*A+G*A'-F'*B-F*B'-H'*σ| ≤ εz') :
    |F'*G-F*G'| ≤ (U^2*(εr+εs+2*εc)+U*(εz'+εz))/β := by
  have h1 : |G^2*(A'-c*B')| ≤ U^2*εr := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg G) hG 2) hr (abs_nonneg _) (sq_nonneg U)
  have h2 : |G*B'*(F-c*G)| ≤ U^2*εs := by
    simp only [abs_mul]
    simpa only [pow_two] using
      mul_le_mul (mul_le_mul hG hB' (abs_nonneg _) hU) hs (abs_nonneg _) (mul_nonneg hU hU)
  have h3 : |(G'*H-G*H')*σ| ≤ 2*U^2*εc := by
    have hh : |G'*H-G*H'| ≤ 2*U^2 := calc
      _ ≤ |G'*H|+|G*H'| := abs_sub _ _
      _ = |G'| * |H|+|G| * |H'| := by rw [abs_mul, abs_mul]
      _ ≤ U*U+U*U := add_le_add (mul_le_mul hG' hH (abs_nonneg _) hU)
        (mul_le_mul hG hH' (abs_nonneg _) hU)
      _ = _ := by ring
    rw [abs_mul]
    exact mul_le_mul hh hc (abs_nonneg _) (by positivity)
  have h4 : |G*(G'*A+G*A'-F'*B-F*B'-H'*σ)| ≤ U*εz' := by
    rw [abs_mul]
    exact mul_le_mul hG hz' (abs_nonneg _) hU
  have h5 : |G'*(G*A-F*B-H*σ)| ≤ U*εz := by
    rw [abs_mul]
    exact mul_le_mul hG' hz (abs_nonneg _) hU
  have hprod : |(F'*G-F*G')*B| ≤ U^2*(εr+εs+2*εc)+U*(εz'+εz) := by
    rw [pencil_wronskian_algebra A A' B B' F F' G G' H H' c σ]
    calc
      _ ≤ |G^2*(A'-c*B')-G*B'*(F-c*G)+(G'*H-G*H')*σ-
          G*(G'*A+G*A'-F'*B-F*B'-H'*σ)|+|G'*(G*A-F*B-H*σ)| := abs_add_le _ _
      _ ≤ (|G^2*(A'-c*B')-G*B'*(F-c*G)+(G'*H-G*H')*σ|+
          |G*(G'*A+G*A'-F'*B-F*B'-H'*σ)|)+|G'*(G*A-F*B-H*σ)| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((|G^2*(A'-c*B')-G*B'*(F-c*G)|+|(G'*H-G*H')*σ|)+
          |G*(G'*A+G*A'-F'*B-F*B'-H'*σ)|)+|G'*(G*A-F*B-H*σ)| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ (((|G^2*(A'-c*B')|+|G*B'*(F-c*G)|)+|(G'*H-G*H')*σ|)+
          |G*(G'*A+G*A'-F'*B-F*B'-H'*σ)|)+|G'*(G*A-F*B-H*σ)| :=
        add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
      _ ≤ (((U^2*εr+U^2*εs)+2*U^2*εc)+U*εz')+U*εz :=
        add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
      _ = _ := by ring
  apply (le_div_iff₀ hβ).mpr
  calc
    _ ≤ |F'*G-F*G'| * |B| := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ = |(F'*G-F*G')*B| := (abs_mul _ _).symm
    _ ≤ _ := hprod

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
