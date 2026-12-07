import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordinateCompatibility

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The endpoint term in the second energy variation, including variation
acceleration and the connection correction. -/
noncomputable def boundaryValue (G : F → F →L[ℝ] F →L[ℝ] ℝ)
    (Γ : F → F →L[ℝ] F →L[ℝ] F) (y T J B : ℝ → F) (t : ℝ) : ℝ :=
  G (y t) (B t + Γ (y t) (J t) (J t)) (T t)

/-- Along a geodesic, the boundary derivative is precisely the term left over
from the pointwise curvature identity. -/
theorem hasDerivAt_boundaryValue
    {G : F → F →L[ℝ] F →L[ℝ] ℝ} {Γ : F → F →L[ℝ] F →L[ℝ] F}
    {y T J B : ℝ → F} {W C : F} {t : ℝ}
    (hG : HasFDerivAt G (fderiv ℝ G (y t)) (y t))
    (hΓ : HasFDerivAt Γ (fderiv ℝ Γ (y t)) (y t))
    (hmetric : ∀ u v w, fderiv ℝ G (y t) u v w =
      G (y t) (Γ (y t) u v) w + G (y t) v (Γ (y t) u w))
    (hy : HasDerivAt y (T t) t)
    (hT : HasDerivAt T (-Γ (y t) (T t) (T t)) t)
    (hJ : HasDerivAt J W t) (hB : HasDerivAt B C t) :
    HasDerivAt (boundaryValue G Γ y T J B)
      (G (y t) (C + fderiv ℝ Γ (y t) (T t) (J t) (J t) +
        Γ (y t) W (J t) + Γ (y t) (J t) W +
        Γ (y t) (T t) (B t + Γ (y t) (J t) (J t))) (T t)) t := by
  have hΓJJ := ((hΓ.comp_hasDerivAt t hy).clm_apply hJ).clm_apply hJ
  have hb := hB.add hΓJJ
  have h := ((hG.comp_hasDerivAt t hy).clm_apply hb).clm_apply hT
  convert h using 1
  · funext s
    rfl
  · simp only [Function.comp_apply, Pi.add_apply, add_apply, map_add, map_neg, hmetric]
    ring

/-- Integration of the pointwise second-variation identity, retaining both
endpoint terms for cancellation between successive coordinate charts. -/
theorem integral_second_variation_with_boundary_of_continuousOn
    {H Q B D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : IntervalIntegrable H volume a b) (hQ : IntervalIntegrable Q volume a b)
    (hpoint : ∀ t ∈ Icc a b, H t = 2 * Q t + 2 * D t)
    (hBc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Ioo a b, HasDerivAt B (D t) t) :
    (∫ t in a..b, H t) = 2 * (∫ t in a..b, Q t) + 2 * (B b - B a) := by
  have hD : IntervalIntegrable D volume a b := by
    apply ((hH.sub (hQ.const_mul 2)).const_mul (1 / 2 : ℝ)).congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc ht
    have hh := hpoint t ht'
    dsimp only
    linarith
  have hFTC : (∫ t in a..b, D t) = B b - B a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hBc hB hD
  calc
    (∫ t in a..b, H t) = ∫ t in a..b, 2 * Q t + 2 * D t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hpoint t (by simpa only [uIcc_of_le hab] using ht)
    _ = 2 * (∫ t in a..b, Q t) + 2 * (∫ t in a..b, D t) := by
      rw [intervalIntegral.integral_add (hQ.const_mul 2) (hD.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = _ := by rw [hFTC]


/-- The closed-interval derivative version of the boundary formula. -/
theorem integral_second_variation_with_boundary
    {H Q B D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : IntervalIntegrable H volume a b) (hQ : IntervalIntegrable Q volume a b)
    (hpoint : ∀ t ∈ Icc a b, H t = 2 * Q t + 2 * D t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (D t) t) :
    (∫ t in a..b, H t) = 2 * (∫ t in a..b, Q t) + 2 * (B b - B a) :=
  integral_second_variation_with_boundary_of_continuousOn hab hH hQ hpoint
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => hB t (Ioo_subset_Icc_self ht))

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
