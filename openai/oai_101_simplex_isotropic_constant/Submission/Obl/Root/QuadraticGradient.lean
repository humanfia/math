import Submission.Obl.Root.GaussianTransportUnique

open InnerProductSpace Set MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def quadraticPotential (L : E →L[ℝ] E) (x : E) : ℝ := inner ℝ (L x) x / 2

lemma contDiff_quadraticPotential (L : E →L[ℝ] E) : ContDiff ℝ ∞ (quadraticPotential L) := by
  exact (L.contDiff.inner ℝ contDiff_id).div_const 2

lemma gradient_quadraticPotential (L : E →L[ℝ] E)
    (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) :
    gradient (quadraticPotential L) = L := by
  funext x
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((L.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  convert! hd using 1
  · funext z
    dsimp [quadraticPotential]
    ring
  · ext v
    change inner ℝ (L x) v = (1 / 2 : ℝ) * (inner ℝ (L x) v + inner ℝ (L v) x)
    rw [hL v x, real_inner_comm v (L x)]
    ring

lemma convexOn_quadraticPotential (L : E →L[ℝ] E)
    (hL : ∀ x, 0 ≤ inner ℝ (L x) x) : ConvexOn ℝ univ (quadraticPotential L) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := mul_nonneg (mul_nonneg ha hb) (hL (x - y))
  simp only [map_sub, inner_sub_left, inner_sub_right] at h
  simp only [quadraticPotential, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  have ha' := congrArg (fun t : ℝ => t * a * inner ℝ (L x) x) hab
  have hb' := congrArg (fun t : ℝ => t * b * inner ℝ (L y) y) hab
  nlinarith

/-- A convex-gradient Gaussian transport to a positive linear Gaussian image
is that linear map. -/
theorem gaussian_gradient_eq_linear_of_law {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0}
    (hφ : ContDiff ℝ 1 φ) (hcφ : ConvexOn ℝ univ φ)
    (hLip : LipschitzWith K (gradient φ))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ x y, inner ℝ (L x) y = inner ℝ x (L y))
    (hL0 : ∀ x, 0 ≤ inner ℝ (L x) x)
    (hmap : Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      Measure.map L (stdGaussian (EuclideanSpace ℝ (Fin m)))) : gradient φ = L := by
  have hg := gradient_quadraticPotential L hL
  have hLipL : LipschitzWith ‖L‖₊ (gradient (quadraticPotential L)) := by
    rw [hg]
    exact L.lipschitz
  have hm : Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      Measure.map (gradient (quadraticPotential L)) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rwa [hg]
  have he := gaussian_convex_transport_unique hφ
    ((contDiff_quadraticPotential L).of_le (by norm_num)) hcφ
    (convexOn_quadraticPotential L hL0) hLip hLipL hm
  rwa [hg] at he

end Submission.Obl.Root
