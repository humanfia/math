import Submission.Obl.Root.SmoothFamilyNormalization

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ContDiff Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential DensityLone

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma normalizedPotential_one {V : E → ℝ} (hV : Regular V) : normalizedPotential V 1 = V := by
  have hm : (∫ x, Real.exp (-V x)) = 1 := hV.2.2.1
  funext x
  simp [normalizedPotential, potential, hm]

/-- The full normalization conclusion, with smooth transport existence and
contraction isolated in the family input. -/
theorem normalized_transport_of_smooth_family [Nonempty (Fin m)]
    {V : E → ℝ} (hV : Regular V) (S : SmoothAffineTransportFamily V) :
    ∃ W φ : E → ℝ, ∃ A : E → Mat, ∃ L : E ≃ₗ[ℝ] E,
      Regular W ∧ NormalizedGaussianTransport W φ A ∧
      (∀ x y : E, inner ℝ x (L y) = inner ℝ (L x) y) ∧
      (∀ x : E, x ≠ 0 → 0 < inner ℝ x (L x)) ∧
      (∀ x : E, W x = V (L.symm x) + Real.log |LinearMap.det L.toLinearMap|) ∧
      entropy (density W) - Real.log (Submission.Obl.Entropy__smooth_approximation.covariance (density W)).det / 2 =
        entropy (density V) - Real.log (Submission.Obl.Entropy__smooth_approximation.covariance (density V)).det / 2 := by
  obtain ⟨P, hP⟩ := S.exists_normalization_zero hV
  let L := positiveMatrixEquiv P
  let W := AffinePotential.transform V L 0
  have he : affinePotential V 1 L 0 = W := by
    unfold affinePotential W AffinePotential.transform
    rw [normalizedPotential_one hV]
  obtain ⟨A, hA⟩ := S.normalized_of_zero (⟨1, by simp⟩, P) hP
  change NormalizedGaussianTransport (affinePotential V 1 L 0) _ A at hA
  rw [he] at hA
  have hp := Matrix.isPositive_toEuclideanLin_iff.2 P.property.posSemidef
  have hL (x : E) : L x = Matrix.toEuclideanCLM (𝕜 := ℝ) (P.val : Mat) x :=
    congrArg (fun f : E →L[ℝ] E => f x) (positiveMatrixEquiv_clm P)
  refine ⟨W, S.potential (⟨1, by simp⟩, P), A, L.toLinearEquiv,
    AffinePotential.regular_transform hV L 0, hA, ?_, ?_, ?_, ?_⟩
  · intro x y
    change inner ℝ x (L y) = inner ℝ (L x) y
    rw [hL, hL]
    exact (hp.isSymmetric x y).symm
  · intro x hx
    change 0 < inner ℝ x (L x)
    rw [hL, Matrix.inner_toEuclideanCLM]
    apply P.property.dotProduct_mulVec_pos
    intro heq
    apply hx
    ext i
    exact congrFun heq i
  · intro x
    simp only [W, AffinePotential.transform, sub_zero]
    rfl
  · have hd : density W = affineDensity L 0 (density V) := AffinePotential.density_transform V L 0
    rw [hd]
    exact entropy_deficit_affineDensity L 0 (fun _ => (Real.exp_pos _).le)
      hV.2.1 hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2

end Submission.Obl.Root
