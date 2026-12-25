import Submission.Obl.iharm_barycentric_subsolution.Defs

open Filter
open scoped Topology

namespace Submission.Obl.iharm_barycentric_subsolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}

lemma commonDir_continuous (θ : Fin n → ℝ) :
    Continuous (commonDir θ : (((Fin n → E) × ℝ) →L[ℝ] ℝ) → (Fin n → E) × ℝ) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact continuous_const.smul ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (continuous_id.clm_comp continuous_const))
  · exact continuous_const

/-- The common-time differential inequality passes to limits of contact points. -/
lemma common_hessian_continuousAt {Φ : (Fin n → E) × ℝ → ℝ}
    {Z : (Fin n → E) × ℝ} (hΦ : ContDiffAt ℝ 2 Φ Z) (θ : Fin n → ℝ) :
    ContinuousAt (fun W => fderiv ℝ (fderiv ℝ Φ) W
      (commonDir θ (fderiv ℝ Φ W)) (commonDir θ (fderiv ℝ Φ W))) Z := (by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ Φ) Z :=
    hΦ.fderiv_right (m := 1) (by norm_num)
  have h₂ : ContinuousAt (fderiv ℝ (fderiv ℝ Φ)) Z :=
    (h₁.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hD : ContinuousAt (fun W => commonDir θ (fderiv ℝ Φ W)) Z :=
    (commonDir_continuous (E := E) θ).continuousAt.comp h₁.continuousAt
  apply ContinuousAt.clm_apply
  · apply ContinuousAt.clm_apply
    · exact h₂
    · exact hD
  · exact hD
  )

end Submission.Obl.iharm_barycentric_subsolution
