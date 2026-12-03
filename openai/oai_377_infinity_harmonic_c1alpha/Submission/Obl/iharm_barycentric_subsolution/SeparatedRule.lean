import Submission.Obl.iharm_barycentric_subsolution.Synchronization
import Submission.Obl.iharm_barycentric_subsolution.Defs
import Submission.Lib.IHarmTransform
import Submission.Obl.iharm_sum_regularization.Perturbation

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

open Submission.Seed.IHarm Submission.Lib.IHarmTransform Sync

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a separated-time maximum, SR gives the common-time test inequality. -/
lemma separated_sum_rule (hSR : SumRule)
    (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ)
    (hd : ∀ L, d L = ((InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1))
    (f : E × ℝ → ℝ) (hf : Continuous f) (hsub : IsDirSubsolution d Set.univ f)
    {n : ℕ} (hn : n ≠ 0) (θ : Fin n → ℝ) (hθ : ∀ i, 0 < θ i) (lam : ℝ)
    (Φ : (Fin n → E) × ℝ → ℝ) (Z : Fin n → E × ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ (commonProjection n Z))
    (hmax : ∀ᶠ W in 𝓝 Z, (∑ i, θ i * f (W i)) - separatedTest lam Φ W ≤
      (∑ i, θ i * f (Z i)) - separatedTest lam Φ Z) :
    0 ≤ fderiv ℝ (fderiv ℝ Φ) (commonProjection n Z)
      (commonDir θ (fderiv ℝ Φ (commonProjection n Z)))
      (commonDir θ (fderiv ℝ Φ (commonProjection n Z))) := by
  have hdcont : Continuous d := by
    have heq : d = fun L => ((InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ)) := funext hd
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (continuous_id.clm_comp continuous_const)).prodMk continuous_const
  have hsg (i : Fin n) : IsDirSubsolution (fun L => d ((θ i)⁻¹ • L)) Set.univ
      (fun w => θ i * f w) := by
    simpa only [smul_eq_mul] using dirSubsolution_pos_smul hsub (hθ i)
  have hξ (i : Fin n) : Continuous (fun L : (E × ℝ) →L[ℝ] ℝ => d ((θ i)⁻¹ • L)) := by
    apply hdcont.comp
    fun_prop
  have hΨ : ContDiffAt ℝ 2 (separatedTest lam Φ) Z := separatedTest_contDiffAt lam Z hΦ
  have hs := hSR (E × ℝ) n (fun _ => Set.univ) (fun i w => θ i * f w)
    (fun i L => d ((θ i)⁻¹ • L)) (separatedTest lam Φ) Z (fun _ => 1)
    (fun _ => isOpen_univ) (fun _ => (continuous_const.mul hf).continuousOn)
    hξ hsg
    (fun _ => Set.mem_univ _) hΨ hmax
  simp only [one_smul] at hs
  have hpartial (i : Fin n) :
      (fderiv ℝ (fun w => separatedTest lam Φ (Function.update Z i w)) (Z i)).comp
          (ContinuousLinearMap.inl ℝ E ℝ) =
        (fderiv ℝ Φ (commonProjection n Z)).comp (spatialInclusion i) := by
    rw [Submission.Obl.iharm_sum_regularization.partial_fderiv_eq
      (hΨ.differentiableAt (by norm_num)) i]
    have hi :
        (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E × ℝ)))).comp
          (ContinuousLinearMap.inl ℝ E ℝ) = separateSpatialInclusion i := by
      apply ContinuousLinearMap.ext
      intro v
      funext j
      by_cases hji : j = i <;> simp [separateSpatialInclusion, hji]
    rw [ContinuousLinearMap.comp_assoc, hi]
    exact separatedTest_spatialCovector lam Z hΦ i
  let q : Fin n → E := (commonDir θ (fderiv ℝ Φ (commonProjection n Z))).1
  have hdir : (fun i => d ((θ i)⁻¹ •
      fderiv ℝ (fun w => separatedTest lam Φ (Function.update Z i w)) (Z i))) =
      fun i => (q i, (1 : ℝ)) := by
    funext i
    rw [hd]
    simp only [ContinuousLinearMap.smul_comp, map_smul, hpartial, q, commonDir]
  rw [hdir, separatedTest_hessian_direction hn lam Z hΦ q] at hs
  exact hs

end Submission.Obl.iharm_barycentric_subsolution
