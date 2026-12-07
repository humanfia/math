import Submission.Obl.iharm_barycentric_subsolution.LiftedTest
import Submission.Obl.iharm_barycentric_subsolution.Defs

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

open Submission.Lib.IHarmCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

lemma commonDir_liftedTest [CompleteSpace E] (θ : Fin n → ℝ) (hθ : ∀ i, θ i ≠ 0)
    (c : ℝ) {φ : E × ℝ → ℝ} (Z : (Fin n → E) × ℝ) (ht : Z.2 ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (spacetimeMean θ Z)) :
    commonDir θ (fderiv ℝ (liftedTest θ c φ) Z) =
      (liftedVelocity θ Z.1 Z.2 ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ φ (spacetimeMean θ Z)).comp (ContinuousLinearMap.inl ℝ E ℝ))), 1) := by
  have hd (v : E) : (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v :=
    (InnerProductSpace.toDual ℝ E).symm_apply_apply v
  apply Prod.ext
  · funext i
    change (θ i)⁻¹ • (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ (liftedTest θ c φ) Z).comp (spatialInclusion i)) = _
    rw [liftedTest_spatialCovector θ c Z ht hφ i]
    simp [map_add, map_smul, hd, smul_add, smul_smul, hθ i, liftedVelocity, div_eq_mul_inv]
  · rfl

/-- Adding an affine function leaves the second derivative unchanged. -/
lemma deriv2_add_affine {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) (a b : ℝ) :
    deriv (deriv (fun h => g h + a * h + b)) 0 = deriv (deriv g) 0 := by
  have heq : deriv (fun h => g h + a * h + b) =ᶠ[𝓝 0] fun h => deriv g h + a := by
    filter_upwards [hg.eventually (by norm_num)] with h hh
    rw [deriv_add_const, deriv_fun_add (hh.differentiableAt (by norm_num))
      (by fun_prop)]
    simp
  rw [heq.deriv_eq, deriv_add_const]

/-- The Hessian of the lifted test reduces to that of the original test. -/
lemma liftedTest_hessian (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1) (c : ℝ)
    {φ : E × ℝ → ℝ} (Z : (Fin n → E) × ℝ) (ht : Z.2 ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (spacetimeMean θ Z)) (p : E) :
    fderiv ℝ (fderiv ℝ (liftedTest θ c φ)) Z
      (liftedVelocity θ Z.1 Z.2 p, 1) (liftedVelocity θ Z.1 Z.2 p, 1) =
    fderiv ℝ (fderiv ℝ φ) (spacetimeMean θ Z) (p, 1) (p, 1) := by
  rw [← deriv2_affine_line Z _ (liftedTest_contDiffAt θ c Z ht hφ),
    ← deriv2_affine_line (spacetimeMean θ Z) (p, 1) hφ]
  have ht' : ∀ᶠ h : ℝ in 𝓝 0, Z.2 + h ≠ 0 := by
    have hc : ContinuousAt (fun h : ℝ => Z.2 + h) 0 := by fun_prop
    simpa using hc.eventually_ne (show Z.2 + 0 ≠ (0 : ℝ) by simpa using ht)
  have heq : (fun h : ℝ => liftedTest θ c φ
      (Z + h • (liftedVelocity θ Z.1 Z.2 p, (1 : ℝ)))) =ᶠ[𝓝 0]
      fun h => φ (spacetimeMean θ Z + h • (p, (1 : ℝ))) +
        (c + variance θ Z.1 / (2 * Z.2 ^ 2)) * h +
        (c * Z.2 + Z.2 * (variance θ Z.1 / (2 * Z.2 ^ 2))) := by
    filter_upwards [ht'] with h hh
    have hm : spacetimeMean θ (Z + h • (liftedVelocity θ Z.1 Z.2 p, (1 : ℝ))) =
        spacetimeMean θ Z + h • (p, (1 : ℝ)) := by
      have hv : spacetimeMean θ (liftedVelocity θ Z.1 Z.2 p, (1 : ℝ)) = (p, (1 : ℝ)) :=
        congrArg (fun q : E => (q, (1 : ℝ))) (barycenter_liftedVelocity θ hθ Z.1 Z.2 p)
      rw [map_add, map_smul, hv]
    dsimp only [liftedTest]
    rw [hm]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one]
    rw [variance_penalty_affine_motion θ hθ Z.1 Z.2 h ht hh p]
    ring
  rw [heq.deriv.deriv_eq]
  apply deriv2_add_affine
  have hl : ContDiffAt ℝ 2 (fun h : ℝ => spacetimeMean θ Z + h • (p, (1 : ℝ))) 0 := by
    fun_prop
  apply ContDiffAt.comp 0 (g := φ) (f := fun h : ℝ => spacetimeMean θ Z + h • (p, (1 : ℝ)))
  · simpa using hφ
  · exact hl

end Submission.Obl.iharm_barycentric_subsolution
