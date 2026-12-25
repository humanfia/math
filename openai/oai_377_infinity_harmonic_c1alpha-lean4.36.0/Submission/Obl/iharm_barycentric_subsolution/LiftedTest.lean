import Submission.Obl.iharm_barycentric_subsolution.Variance

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Test function on configurations with one common time. -/
noncomputable def liftedTest (θ : Fin n → ℝ) (c : ℝ) (φ : E × ℝ → ℝ)
    (Z : (Fin n → E) × ℝ) : ℝ :=
  φ (spacetimeMean θ Z) + c * Z.2 + variance θ Z.1 / (2 * Z.2)

lemma liftedTest_contDiffAt (θ : Fin n → ℝ) (c : ℝ) {φ : E × ℝ → ℝ}
    (Z : (Fin n → E) × ℝ) (ht : Z.2 ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (spacetimeMean θ Z)) :
    ContDiffAt ℝ 2 (liftedTest θ c φ) Z := by
  have hv : ContDiffAt ℝ 2 (fun W : (Fin n → E) × ℝ => variance θ W.1) Z :=
    ((variance_contDiff θ).of_le (by norm_num)).contDiffAt.comp Z contDiffAt_fst
  exact ((hφ.comp Z (spacetimeMean θ : ((Fin n → E) × ℝ) →L[ℝ] E × ℝ).contDiff.contDiffAt).add
    (contDiffAt_const.mul contDiffAt_snd)).add
      (hv.div (contDiffAt_const.mul contDiffAt_snd) (mul_ne_zero two_ne_zero ht))

/-- Directions singled out by the spatial derivatives of the lifted test. -/
noncomputable def liftedVelocity (θ : Fin n → ℝ) (Y : Fin n → E) (t : ℝ) (p : E) :
    Fin n → E := fun i => p + t⁻¹ • (Y i - barycenter θ Y)

lemma barycenter_liftedVelocity (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1)
    (Y : Fin n → E) (t : ℝ) (p : E) :
    barycenter θ (liftedVelocity θ Y t p) = p := by
  rw [barycenter_apply]
  simp only [liftedVelocity, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hθ,
    one_smul]
  have heq : (∑ i, θ i • t⁻¹ • (Y i - barycenter θ Y)) =
      t⁻¹ • ∑ i, θ i • (Y i - barycenter θ Y) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  rw [heq, sum_weighted_offset θ hθ Y, smul_zero, add_zero]

lemma variance_affine_motion (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1)
    (Y : Fin n → E) (t h : ℝ) (p : E) :
    variance θ (Y + h • liftedVelocity θ Y t p) =
      (1 + h * t⁻¹) ^ 2 * variance θ Y := by
  rw [variance_eq_sum θ hθ, variance_eq_sum θ hθ, map_add, map_smul,
    barycenter_liftedVelocity θ hθ]
  have hi (i : Fin n) :
      (Y + h • liftedVelocity θ Y t p) i - (barycenter θ Y + h • p) =
        (1 + h * t⁻¹) • (Y i - barycenter θ Y) := by
    simp only [Pi.add_apply, Pi.smul_apply, liftedVelocity, smul_add, add_smul,
      one_smul, smul_smul]
    module
  simp_rw [hi, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The variance penalty is affine along the characteristic configuration motion. -/
lemma variance_penalty_affine_motion (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1)
    (Y : Fin n → E) (t h : ℝ) (ht : t ≠ 0) (hth : t + h ≠ 0) (p : E) :
    variance θ (Y + h • liftedVelocity θ Y t p) / (2 * (t + h)) =
      (t + h) * (variance θ Y / (2 * t ^ 2)) := (by
  rw [variance_affine_motion θ hθ]
  have key (V : ℝ) :
      (1 + h * t⁻¹) ^ 2 * V / (2 * (t + h)) =
        (t + h) * (V / (2 * t ^ 2)) := by
    field_simp [ht, hth] <;> ring
  exact key (variance θ Y)
  )

set_option maxHeartbeats 800000 in
lemma liftedTest_spatialCovector (θ : Fin n → ℝ) (c : ℝ) {φ : E × ℝ → ℝ}
    (Z : (Fin n → E) × ℝ) (ht : Z.2 ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (spacetimeMean θ Z)) (i : Fin n) :
    (fderiv ℝ (liftedTest θ c φ) Z).comp (spatialInclusion i) =
      θ i • (fderiv ℝ φ (spacetimeMean θ Z)).comp (ContinuousLinearMap.inl ℝ E ℝ) +
        (θ i / Z.2) • innerSL ℝ (Z.1 i - barycenter θ Z.1) := (by
  let A := spatialInclusion (E := E) i
  let g := fun x : E => Z + A x
  have hg : HasFDerivAt g A 0 := A.hasFDerivAt.const_add Z
  have hg0 : g 0 = Z := by simp [g]
  have hf : HasFDerivAt (liftedTest θ c φ) (fderiv ℝ (liftedTest θ c φ) Z) (g 0) := by
    rw [hg0]
    exact ((liftedTest_contDiffAt θ c Z ht hφ).differentiableAt (by norm_num)).hasFDerivAt
  have hd := hf.comp (0 : E) hg
  have hfst (W : (Fin n → E) × ℝ) :
      ContinuousLinearMap.fst ℝ (Fin n → E) ℝ W = W.1 := rfl
  have hm (v : E) : spacetimeMean θ (A v) =
      θ i • ContinuousLinearMap.inl ℝ E ℝ v := by
    simp only [A, spacetimeMean_apply, spatialInclusion_apply, barycenter_single,
      ContinuousLinearMap.inl_apply, Prod.smul_mk, smul_zero]
  have hp' : HasFDerivAt φ (fderiv ℝ φ (spacetimeMean θ Z)) (spacetimeMean θ (g 0)) := by
    rw [hg0]
    exact (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hp := hp'.comp (0 : E) ((spacetimeMean θ : ((Fin n → E) × ℝ) →L[ℝ] E × ℝ).hasFDerivAt.comp (0 : E) hg)
  have hv' : HasFDerivAt (variance θ) (fderiv ℝ (variance θ) Z.1) (g 0).1 := by
    rw [hg0]
    exact (((variance_contDiff θ).differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hv := hv'.comp (0 : E) ((ContinuousLinearMap.fst ℝ (Fin n → E) ℝ).hasFDerivAt.comp (0 : E) hg)
  have hr := (hp.add_const (c * Z.2)).add (hv.mul_const (2 * Z.2)⁻¹)
  have heq : liftedTest θ c φ ∘ g = fun x : E =>
      φ (spacetimeMean θ (g x)) + c * Z.2 + variance θ (g x).1 * (2 * Z.2)⁻¹ := by
    funext x
    have htime : (g x).2 = Z.2 := by simp [g, A, spatialInclusion_apply]
    simp only [Function.comp_apply, liftedTest, htime, div_eq_mul_inv]
  rw [heq] at hd
  refine (hd.unique hr).trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, hm, map_smul, hfst]
  simp only [A, spatialInclusion_apply, variance_fderiv_single, innerSL_apply_apply,
    smul_eq_mul]
  field_simp [ht] <;> ring
  )

end Submission.Obl.iharm_barycentric_subsolution
