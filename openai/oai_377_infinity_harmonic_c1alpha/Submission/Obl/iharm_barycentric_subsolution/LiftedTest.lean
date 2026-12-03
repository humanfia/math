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
      (t + h) * (variance θ Y / (2 * t ^ 2)) := by
  rw [variance_affine_motion θ hθ]
  field_simp

/-- The spatial factor covectors of the lifted test. -/
lemma liftedTest_spatialCovector (θ : Fin n → ℝ) (c : ℝ) {φ : E × ℝ → ℝ}
    (Z : (Fin n → E) × ℝ) (ht : Z.2 ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ (spacetimeMean θ Z)) (i : Fin n) :
    (fderiv ℝ (liftedTest θ c φ) Z).comp (spatialInclusion i) =
      θ i • (fderiv ℝ φ (spacetimeMean θ Z)).comp (ContinuousLinearMap.inl ℝ E ℝ) +
        (θ i / Z.2) • innerSL ℝ (Z.1 i - barycenter θ Z.1) := by
  let S : E →L[ℝ] (Fin n → E) := ContinuousLinearMap.single ℝ (fun _ : Fin n => E) i
  let A : E →L[ℝ] E × ℝ := θ i • ContinuousLinearMap.inl ℝ E ℝ
  have hm (v : E) : spacetimeMean θ (spatialInclusion i v + Z) =
      A v + spacetimeMean θ Z := by
    simp only [spacetimeMean_apply, spatialInclusion_apply, map_add, barycenter_single,
      A, smul_apply, ContinuousLinearMap.inl_apply, Prod.smul_mk, smul_zero]
  have hp0 : HasFDerivAt φ (fderiv ℝ φ (spacetimeMean θ Z))
      (A 0 + spacetimeMean θ Z) := by
    simpa only [map_zero, zero_add] using (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hp := hp0.comp (0 : E) (A.hasFDerivAt.add_const (spacetimeMean θ Z))
  have hv0 : HasFDerivAt (variance θ) (fderiv ℝ (variance θ) Z.1) (S 0 + Z.1) := by
    simpa only [map_zero, zero_add] using
      (((variance_contDiff θ).differentiable (by norm_num)).differentiableAt
        (x := Z.1)).hasFDerivAt
  have hv := hv0.comp (0 : E) (S.hasFDerivAt.add_const Z.1)
  have hh : HasFDerivAt (fun v => liftedTest θ c φ (spatialInclusion i v + Z))
      ((fderiv ℝ φ (spacetimeMean θ Z)).comp A +
        (2 * Z.2)⁻¹ • (fderiv ℝ (variance θ) Z.1).comp S) 0 := by
    convert (hp.add_const (c * Z.2)).add (hv.const_mul (2 * Z.2)⁻¹) using 1
    ext v
    dsimp only [liftedTest]
    rw [hm]
    simp only [spatialInclusion_apply, Prod.fst_add, Prod.snd_add, zero_add,
      Pi.add_apply, Function.comp_def, S, ContinuousLinearMap.single_apply]
    ring
  have hf : fderiv ℝ (fun v => liftedTest θ c φ (spatialInclusion i v + Z)) 0 =
      (fderiv ℝ (liftedTest θ c φ) Z).comp (spatialInclusion i) := by
    simpa only [map_zero, zero_add] using
      Submission.Lib.IHarmCalculus.fderiv_affine_comp (φ := liftedTest θ c φ)
        (spatialInclusion i) Z (0 : E)
          (by simpa only [map_zero, zero_add] using
            (liftedTest_contDiffAt θ c Z ht hφ).differentiableAt (by norm_num))
  rw [← hf, hh.fderiv]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply, A, S, map_smul, smul_eq_mul, innerSL_apply_apply,
    variance_fderiv_single]
  field_simp

end Submission.Obl.iharm_barycentric_subsolution
