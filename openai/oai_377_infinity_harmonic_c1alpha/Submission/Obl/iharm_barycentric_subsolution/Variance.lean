import Mathlib
import Submission.Lib.IHarmCalculus

open Filter
open scoped Topology BigOperators ContDiff

namespace Submission.Obl.iharm_barycentric_subsolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The weighted spatial mean, as a continuous linear map. -/
noncomputable def barycenter (θ : Fin n → ℝ) : (Fin n → E) →L[ℝ] E :=
  ∑ i, θ i • ContinuousLinearMap.proj i

@[simp] lemma barycenter_apply (θ : Fin n → ℝ) (Y : Fin n → E) :
    barycenter θ Y = ∑ i, θ i • Y i := by
  simp [barycenter]

/-- Include one spatial factor in the common-time product. -/
noncomputable def spatialInclusion (i : Fin n) : E →L[ℝ] ((Fin n → E) × ℝ) :=
  (ContinuousLinearMap.inl ℝ (Fin n → E) ℝ).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => E) i)

@[simp] lemma spatialInclusion_apply (i : Fin n) (v : E) :
    spatialInclusion i v = (Pi.single i v, 0) := rfl

/-- The linear map from a configuration and common time to its spacetime mean. -/
noncomputable def spacetimeMean (θ : Fin n → ℝ) :
    ((Fin n → E) × ℝ) →L[ℝ] E × ℝ :=
  (barycenter θ).prodMap (ContinuousLinearMap.id ℝ ℝ)

@[simp] lemma spacetimeMean_apply (θ : Fin n → ℝ) (Z : (Fin n → E) × ℝ) :
    spacetimeMean θ Z = (barycenter θ Z.1, Z.2) := rfl

/-- Weighted variance written as a difference of quadratic forms. -/
noncomputable def variance (θ : Fin n → ℝ) (Y : Fin n → E) : ℝ :=
  (∑ i, θ i * ‖Y i‖ ^ 2) - ‖barycenter θ Y‖ ^ 2

lemma sum_weighted_offset (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1) (Y : Fin n → E) :
    ∑ i, θ i • (Y i - barycenter θ Y) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ, one_smul,
    ← barycenter_apply, sub_self]

lemma variance_eq_sum (θ : Fin n → ℝ) (hθ : ∑ i, θ i = 1) (Y : Fin n → E) :
    variance θ Y = ∑ i, θ i * ‖Y i - barycenter θ Y‖ ^ 2 := by
  simp only [norm_sub_sq_real, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hi : (∑ i, θ i * inner ℝ (Y i) (barycenter θ Y)) = ‖barycenter θ Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (barycenter θ Y), barycenter_apply]
    simp only [sum_inner, real_inner_smul_left]
  rw [← Finset.sum_mul, hθ, one_mul]
  have htwo : (∑ i, θ i * (2 * inner ℝ (Y i) (barycenter θ Y))) =
      2 * ∑ i, θ i * inner ℝ (Y i) (barycenter θ Y) := by
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring
  rw [htwo, hi]
  dsimp [variance]
  ring

lemma variance_contDiff (θ : Fin n → ℝ) : ContDiff ℝ ∞ (variance θ : (Fin n → E) → ℝ) := by
  have hi (i : Fin n) : ContDiff ℝ ∞ (fun Y : Fin n → E => θ i * ‖Y i‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      (ContinuousLinearMap.proj i : (Fin n → E) →L[ℝ] E).contDiff)
  have hs : ContDiff ℝ ∞ (fun Y : Fin n → E => ∑ i, θ i * ‖Y i‖ ^ 2) :=
    ContDiff.sum (fun i _ => hi i)
  exact hs.sub ((contDiff_norm_sq ℝ).comp
    (barycenter θ : (Fin n → E) →L[ℝ] E).contDiff)

lemma barycenter_single (θ : Fin n → ℝ) (i : Fin n) (v : E) :
    barycenter θ (Pi.single i v) = θ i • v := by
  simp [barycenter_apply, Pi.single_apply]

/-- Differential of the variance, in its difference-of-quadratic-forms representation. -/
lemma variance_hasFDerivAt (θ : Fin n → ℝ) (Y : Fin n → E) :
    HasFDerivAt (variance θ)
      ((∑ i, θ i • (2 • (innerSL ℝ (Y i)).comp (ContinuousLinearMap.proj i))) -
        2 • (innerSL ℝ (barycenter θ Y)).comp (barycenter θ)) Y := by
  have hi (i : Fin n) : HasFDerivAt (fun Z : Fin n → E => θ i * ‖Z i‖ ^ 2)
      (θ i • (2 • (innerSL ℝ (Y i)).comp (ContinuousLinearMap.proj i))) Y :=
    ((ContinuousLinearMap.proj i : (Fin n → E) →L[ℝ] E).hasFDerivAt.norm_sq).const_mul (θ i)
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
  have hm : HasFDerivAt (fun Z : Fin n → E => ‖barycenter θ Z‖ ^ 2)
      (2 • (innerSL ℝ (barycenter θ Y)).comp (barycenter θ)) Y :=
    (barycenter θ : (Fin n → E) →L[ℝ] E).hasFDerivAt.norm_sq
  convert hs.sub hm using 1
  ext Z
  simp [variance, Finset.sum_apply]

lemma variance_fderiv_single (θ : Fin n → ℝ) (Y : Fin n → E) (i : Fin n) (v : E) :
    fderiv ℝ (variance θ) Y (Pi.single i v) =
      2 * θ i * inner ℝ (Y i - barycenter θ Y) v := by
  rw [(variance_hasFDerivAt θ Y).fderiv]
  simp only [sum_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, barycenter_single]
  rw [Finset.sum_eq_single i]
  · simp [inner_sub_left, real_inner_smul_right]
    ring
  · intro j _ hji
    simp [hji]
  · simp

end Submission.Obl.iharm_barycentric_subsolution
