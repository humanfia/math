import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_lift_cone_blowup.Calculus

/-! Adapted from this LOT tree, obligation o004, session x0012,
branch x0012, commit b4ab018, Submission/Obl/iharm_c1alpha_of_liouville/Viscosity.lean. -/

/-!
# Infinity-harmonic functions on inner product spaces (viscosity sense)

`IsIHSub Ω w`: every `C²` upper test at a point of `Ω` has nonnegative infinity Laplacian;
`IsIH Ω w`: `w` is continuous on `Ω`, and `w` and `-w` are subsolutions. On
`EuclideanSpace ℝ (Fin d)` this is `ChallengeDeps`' `IsInfinityHarmonic` (`isInfinityHarmonic_iff`).

Also: the subsolution inequality at a local maximum of `w - φ`, and the pullback of sub- and
solutions by similarities `y ↦ c • Q y + b` with a positive affine change of values (NOTES §8 H4,
for the infinity Laplacian).
-/

namespace Submission.Obl.iharm_lift_cone_blowup

open Filter Topology Set Metric InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `w` is a viscosity subsolution of `Δ∞ w ≥ 0` on `Ω`: every `C²` upper test at a point of
`Ω` has nonnegative infinity Laplacian there. -/
def IsIHSub (Ω : Set E) (w : E → ℝ) : Prop :=
  ∀ z ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ z → φ z = w z → (∀ᶠ y in 𝓝 z, w y ≤ φ y) →
    0 ≤ fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z)

/-- `w` is infinity-harmonic on `Ω` (viscosity sense): continuous, a subsolution, and `-w` is
a subsolution. -/
def IsIH (Ω : Set E) (w : E → ℝ) : Prop :=
  ContinuousOn w Ω ∧ IsIHSub Ω w ∧ IsIHSub Ω (fun y => -w y)

theorem fderiv_fderiv_neg (φ : E → ℝ) (z : E) :
    fderiv ℝ (fderiv ℝ (fun y => -φ y)) z = -fderiv ℝ (fderiv ℝ φ) z := by
  have : fderiv ℝ (fun y => -φ y) = fun y => -fderiv ℝ φ y := by
    funext y; exact fderiv_fun_neg
  rw [this]
  exact fderiv_fun_neg

theorem gradient_fun_neg (φ : E → ℝ) (z : E) : gradient (fun y => -φ y) z = -gradient φ z := by
  simp only [gradient, fderiv_fun_neg, map_neg]

/-- The infinity Laplacian of `-φ` is minus that of `φ`. -/
theorem infLap_neg (φ : E → ℝ) (z : E) :
    fderiv ℝ (fderiv ℝ (fun y => -φ y)) z (gradient (fun y => -φ y) z)
        (gradient (fun y => -φ y) z) =
      -fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z) := by
  rw [fderiv_fderiv_neg, gradient_fun_neg]
  simp

/-- Supersolution form of the second half of `IsIH`. -/
theorem IsIH.super {Ω : Set E} {w : E → ℝ} (hw : IsIH Ω w) {z : E} (hz : z ∈ Ω) {φ : E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ z) (hφz : φ z = w z) (hle : ∀ᶠ y in 𝓝 z, φ y ≤ w y) :
    fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z) ≤ 0 := by
  have h := hw.2.2 z hz (fun y => -φ y) hφ.neg (by simp [hφz])
    (by filter_upwards [hle] with y hy; linarith)
  rw [infLap_neg] at h
  linarith

theorem IsIH.of_super {Ω : Set E} {w : E → ℝ} (hc : ContinuousOn w Ω) (hsub : IsIHSub Ω w)
    (hsup : ∀ z ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ z → φ z = w z → (∀ᶠ y in 𝓝 z, φ y ≤ w y) →
      fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z) ≤ 0) : IsIH Ω w := by
  refine ⟨hc, hsub, ?_⟩
  intro z hz φ hφ hφz hle
  have h := hsup z hz (fun y => -φ y) hφ.neg (by simp [hφz])
    (by filter_upwards [hle] with y hy; linarith)
  rw [infLap_neg] at h
  linarith

theorem isInfinityHarmonic_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : IsInfinityHarmonic Ω u ↔ IsIH Ω u := by
  constructor
  · rintro ⟨hc, h⟩
    refine IsIH.of_super hc (fun z hz φ hφ hφz hle => (h z hz φ hφ hφz).1 hle)
      (fun z hz φ hφ hφz hle => (h z hz φ hφ hφz).2 hle)
  · intro hw
    exact ⟨hw.1, fun z hz φ hφ hφz => ⟨fun hle => hw.2.1 z hz φ hφ hφz hle,
      fun hle => hw.super hz hφ hφz hle⟩⟩

/-- The subsolution inequality at a local maximum of `w - φ`. -/
theorem IsIHSub.of_localMax {Ω : Set E} {w : E → ℝ} (hw : IsIHSub Ω w) {z : E} (hz : z ∈ Ω)
    {φ : E → ℝ} (hφ : ContDiffAt ℝ 2 φ z) (hmax : ∀ᶠ y in 𝓝 z, w y - φ y ≤ w z - φ z) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) z (gradient φ z) (gradient φ z) := by
  have h := hw z hz (fun y => φ y + (w z - φ z)) (hφ.add contDiffAt_const) (by ring)
    (by filter_upwards [hmax] with y hy; linarith)
  have h1 : fderiv ℝ (fun y => φ y + (w z - φ z)) = fderiv ℝ φ := by
    funext y; exact fderiv_add_const _
  simpa [gradient, h1] using h

omit [CompleteSpace E] in
theorem hasFDerivAt_similarity (φ : E → ℝ) (Q : F ≃ₗᵢ[ℝ] E) (c a : ℝ) (b : E) (k : ℝ) {y₀ : F}
    (hφ : DifferentiableAt ℝ φ (c • Q y₀ + b)) :
    HasFDerivAt (fun y => a * φ (c • Q y + b) + k)
      (a • ((fderiv ℝ φ (c • Q y₀ + b)).comp (c • (Q : F →L[ℝ] E)))) y₀ := by
  have hA : HasFDerivAt (fun y : F => c • Q y + b) (c • (Q : F →L[ℝ] E)) y₀ := by
    have h1 : HasFDerivAt (fun y : F => (c • (Q : F →L[ℝ] E)) y) (c • (Q : F →L[ℝ] E)) y₀ :=
      (c • (Q : F →L[ℝ] E)).hasFDerivAt
    simpa using h1.add_const b
  have h2 := (hφ.hasFDerivAt.comp y₀ hA).const_mul a
  simpa using h2.add_const k

omit [CompleteSpace E] [CompleteSpace F] in
theorem contDiffAt_similarity {φ : E → ℝ} (Q : F ≃ₗᵢ[ℝ] E) (c a : ℝ) (b : E) (k : ℝ) {y₀ : F}
    (hφ : ContDiffAt ℝ 2 φ (c • Q y₀ + b)) :
    ContDiffAt ℝ 2 (fun y => a * φ (c • Q y + b) + k) y₀ := by
  have hA : ContDiff ℝ 2 (fun y : F => c • Q y + b) := by
    have : ContDiff ℝ 2 (fun y : F => (c • (Q : F →L[ℝ] E)) y) := (c • (Q : F →L[ℝ] E)).contDiff
    simpa using this.add contDiff_const
  exact (contDiffAt_const.mul (hφ.comp y₀ hA.contDiffAt)).add contDiffAt_const

theorem gradient_similarity {φ : E → ℝ} (Q : F ≃ₗᵢ[ℝ] E) (c a : ℝ) (b : E) (k : ℝ) {y₀ : F}
    (hφ : DifferentiableAt ℝ φ (c • Q y₀ + b)) :
    gradient (fun y => a * φ (c • Q y + b) + k) y₀ =
      (a * c) • Q.symm (gradient φ (c • Q y₀ + b)) := by
  have h := hasFDerivAt_similarity φ Q c a b k hφ
  have hg : HasGradientAt (fun y => a * φ (c • Q y + b) + k)
      ((a * c) • Q.symm (gradient φ (c • Q y₀ + b))) y₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    ext v
    have e1 : inner ℝ ((a * c) • Q.symm (gradient φ (c • Q y₀ + b))) v
        = (a * c) * inner ℝ (gradient φ (c • Q y₀ + b)) (Q v) := by
      rw [real_inner_smul_left, ← Q.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    have e2 : inner ℝ (gradient φ (c • Q y₀ + b)) (Q v) = fderiv ℝ φ (c • Q y₀ + b) (Q v) := by
      simp [gradient, toDual_symm_apply]
    rw [toDual_apply_apply, e1, e2]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, map_smul,
      ContinuousLinearMap.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [mul_assoc]
    rfl
  exact hg.gradient

omit [CompleteSpace E] [CompleteSpace F] in
theorem hessian_similarity {φ : E → ℝ} (Q : F ≃ₗᵢ[ℝ] E) {c : ℝ} (a : ℝ) (b : E) (k : ℝ) {y₀ : F}
    (hφ : ContDiffAt ℝ 2 φ (c • Q y₀ + b)) (v : F) :
    fderiv ℝ (fderiv ℝ (fun y => a * φ (c • Q y + b) + k)) y₀ v v =
      a * c ^ 2 * fderiv ℝ (fderiv ℝ φ) (c • Q y₀ + b) (Q v) (Q v) := by
  set x₀ := c • Q y₀ + b
  obtain ⟨h1, h2⟩ := line_derivs hφ (Q v)
  have hψ := contDiffAt_similarity Q c a b k hφ
  have hcτ : Tendsto (fun τ : ℝ => c * τ) (𝓝 0) (𝓝 0) := by
    have : Continuous fun τ : ℝ => c * τ := by fun_prop
    simpa using this.tendsto 0
  refine hessian_eq_of_line hψ (f := fun τ => a * φ (x₀ + (c * τ) • Q v) + k)
    (g := fun τ => a * (fderiv ℝ φ (x₀ + (c * τ) • Q v) (Q v) * c)) ?_ ?_ ?_
  · refine Eventually.of_forall fun τ => ?_
    simp only [x₀, map_add, map_smul, smul_add, smul_smul]
    congr 2
    abel_nf
  · filter_upwards [hcτ.eventually h1] with τ hτ
    have h3 : HasDerivAt (fun τ : ℝ => c * τ) c τ := by
      simpa using (hasDerivAt_id τ).const_mul c
    have h4 := hτ.comp τ h3
    exact (h4.const_mul a).add_const k
  · have h3 : HasDerivAt (fun τ : ℝ => c * τ) c 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul c
    have h2' : HasDerivAt (fun τ : ℝ => fderiv ℝ φ (x₀ + τ • Q v) (Q v))
        (fderiv ℝ (fderiv ℝ φ) x₀ (Q v) (Q v)) (c * 0) := by simpa using h2
    have h4 := ((h2'.comp 0 h3).mul_const c).const_mul a
    have h5 : a * (fderiv ℝ (fderiv ℝ φ) x₀ (Q v) (Q v) * c * c) =
        a * c ^ 2 * fderiv ℝ (fderiv ℝ φ) x₀ (Q v) (Q v) := by ring
    rw [h5] at h4
    exact h4


/-- Pullback of a subsolution by a similarity `y ↦ c • Q y + b` of the domain and a positive
affine change `s ↦ a * s + k` of the values. -/
theorem IsIHSub.comp_similarity {Ω : Set E} {w : E → ℝ} (hw : IsIHSub Ω w) (Q : F ≃ₗᵢ[ℝ] E)
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (b : E) (k : ℝ) :
    IsIHSub {y | c • Q y + b ∈ Ω} (fun y => a * w (c • Q y + b) + k) := by
  intro y₀ hy₀ φ' hφ' hφ'0 hle
  set x₀ := c • Q y₀ + b with hx₀
  set Ainv : E → F := fun x => Q.symm (c⁻¹ • (x - b)) with hAinv_def
  have hAinv : ∀ y, Ainv (c • Q y + b) = y := by
    intro y; simp [Ainv, smul_smul, inv_mul_cancel₀ hc.ne']
  have hA : ∀ x, c • Q (Ainv x) + b = x := by
    intro x; simp [Ainv, smul_smul, mul_inv_cancel₀ hc.ne']
  set φ : E → ℝ := fun x => a⁻¹ * (φ' (Ainv x) - k) with hφ_def
  have hφφ' : φ' = fun y => a * φ (c • Q y + b) + k := by
    funext y; simp only [φ, hAinv]; field_simp; ring
  have hAinv_cd : ContDiff ℝ 2 Ainv := by
    have h1 : ContDiff ℝ 2 (fun x : E => c⁻¹ • (x - b)) := by fun_prop
    exact (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp h1
  have hy0 : Ainv x₀ = y₀ := hAinv y₀
  have hφ : ContDiffAt ℝ 2 φ x₀ := by
    have : ContDiffAt ℝ 2 φ' (Ainv x₀) := by rw [hy0]; exact hφ'
    exact contDiffAt_const.mul ((this.comp x₀ hAinv_cd.contDiffAt).sub contDiffAt_const)
  have hφx₀ : φ x₀ = w x₀ := by
    simp only [φ, hy0, hφ'0]; field_simp; ring
  have hle' : ∀ᶠ x in 𝓝 x₀, w x ≤ φ x := by
    have := hAinv_cd.continuous.tendsto x₀
    rw [hy0] at this
    filter_upwards [this.eventually hle] with x hx
    simp only [hA] at hx
    simp only [φ]
    rw [le_inv_mul_iff₀ ha]
    linarith
  have hmain := hw x₀ hy₀ φ hφ hφx₀ hle'
  have hd : DifferentiableAt ℝ φ x₀ := hφ.differentiableAt (by simp)
  rw [hφφ', gradient_similarity Q c a b k hd, hessian_similarity Q a b k hφ]
  simp only [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, map_smul,
    smul_apply, smul_eq_mul]
  have : 0 ≤ a * c ^ 2 * ((a * c) * ((a * c) *
      fderiv ℝ (fderiv ℝ φ) x₀ (gradient φ x₀) (gradient φ x₀))) := by
    have : 0 ≤ a * c ^ 2 * ((a * c) * (a * c)) := by positivity
    nlinarith
  linarith

/-- Pullback of an infinity-harmonic function by a similarity and a positive affine change of
values. -/
theorem IsIH.comp_similarity {Ω : Set E} {w : E → ℝ} (hw : IsIH Ω w) (Q : F ≃ₗᵢ[ℝ] E)
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (b : E) (k : ℝ) :
    IsIH {y | c • Q y + b ∈ Ω} (fun y => a * w (c • Q y + b) + k) := by
  refine ⟨?_, hw.2.1.comp_similarity Q hc ha b k, ?_⟩
  · have hA : Continuous fun y : F => c • Q y + b := by fun_prop
    exact (continuousOn_const.mul (hw.1.comp hA.continuousOn (fun y hy => hy))).add
      continuousOn_const
  · have := hw.2.2.comp_similarity Q hc ha b (-k)
    convert this using 2 with y
    ring

end Submission.Obl.iharm_lift_cone_blowup
