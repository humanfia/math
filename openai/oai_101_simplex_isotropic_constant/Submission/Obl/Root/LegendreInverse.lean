import Submission.Obl.Root.GlobalInverse
import Submission.Obl.Root.HessianGradient
import Submission.Obl.Root.FenchelBasic

open Set
open scoped ContDiff NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.LegendreInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def potential (φ : E → ℝ) (e : E ≃ₜ E) (y : E) : ℝ :=
  inner ℝ (e.symm y) y - φ (e.symm y)

/-- The inverse gradient is the gradient of the classical Legendre expression. -/
theorem gradient_potential {φ : E → ℝ} (hφ : Differentiable ℝ φ) (e : E ≃ₜ E)
    (he : ∀ x, gradient φ x = e x) (hg : Differentiable ℝ e.symm) (y : E) :
    gradient (potential φ e) y = e.symm y := by
  have hder := (((hg y).hasFDerivAt.inner ℝ (hasFDerivAt_id y)).sub
    ((hφ _).hasFDerivAt.comp y (hg y).hasFDerivAt)).fderiv
  simp only [Pi.sub_def, Function.comp_def, id_eq] at hder
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient]
  change fderiv ℝ (fun z => inner ℝ (e.symm z) z - φ (e.symm z)) y = _
  rw [hder]
  ext v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [← inner_gradient_left, he, e.apply_symm_apply]
  simp [real_inner_comm]

theorem contDiff_potential {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : E ≃ₜ E)
    (hg : ContDiff ℝ ∞ e.symm) : ContDiff ℝ ∞ (potential φ e) :=
  (hg.inner ℝ contDiff_id).sub (hφ.comp hg)

/-- Smoothness of the gradient needed by the global inverse theorem. -/
theorem contDiff_gradient {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (by simp))

/-- Coarse positive Hessian bounds give a smooth gradient homeomorphism and its potential. -/
theorem exists_inverse_potential {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v) :
    ∃ (e : E ≃ₜ E) (ψ : E → ℝ),
      (∀ x, e x = gradient φ x) ∧ ContDiff ℝ ∞ e.symm ∧ ContDiff ℝ ∞ ψ ∧
      (∀ y, gradient ψ y = e.symm y) := by
  have hgc := contDiff_gradient hφ
  have hl : ∀ x v, c * ‖v‖ ^ 2 ≤ inner ℝ v (fderiv ℝ (gradient φ) x v) := by
    intro x v
    rw [real_inner_comm, HessianGradient.inner_derivative (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))]
    exact hlower x v
  let e := GlobalInverse.globalHomeomorph (hgc.of_le (by simp)) hc hl
  have hg : ContDiff ℝ ∞ e.symm := GlobalInverse.contDiff_globalHomeomorph_symm hgc hc hl
  refine ⟨e, potential φ e, fun x => rfl, hg, contDiff_potential hφ e hg, ?_⟩
  intro y
  exact gradient_potential (hφ.differentiable (by simp)) e (fun x => rfl)
    (hg.differentiable (by simp)) y

/-- The Legendre expression has a supporting affine function at each point. -/
theorem potential_support {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hcφ : ConvexOn ℝ univ φ) (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x)
    (y z : E) :
    potential φ e y + inner ℝ (e.symm y) (z - y) ≤ potential φ e z := by
  have ht := convex_gradient_tangent hcφ (hφ (e.symm z)) (e.symm y)
  rw [he, e.apply_symm_apply, inner_sub_right] at ht
  simp only [potential, inner_sub_right]
  linarith [real_inner_comm z (e.symm y), real_inner_comm z (e.symm z)]

/-- Inverting a convex gradient preserves the existence of a convex potential. -/
theorem convex_potential {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hcφ : ConvexOn ℝ univ φ) (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) :
    ConvexOn ℝ univ (potential φ e) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  let w := a • y + b • z
  have hy := mul_le_mul_of_nonneg_left (potential_support hφ hcφ e he w y) ha
  have hz := mul_le_mul_of_nonneg_left (potential_support hφ hcφ e he w z) hb
  have hs : a * inner ℝ (e.symm w) (y - w) +
      b * inner ℝ (e.symm w) (z - w) = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right]
    have hv : a • (y - w) + b • (z - w) = 0 := by
      calc
        a • (y - w) + b • (z - w) = a • y + b • z - (a + b) • w := by module
        _ = 0 := by rw [hab, one_smul]; exact sub_self w
    rw [hv, inner_zero_right]
  change potential φ e w ≤ a * potential φ e y + b * potential φ e z
  have hw : (a + b) * potential φ e w = potential φ e w := by rw [hab, one_mul]
  nlinarith

/-- Differentiating the inverse identities gives inverse derivative operators. -/
theorem derivative_inverse {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : Differentiable ℝ e.symm)
    (y : E) :
    (fderiv ℝ (gradient φ) (e.symm y)).comp (fderiv ℝ e.symm y) =
      ContinuousLinearMap.id ℝ E := by
  have hid : (fun z => gradient φ (e.symm z)) = id := by
    funext z
    simp [he]
  have hh := (((contDiff_gradient hφ).differentiable (by simp) (e.symm y)).hasFDerivAt.comp
    y (hg y).hasFDerivAt).fderiv
  simpa only [Function.comp_def, hid, fderiv_id] using hh.symm

/-- The Hessian of the inverse potential equals the quadratic form of the inverse derivative. -/
theorem hessian_inverse {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : ContDiff ℝ ∞ e.symm)
    (y u v : E) :
    fderiv ℝ (fderiv ℝ (potential φ e)) y u v = inner ℝ (fderiv ℝ e.symm y u) v := by
  rw [← HessianGradient.inner_derivative
    ((contDiff_potential hφ e hg).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))]
  have hh : gradient (potential φ e) = e.symm := funext
    (gradient_potential (hφ.differentiable (by simp)) e he (hg.differentiable (by simp)))
  rw [hh]

/-- Coarse ellipticity is preserved under the Legendre transform. -/
theorem hessian_bounds {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) (hg : ContDiff ℝ ∞ e.symm)
    {c : ℝ} (hc : 0 < c) {L : ℝ≥0}
    (hlo : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hLip : LipschitzWith L (gradient φ)) (y v : E) :
    c / ((L : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (potential φ e)) y v v ∧
      fderiv ℝ (fderiv ℝ (potential φ e)) y v v ≤ c⁻¹ * ‖v‖ ^ 2 := by
  let u := fderiv ℝ e.symm y v
  have hu : fderiv ℝ (gradient φ) (e.symm y) u = v :=
    congrArg (fun T : E →L[ℝ] E => T v)
      (derivative_inverse hφ e he (hg.differentiable (by simp)) y)
  have hq : c * ‖u‖ ^ 2 ≤ inner ℝ u v := by
    have hh := hlo (e.symm y) u
    rw [← HessianGradient.inner_derivative
      (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))), hu,
      real_inner_comm] at hh
    exact hh
  have hcauchy := real_inner_le_norm u v
  have hcu : c * ‖u‖ ≤ ‖v‖ := by
    by_cases hz : u = 0
    · simp [hz]
    · have hp := norm_pos_iff.mpr hz
      nlinarith
  have hLn : 0 < (L : ℝ) + 1 := by positivity
  have hnv : ‖v‖ ≤ ((L : ℝ) + 1) * ‖u‖ := by
    calc
      ‖v‖ = ‖fderiv ℝ (gradient φ) (e.symm y) u‖ := by rw [hu]
      _ ≤ ‖fderiv ℝ (gradient φ) (e.symm y)‖ * ‖u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _)
      _ ≤ ((L : ℝ) + 1) * ‖u‖ := by nlinarith [norm_nonneg u]
  have hsq : ‖v‖ ^ 2 ≤ ((L : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 := by
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg v)
      (mul_nonneg hLn.le (norm_nonneg u))).mpr hnv
  rw [hessian_inverse hφ e he hg]
  change c / ((L : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 ≤ inner ℝ u v ∧
    inner ℝ u v ≤ c⁻¹ * ‖v‖ ^ 2
  constructor
  · apply le_trans ?_ hq
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hLn)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
  · have huBound : ‖u‖ ≤ ‖v‖ / c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hcu)
    calc
      inner ℝ u v ≤ ‖u‖ * ‖v‖ := hcauchy
      _ ≤ (‖v‖ / c) * ‖v‖ := mul_le_mul_of_nonneg_right huBound (norm_nonneg v)
      _ = c⁻¹ * ‖v‖ ^ 2 := by ring

end Submission.Obl.Root.LegendreInverse
