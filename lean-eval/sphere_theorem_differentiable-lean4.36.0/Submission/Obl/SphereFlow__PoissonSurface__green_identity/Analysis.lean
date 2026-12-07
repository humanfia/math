import Mathlib
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg

/-!
# Calculus lemmas on the chart target

* `chart_Q_deriv`: the derivative of the inverse metric `Q`;
* `chart_rho_deriv`: Jacobi's formula for the density `ρ` with `ρ² c² = det_e G`.
-/

open Set Filter ContinuousLinearMap Module
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The divergence of a vector field on `E`, computed in a basis. -/
noncomputable def divE {ι : Type*} [Fintype ι] (e : Basis ι ℝ E) (F : E → E) (y : E) : ℝ :=
  ∑ k, e.coord k (fderiv ℝ F y (e k))

/-- The derivative of `Q`, from differentiating `g̃ (Q m) v = m v`. -/
theorem chart_Q_deriv {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hQ : ContDiffOn ℝ ∞ Q U)
    (hQinv : ∀ y ∈ U, ∀ m v, G y (Q y m) v = m v) {y : E} (hy : y ∈ U)
    (m : E →L[ℝ] ℝ) (h v : E) :
    G y (fderiv ℝ Q y h m) v = - fderiv ℝ G y h (Q y m) v := by
  have hGd : HasFDerivAt G (fderiv ℝ G y) y :=
    ((hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hQd : HasFDerivAt Q (fderiv ℝ Q y) y :=
    ((hQ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hF := (hGd.clm_apply (hQd.clm_apply (hasFDerivAt_const m y))).clm_apply
    (hasFDerivAt_const v y)
  have hF0 : HasFDerivAt (fun z => G z (Q z m) v) (0 : E →L[ℝ] ℝ) y := by
    apply (hasFDerivAt_const (m v) y).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hQinv z hz m v
  have := congrArg (fun L : E →L[ℝ] ℝ => L h) (hF.unique hF0)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, add_zero,
    zero_add, ContinuousLinearMap.zero_comp] at this
  linear_combination this

/-- The Gram determinant of a bilinear form in a basis. -/
noncomputable def detB (G : E →L[ℝ] E →L[ℝ] ℝ) (e : Basis (Fin 2) ℝ E) : ℝ :=
  G (e 0) (e 0) * G (e 1) (e 1) - G (e 0) (e 1) * G (e 1) (e 0)

/-- Jacobi's formula for the Riemannian density. -/
theorem chart_rho_deriv (hE : finrank ℝ E = 2) {G : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y) (hsymm : ∀ y, ∀ a b, G y a b = G y b a)
    (e : Basis (Fin 2) ℝ E) {c : ℝ} (hc : 0 < c) (hsq : ∀ y ∈ U, ρ y ^ 2 * c ^ 2 = detB (G y) e)
    {y : E} (hy : y ∈ U) {v₁ v₂ : E} (hv : IsON (G y) v₁ v₂) (h : E) :
    fderiv ℝ ρ y h = ρ y / 2 * (fderiv ℝ G y h v₁ v₁ + fderiv ℝ G y h v₂ v₂) := by
  have hGd : HasFDerivAt G (fderiv ℝ G y) y :=
    ((hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ y) y :=
    ((hρ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hent : ∀ a b : E, HasFDerivAt (fun z => G z a b)
      ((G y).flip b ∘L (0 : E →L[ℝ] E) + ((fderiv ℝ G y).flip a ∘L 0 + (fderiv ℝ G y).flip a).flip
        b) y := by
    intro a b
    have := (hGd.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
    simpa using this
  have hF := (((hρd.fun_mul hρd).mul_const (c ^ 2)).sub
    (((hent (e 0) (e 0)).fun_mul (hent (e 1) (e 1))).sub
      ((hent (e 0) (e 1)).fun_mul (hent (e 1) (e 0)))))
  have hF0 : HasFDerivAt (fun z => ρ z * ρ z * c ^ 2 -
      (G z (e 0) (e 0) * G z (e 1) (e 1) - G z (e 0) (e 1) * G z (e 1) (e 0)))
      (0 : E →L[ℝ] ℝ) y := by
    apply (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hy] with z hz
    have := hsq z hz
    unfold detB at this
    rw [← this]
    ring
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L h) (hF.unique hF0)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, map_zero, smul_eq_mul, zero_add, add_zero] at hh
  have hmix := hv.mixed_det hE (hsymm y) e (fderiv ℝ G y h)
  have hsqy := hsq y hy
  unfold detB at hsqy
  have hρ0 := hρpos y hy
  have key : 2 * ρ y * c ^ 2 * fderiv ℝ ρ y h =
      ρ y ^ 2 * c ^ 2 * (fderiv ℝ G y h v₁ v₁ + fderiv ℝ G y h v₂ v₂) := by
    rw [hsqy, ← hmix]
    linear_combination hh
  have hne : ρ y * c ^ 2 ≠ 0 := by positivity
  have h2 : ρ y * c ^ 2 * fderiv ℝ ρ y h =
      ρ y * c ^ 2 * (ρ y / 2 * (fderiv ℝ G y h v₁ v₁ + fderiv ℝ G y h v₂ v₂)) := by
    linear_combination key / 2
  exact mul_left_cancel₀ hne h2

/-- The product rule for `z ↦ ρ z • Q z (f z)`. -/
theorem fderiv_flux_apply {ρ : E → ℝ} {Q : E → (E →L[ℝ] ℝ) →L[ℝ] E} {f : E → (E →L[ℝ] ℝ)}
    {y : E} (hρ : DifferentiableAt ℝ ρ y) (hQ : DifferentiableAt ℝ Q y)
    (hf : DifferentiableAt ℝ f y) (k : E) :
    fderiv ℝ (fun z => ρ z • Q z (f z)) y k =
      fderiv ℝ ρ y k • Q y (f y) + ρ y • (fderiv ℝ Q y k (f y) + Q y (fderiv ℝ f y k)) := by
  have hF := hρ.hasFDerivAt.smul (hQ.hasFDerivAt.clm_apply hf.hasFDerivAt)
  rw [show (fun z => ρ z • Q z (f z)) = ρ • fun z => Q z (f z) from rfl, hF.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_comm (Q y (fderiv ℝ f y k)), add_comm]

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
