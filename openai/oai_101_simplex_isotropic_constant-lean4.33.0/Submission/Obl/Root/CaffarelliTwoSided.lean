import Submission.Obl.Root.CaffarelliRegular
import Submission.Obl.Root.LegendreJacobian
import Submission.Obl.Root.MatrixQuadraticOrder

open Set
open scoped ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.CaffarelliRegular

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The Jacobian representation of a gradient supplies the quadratic Hessian identity. -/
theorem quadratic_of_derivative {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {J : E → Mat}
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (x v : E) : v ⬝ᵥ (J x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x v v := by
  rw [← Matrix.inner_toEuclideanCLM, ← hD, real_inner_comm,
    HessianGradient.inner_derivative hφ]

/-- Apply the regular contraction estimate to the smooth inverse gradient. The
resulting lower bound depends only on the target upper and source lower bounds. -/
theorem hessian_lower_bound {φ U V : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a₀ a B c L : ℝ} (ha₀ : 0 < a₀) (ha : 0 ≤ a) (hB : 0 < B)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hUlo : ∀ x v, a₀ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hUhi : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVhi : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (hφlo : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφhi : ∀ x v, fderiv ℝ (fderiv ℝ φ) x v v ≤ L * ‖v‖ ^ 2)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (x v : E) :
    (2 * Real.sqrt (B / a₀))⁻¹ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  obtain ⟨e, _, he, hg, _, _⟩ := LegendreInverse.exists_inverse_potential hφ hc hφlo
  have he' : ∀ y, gradient φ y = e y := fun y => (he y).symm
  let ψ := LegendreInverse.potential φ e
  have hψ := LegendreInverse.contDiff_potential hφ e hg
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hψconv : ConvexOn ℝ univ ψ :=
    LegendreInverse.convex_potential (hφ.differentiable (by simp)) hcφ e he'
  have hφLip : LipschitzWith ⟨L, hL⟩ (gradient φ) :=
    HessianGradient.lipschitz_gradient hφ₂
      (fun y w => (mul_nonneg hc.le (sq_nonneg _)).trans (hφlo y w)) hφhi
  have hψbounds := LegendreInverse.hessian_bounds hφ e he' hg hc hφlo hφLip
  let K : E → Mat := fun y => (J (e.symm y))⁻¹
  have hK : ∀ y, (K y).PosDef := fun y => (hJ _).inv
  have hKq : ∀ y (w : E), w ⬝ᵥ (K y *ᵥ w) = fderiv ℝ (fderiv ℝ ψ) y w w :=
    LegendreInverse.quadratic_inverse_matrix hφ e he' hg hJ hD
  have hKMA : ∀ y, Real.log (K y).det = U (gradient ψ y) - V y :=
    LegendreInverse.logdet_inverse_matrix hφ e he' hg hMA
  have hψhi : ∀ y w, fderiv ℝ (fderiv ℝ ψ) y w w ≤
      2 * Real.sqrt (B / a₀) * ‖w‖ ^ 2 :=
    hessian_bound hψ₂ hψconv hV hU hB.le ha₀
      (show 0 < c / (L + 1) ^ 2 by positivity) (inv_nonneg.mpr hc.le) ha
      hVhi hUlo hUhi (fun y w => (hψbounds y w).1) (fun y w => (hψbounds y w).2)
      hK hKq hKMA
  have hInv : (J x)⁻¹ ≤ (2 * Real.sqrt (B / a₀)) • (1 : Mat) := by
    apply MatrixQuadraticOrder.upper_of_quadratic (hJ x).inv.isHermitian
    intro w
    have hh := hψhi (e x) w
    rw [← hKq] at hh
    simpa only [K, e.symm_apply_apply] using hh
  have hfloor := MatrixQuadraticOrder.lower_of_inverse_upper (hJ x)
    (show 0 < 2 * Real.sqrt (B / a₀) by positivity) hInv
  rw [← quadratic_of_derivative hφ₂ hD]
  exact MatrixQuadraticOrder.quadratic_of_lower hfloor v

/-- Coarse smooth ellipticity refines to two constants determined by the two
source and target Hessian intervals. -/
theorem hessian_two_sided {φ U V : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {a₀ a b B c L : ℝ} (ha₀ : 0 < a₀) (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 < B)
    (hc : 0 < c) (hL : 0 ≤ L)
    (hUlo : ∀ x v, a₀ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hUhi : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ a * ‖v‖ ^ 2)
    (hVlo : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hVhi : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (hφlo : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v)
    (hφhi : ∀ x v, fderiv ℝ (fderiv ℝ φ) x v v ≤ L * ‖v‖ ^ 2)
    {J : E → Mat} (hJ : ∀ x, (J x).PosDef)
    (hD : ∀ x, fderiv ℝ (gradient φ) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (J x))
    (hMA : ∀ x, Real.log (J x).det = V (gradient φ x) - U x) (x v : E) :
    (2 * Real.sqrt (B / a₀))⁻¹ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v ∧
      fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (a / b) * ‖v‖ ^ 2 := by
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  exact ⟨hessian_lower_bound hφ hcφ hU hV ha₀ ha hB hc hL hUlo hUhi hVhi
    hφlo hφhi hJ hD hMA x v,
    hessian_bound hφ₂ hcφ hU hV ha hb hc hL hB.le hUhi hVlo hVhi hφlo hφhi
      hJ (quadratic_of_derivative hφ₂ hD) hMA x v⟩

end Submission.Obl.Root.CaffarelliRegular
