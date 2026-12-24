module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace CrouzeixConjecture

/-- The second-coordinate value of a two-variable Fréchet derivative is identified by the
ordinary derivative of the corresponding one-variable slice. -/
theorem fderiv_apply_inr_one_eq_of_hasDerivAt_slice
    (F : ℝ × ℝ → ℝ) (t s alpha : ℝ)
    (hF : DifferentiableAt ℝ F (t, s))
    (hslice : HasDerivAt (fun y : ℝ ↦ F (t, y)) alpha s) :
    fderiv ℝ F (t, s) (0, 1) = alpha := by
  have hcomp :
      HasFDerivAt (fun y : ℝ ↦ F (t, y))
        ((fderiv ℝ F (t, s)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ)) s :=
    hF.hasFDerivAt.comp s (hasFDerivAt_prodMk_right t s)
  have hcomp' :
      HasDerivAt (fun y : ℝ ↦ F (t, y))
        (fderiv ℝ F (t, s) (0, 1)) s := by
    exact hcomp.hasDerivAt
  exact hcomp'.unique hslice

/-- A continuous global scalar root of a `C¹` equation is `C¹` when the derivative in the
root variable never vanishes.  This is the exact globalized form of the implicit-function
theorem needed by the radial boundary construction. -/
theorem contDiff_one_of_continuous_implicit_scalar
    (F : ℝ × ℝ → ℝ) (rho : ℝ → ℝ)
    (hF : ContDiff ℝ 1 F) (hrho : Continuous rho)
    (hroot : ∀ t, F (t, rho t) = 0)
    (hpartial : ∀ t, fderiv ℝ F (t, rho t) (0, 1) ≠ 0) :
    ContDiff ℝ 1 rho := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let a : ℝ × ℝ := (t, rho t)
  let F' : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ F a
  let L : ℝ →L[ℝ] ℝ :=
    F'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let c : ℝ := L 1
  have hL_apply (x : ℝ) : L x = x * c := by
    calc
      L x = L (x • (1 : ℝ)) := by simp only [smul_eq_mul, mul_one]
      _ = x • L 1 := map_smul L x 1
      _ = x * c := by simp [c, smul_eq_mul]
  have hc : c ≠ 0 := by
    dsimp [c]
    simpa only [L, F', a, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hpartial t
  have hL_inv :
      (fderiv ℝ F a ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    change L.IsInvertible
    let g : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
    have hg_apply (y : ℝ) : g y = c⁻¹ * y := by
      simp only [g, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
    have hgL (y : ℝ) : g (L y) = y := by
      calc
        g (L y) = c⁻¹ * L y := hg_apply (L y)
        _ = c⁻¹ * (y * c) := by rw [hL_apply y]
        _ = y := by field_simp [hc]
    have hLg (y : ℝ) : L (g y) = y := by
      rw [hg_apply, hL_apply]
      field_simp [hc]
    refine .of_inverse (g := g) ?_ ?_
    · apply ContinuousLinearMap.ext
      intro x
      first | exact hgL x | exact hLg x
    · apply ContinuousLinearMap.ext
      intro x
      first | exact hgL x | exact hLg x
  have hcd : ContDiffAt ℝ 1 F a := hF.contDiffAt
  have hpn : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let ψ : ℝ → ℝ := hcd.implicitFunction hpn hL_inv
  have hψ_cd : ContDiffAt ℝ 1 ψ t :=
    ContDiffAt.contDiffAt_implicitFunction hcd hpn hL_inv
  have hiff : ∀ᶠ v : ℝ × ℝ in 𝓝 a,
      F v = F a ↔ ψ v.1 = v.2 :=
    ContDiffAt.eventually_apply_eq_iff_implicitFunction hcd hpn hL_inv
  have hpair : Tendsto (fun x : ℝ ↦ (x, rho x)) (𝓝 t) (𝓝 a) := by
    have h1 : Tendsto (fun x : ℝ ↦ x) (𝓝 t) (𝓝 t) := tendsto_id
    exact h1.prodMk_nhds hrho.continuousAt
  have hiff_rho : ∀ᶠ x : ℝ in 𝓝 t,
      F (x, rho x) = F a ↔ ψ x = rho x :=
    hpair.eventually hiff
  have heq : ψ =ᶠ[𝓝 t] rho := by
    filter_upwards [hiff_rho] with x hx
    have h0 : F (x, rho x) = F a := by
      have ha : F a = 0 := by simpa [a] using hroot t
      rw [hroot x, ha]
    exact hx.mp h0
  first
    | exact hψ_cd.congr_of_eventuallyEq heq
    | exact hψ_cd.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)

end CrouzeixConjecture
