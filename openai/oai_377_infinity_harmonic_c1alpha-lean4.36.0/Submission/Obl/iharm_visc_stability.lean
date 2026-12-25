import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_visc_stability.StrictTest
import Submission.Obl.iharm_visc_stability.StrictStability
set_option linter.unusedVariables false

/-!
# Stability of directional viscosity subsolutions

A coordinate quartic makes each upper contact strict without changing its first two
derivatives. On a small compact ball, maxima for the approximating functions have a
subsequence converging to the contact point. Constant shifts give upper tests there,
and locally uniform convergence of the directions lets their inequalities pass to the limit.
-/

open Filter Topology

open Submission.Obl.iharm_visc_stability in
theorem Submission.iharm_visc_stability : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V) (g : ℕ → V → ℝ) (g₀ : V → ℝ) (ξ : ℕ → (V →L[ℝ] ℝ) → V) (ξ₀ : (V →L[ℝ] ℝ) → V), IsOpen U → (∀ k, ContinuousOn (g k) U) → TendstoLocallyUniformlyOn g g₀ Filter.atTop U → Continuous ξ₀ → TendstoLocallyUniformly ξ ξ₀ Filter.atTop → (∀ᶠ k in Filter.atTop, ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g k z → (∀ᶠ y in nhds z, g k y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ k (fderiv ℝ φ z)) (ξ k (fderiv ℝ φ z))) → ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g₀ z → (∀ᶠ y in nhds z, g₀ y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z)) := by
  intro V _ _ _ U g g₀ ξ ξ₀ hU hg hgg hξ₀ hξ hsub z hz φ hφ htouch habove
  obtain ⟨q, hq, hqz, hqnonneg, hqzero, hDq, hDDq⟩ := exists_strict_perturbation z
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by simp)
  let ψ : V → ℝ := fun y => φ y + q y
  have hψ : ContDiffAt ℝ 2 ψ z := hφ.add hq2.contDiffAt
  have hψtouch : ψ z = g₀ z := by simpa [ψ, hqz] using htouch
  have hψstrict : ∀ᶠ y in 𝓝 z, y ≠ z → g₀ y < ψ y := by
    filter_upwards [habove] with y hy hne
    have hpos : 0 < q y := lt_of_le_of_ne (hqnonneg y) (by
      intro heq
      exact hne (hqzero y heq.symm))
    dsimp [ψ]
    linarith
  have hi := stability_at_strict_test U g g₀ ξ ξ₀ hU hg hgg hξ₀ hξ hsub
    z hz ψ hψ hψtouch hψstrict
  have hDψ : fderiv ℝ ψ z = fderiv ℝ φ z := by
    dsimp [ψ]
    rw [fderiv_fun_add (hφ.differentiableAt (by norm_num))
      (hq2.contDiffAt.differentiableAt (by norm_num)), hDq, add_zero]
  have hDψnear : fderiv ℝ ψ =ᶠ[𝓝 z] fun y => fderiv ℝ φ y + fderiv ℝ q y := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    exact fderiv_fun_add (hy.differentiableAt (by norm_num))
      (hq2.contDiffAt.differentiableAt (by norm_num))
  have hDDψ : fderiv ℝ (fderiv ℝ ψ) z = fderiv ℝ (fderiv ℝ φ) z := by
    rw [hDψnear.fderiv_eq,
      fderiv_fun_add ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        ((hq2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)),
      hDDq, add_zero]
  simpa only [hDψ, hDDψ] using hi
