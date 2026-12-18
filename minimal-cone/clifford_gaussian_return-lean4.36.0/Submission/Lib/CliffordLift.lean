import Submission.Lib.CliffordLift.Cone

/-! # Conditional return from weighted profiles -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordLift
open Submission.Lib.CliffordProfile

/-- It suffices to solve a fixed-dimensional profile problem for zero and the
tail of the parameter sequence, with simultaneous parametrizations, chart
convergence and an area estimate. No nondegeneracy hypothesis is used here. -/
theorem return_of_profiles {H : Profile} {P : ℕ → Profile}
    (h : Admissible H) (sol : Solves 0 H) (hj : ∃ J, Parametrizes H J)
    (tail : ∀ᶠ k in atTop, Admissible (P k) ∧ Solves (scale k) (P k) ∧
      ∃ A, Parametrizes (P k) A)
    (mass : gaussianArea (slice H) < ⊤ ∧
      Tendsto (fun k => sphereArea k (coneFn k (P k))) atTop (𝓝 (gaussianArea (slice H))))
    (localLimit : ∀ C : Set X, IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ j (slice (P k)) x - iteratedFDeriv ℝ j (slice H) x‖ < ε) :
    ∃ (f : X → ℝ) (k₀ : ℕ) (B : (k : ℕ) → W k → ℝ)
      (g : ℕ → X → ℝ), disk f ∧ 2 ≤ k₀ ∧
      (∀ k ≥ k₀, cone k (B k) ∧ ContDiff ℝ ∞ (g k) ∧
        (∀ x, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0))) ∧
      (gaussianArea f < ⊤ ∧ Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))) ∧
      ∀ (C : Set X), IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ C, ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ < ε := by
  obtain ⟨J,hJ⟩ := hj
  obtain ⟨K,hK⟩ := eventually_atTop.1 tail
  refine ⟨slice H, max 2 K, fun k => coneFn k (P k), fun k => slice (P k),
    disk_of_profile h hJ sol, le_max_left _ _, ?_, mass, localLimit⟩
  intro k hk
  obtain ⟨hk₂,hkK⟩ := max_le_iff.mp hk
  obtain ⟨ha,hs,A,hA⟩ := hK k hkK
  refine ⟨cone_of_profile hk₂ ha hA hs, slice_smooth ha, fun x => ?_⟩
  dsimp only
  rw [cone_chart hk₂]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Submission.Lib.CliffordLift
