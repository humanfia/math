import ChallengeDeps
import Submission.Helpers
import Submission.Lib.CliffordLift
import Submission.Lib.CliffordMean
import Submission.Obl.Clifford__gaussianProfile
import Submission.Obl.Clifford__continueProfile
import Submission.Obl.Clifford__radialParametrizations
import Submission.Obl.Clifford__areaFormulas
import Submission.Obl.Clifford__coneMoment

open CliffordGaussianReturn Filter
open scoped Topology ENNReal ContDiff

set_option autoImplicit false

namespace Submission

open Lib.CliffordProfile Lib.CliffordReturn

theorem clifford_gaussian_return :
    ∃ (f : X → ℝ) (k₀ : ℕ) (B : (k : ℕ) → W k → ℝ)
      (g : ℕ → X → ℝ), disk f ∧ 2 ≤ k₀ ∧
      (∀ k ≥ k₀, cone k (B k) ∧ ContDiff ℝ ∞ (g k) ∧
        (∀ x, (g k x = 0 ↔ B k (chart k x) = 0) ∧ (g k x < 0 ↔ B k (chart k x) < 0))) ∧
      (gaussianArea f < ⊤ ∧ Tendsto (fun k => sphereArea k (B k)) atTop (𝓝 (gaussianArea f))) ∧
      ∀ (C : Set X), IsCompact C → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ C, ‖iteratedFDeriv ℝ j (g k) x - iteratedFDeriv ℝ j f x‖ < ε := by
  obtain ⟨H, hH, ht, hs, hnd⟩ := Clifford.gaussianProfile
  obtain ⟨P, N, hN, hp, hlim⟩ := Clifford.continueProfile H hH ht hs hnd
  obtain ⟨J, A, hJ, hA, hparam⟩ := Clifford.radialParametrizations H P N hH ht
    (fun k hk => ⟨(hp k hk).1, (hp k hk).2.1⟩) hlim
  -- Use the same parametrizations for the topology and both mass identities.
  refine Lib.CliffordLift.return_of_profiles (P := P) hH hs ⟨J, hJ⟩ ?_ ?_ hlim
  · exact (eventually_ge_atTop N).mono fun k hk =>
      ⟨(hp k hk).1, (hp k hk).2.2, A k, hA k hk⟩
  · have hm := Lib.CliffordMean.mean_limit H P J A N hN hJ hA hparam (fun k hk =>
      Clifford.coneMoment k (P k) (A k) (hN.trans hk) (hA k hk)
        (Lib.CliffordLift.cone_of_profile (hN.trans hk) (hp k hk).1
          (hA k hk) (hp k hk).2.2))
    have heq : (fun k => sphereArea k (coneFn k (P k))) =ᶠ[atTop]
        (fun k => linkMean k (A k)) :=
      (eventually_ge_atTop N).mono fun k hk =>
        (Clifford.areaFormulas (P k) (A k) (hA k hk)).2 k (hN.trans hk)
    rw [(Clifford.areaFormulas H J hJ).1]
    exact ⟨hm.1, (tendsto_congr' heq).mpr hm.2⟩

end Submission
