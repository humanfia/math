/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/RootCapBessel.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/RootCapBessel.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MovingCapBessel

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap

open Submission.Obl.br3_packet_preliminary_rate

open Classical MeasureTheory
open br3_restricted_root_packet_bounds (IsRootPhase capSet)

/-- Actual query-cap localization for independently timed tests. The source
energy is taken in a literal enlarged root rectangle; no entry-tail or
geometric separation premise remains in this corollary. -/
theorem exists_moving_root_cap_bessel_bound (R D a₀ a₁ A Q : ℝ)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (ha₀ : 0 < a₀) (hA : 1 ≤ A)
    (Js Jt : ℕ) (Ms Mt : ℕ → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s ρ : ℝ, 0 < s → s ≤ ρ → ρ ≤ 1 → lam * s ^ 2 = 1 →
      ∀ (n : ℕ) (V X : Fin n → Plane) (η : Fin n → Plane → ℂ)
        (co : Fin n → ℂ) (cols : Fin n → Fin Js),
      (∀ i j, i ≠ j → cols i = cols j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) →
      (∀ j, ‖V j‖ ≤ D ∧ ‖X j‖ ≤ D) → (∀ j, IsModelWindow R Ms (η j)) →
      ∀ (m : ℕ) (c : Fin m → ℝ) (W Y : Fin m → Plane)
        (ψ : Fin m → Plane → ℂ) (colt : Fin m → Fin Jt),
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, |lam * ρ ^ 2 * (c i - ct)| ≤ Q) →
      (∀ i j, i ≠ j → colt i = colt j →
        ρ ≤ ‖W i - W j‖ ∨ (lam * ρ)⁻¹ ≤
          ‖(Y i + (ct - c i) • W i) - (Y j + (ct - c j) • W j)‖) →
      (∀ i, ‖W i‖ ≤ D ∧ ‖Y i‖ ≤ D) → (∀ i, IsModelWindow R Mt (ψ i)) →
      ∀ T : ℝ, 1 ≤ T → ∀ (U : Plane →ₗᵢ[ℝ] Plane) (zv zx : Plane)
        (αv βv αx βx : ℝ),
      (∀ i, W i ∈ capSet U zv αv βv ∧
        Y i - (c i - cr) • W i ∈ capSet U zx αx βx) →
      (∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v‖) ^ 2) ≤
        C * (∑ j, if V j ∈ capSet U zv (αv + 2 * R * ρ) (βv + 2 * R * ρ) ∧
            X j ∈ capSet U zx (αx + (T + 2 * R) * ρ) (βx + (T + 2 * R) * ρ)
          then ‖co j‖ ^ 2 else 0) +
          (C / T ^ (2 * (N + 1))) * ∑ j, ‖co j‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hCap⟩ := exists_moving_mixed_cap_bessel_bound R D a₀ a₁ A Q
    hR hD ha₀ hA Js Jt Ms Mt N
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hsrho hρ1 hscale
    n V X η co cols hseps hcenters hη m c W Y ψ colt hc hclose hsept hcentert hψ
    T hT U zv zx αv βv αx βx hquery
  apply hCap lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hsrho hρ1 hscale
    n V X η co cols hseps hcenters hη m c W Y ψ colt hc hclose hsept hcentert hψ
    (fun j => V j ∈ capSet U zv (αv + 2 * R * ρ) (βv + 2 * R * ρ) ∧
      X j ∈ capSet U zx (αx + (T + 2 * R) * ρ) (βx + (T + 2 * R) * ρ)) T hT
  intro i j hP hnear
  have hgap : |ct - cr| ≤ 1 := abs_le.mpr
    ⟨by linarith [hct.1, hcr.2], by linarith [hct.2, hcr.1]⟩
  have hroot : (Y i + (ct - c i) • W i) - (ct - cr) • W i ∈
      capSet U zx αx βx := by
    rw [reanchored_back_position]
    exact (hquery i).2
  exact back_root_cap_far U zv zx (V j) (X j) (W i)
    (Y i + (ct - c i) • W i) αv βv αx βx (2 * R) T ρ (ct - cr)
    hgap (hquery i).1 hroot hP hnear

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap
