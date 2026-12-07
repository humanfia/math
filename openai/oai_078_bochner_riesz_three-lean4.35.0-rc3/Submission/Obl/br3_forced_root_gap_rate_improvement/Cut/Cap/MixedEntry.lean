/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/MixedEntry.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MixedEntry.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_packet_preliminary_rate.ScaleAtoms
import Submission.Obl.br3_mixed_packet_decay_and_tails.DecayInterface

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MixedEntry

open Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory
open scoped ContDiff
open br3_restricted_root_packet_bounds (IsRootPhase)
open br3_mixed_packet_decay_and_tails

noncomputable def pairing (Φ : ℝ → Plane → Plane → ℝ) (lam cr ct s ρ : ℝ)
    (V X W Y : Plane) (η ψ : Plane → ℂ) : ℂ :=
  (ρ⁻¹ : ℂ) * ∫ v,
    Complex.exp (Complex.I * ((lam * Φ ct Y v : ℝ) : ℂ)) *
      ψ (ρ⁻¹ • (v - W)) * modelAtom Φ lam cr s V X η v

theorem pairing_eq_entry (Φ : ℝ → Plane → Plane → ℝ) (lam cr ct s ρ : ℝ)
    (V X W Y : Plane) (η ψ : Plane → ℂ) :
    pairing Φ lam cr ct s ρ V X W Y η ψ =
      RescaledPairing.entry Φ lam cr ct s ρ V X W Y 0 η ψ := by
  unfold pairing modelAtom RescaledPairing.entry
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp [RescaledPairing.integrand]
  push_cast
  ring

/-- The actual mixed packet matrix has compact velocity support and a
rapidly decaying transported-position kernel. -/
theorem exists_kernel_bound (R D a₀ a₁ A : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (ha₀ : 0 < a₀) (hA : 1 ≤ A) (Ms Mt : ℕ → ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : Plane → Plane → Plane) (Φ : ℝ → Plane → Plane → ℝ),
      IsRootPhase a₀ a₁ A σ ζ Φ →
      ∀ cr ct : ℝ, cr ∈ Set.Icc (0 : ℝ) 1 → ct ∈ Set.Icc (0 : ℝ) 1 →
      ∀ s ρ : ℝ, 0 < s → s ≤ 1 → s ≤ ρ → lam * s ^ 2 = 1 →
      ∀ (V X W Y : Plane) (η ψ : Plane → ℂ),
      ‖V‖ ≤ D → ‖X‖ ≤ D → ‖Y‖ ≤ D →
      IsModelWindow R Ms η → IsModelWindow R Mt ψ →
      ‖pairing Φ lam cr ct s ρ V X W Y η ψ‖ ≤
        if ‖V - W‖ ≤ 2 * R * ρ then
          C * (s / ρ) / (1 + ‖Y - X - (ct - cr) • V‖ / s) ^ (N + 3) else 0 := by
  let G : ℕ → ℝ := fun k => A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3
  obtain ⟨C, hC, hEntry⟩ := MixedDecay.exists_modulated_entry_decay D D R
    hD hD hR G Ms Mt (N + 3)
  refine ⟨C * (1 + a₀⁻¹) ^ (N + 3), by positivity, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hs1 hsrho hscale
    V X W Y η ψ hV hX hY hη hψ
  have hρ : 0 < ρ := hs.trans_le hsrho
  rw [pairing_eq_entry]
  split_ifs with hnear
  · let d := Y - X - (ct - cr) • V
    let g := ζ V (Y - ct • V) - ζ V (X - cr • V)
    let x : ℝ := s⁻¹ * ‖g‖
    let y : ℝ := ‖d‖ / s
    have hgeom : a₀ * ‖d‖ ≤ ‖g‖ :=
      MixedDecay.gradient_mismatch_ge hPhase.2.1 hσ
        (fun v p u => (hPhase.2.2.2.1 v p u).1) cr ct V X Y
    have hxy : a₀ * y ≤ x := by
      have hh := mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hs.le)
      dsimp only [x, y]
      convert hh using 1 <;> ring
    have hi := MixedDecay.inverse_kernel_comparison ha₀
      (show 0 ≤ x by dsimp [x]; positivity) (show 0 ≤ y by dsimp [y]; positivity)
      hxy (N + 3)
    have hh := hEntry ζ Φ hPhase.2.1 hPhase.2.2.2.2.1 hPhase.2.2.2.2.2
      cr hcr ct hct lam s ρ hlam.le hs hs1 hscale hsrho V X W Y 0 η ψ
      hV hX hY hη.1 hψ.1 hη.2.1 hη.2.2 hψ.2.2
    have hb : ‖RescaledPairing.entry Φ lam cr ct s ρ V X W Y 0 η ψ‖ ≤
        C * (s / ρ) * ((1 + x)⁻¹) ^ (N + 3) := by
      simpa only [sub_zero, x, g] using hh
    calc
      _ ≤ C * (s / ρ) * ((1 + x)⁻¹) ^ (N + 3) := hb
      _ ≤ C * (s / ρ) * ((1 + a₀⁻¹) ^ (N + 3) * ((1 + y)⁻¹) ^ (N + 3)) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by dsimp only [y, d]; rw [inv_pow]; ring
  · have hfar : R * s + R * ρ < ‖V - W‖ := by
      have hh := mul_le_mul_of_nonneg_left hsrho hR
      linarith [lt_of_not_ge hnear]
    rw [DecayInterface.entry_zero_of_velocity_far Φ lam cr ct hs hρ V X W Y 0 η ψ
      hη.2.1 hψ.2.1 hfar, norm_zero]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MixedEntry
