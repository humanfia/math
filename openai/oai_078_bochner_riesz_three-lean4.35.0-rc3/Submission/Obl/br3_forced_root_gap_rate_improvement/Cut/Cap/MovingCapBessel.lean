/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/Cap/MovingCapBessel.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

/-
Adapted from this LOT tree, obligation o060, session x0227, branch x0227
at 0abdbddab500b086a8267953388e4c58a7640168, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/MovingCapBessel.lean.
The shared atom, synthesis, scale and moving-window modules are imported from
accepted o110; only the cap-localization helpers are adapted here.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap.MixedCapBessel
import Submission.Obl.br3_packet_preliminary_rate.MovingWindows
import Submission.Obl.br3_restricted_root_packet_bounds.Cap

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap

open Submission.Obl.br3_packet_preliminary_rate

open MeasureTheory
open scoped ContDiff
open br3_restricted_root_packet_bounds (IsRootPhase capSet)

theorem reanchored_back_position (Y W : Plane) (cr ct c : ℝ) :
    (Y + (ct - c) • W) - (ct - cr) • W = Y - (c - cr) • W := by
  module

/-- Enlarging an actual back-transported root cap accounts for both the
position error and the velocity shear. -/
theorem back_root_cap_far
    (U : Plane →ₗᵢ[ℝ] Plane) (zv zx V X W Y : Plane)
    (αv βv αx βx K T ρ δ : ℝ) (hδ : |δ| ≤ 1)
    (hW : W ∈ capSet U zv αv βv) (hY : Y - δ • W ∈ capSet U zx αx βx)
    (hP : ¬(V ∈ capSet U zv (αv + K * ρ) (βv + K * ρ) ∧
      X ∈ capSet U zx (αx + (T + K) * ρ) (βx + (T + K) * ρ)))
    (hnear : ‖V - W‖ ≤ K * ρ) : T * ρ ≤ ‖Y - X - δ • V‖ := by
  by_contra hnot
  have hx : ‖X - (Y - δ • W)‖ ≤ (T + K) * ρ := by
    have heq : X - (Y - δ • W) = -(Y - X - δ • V) + δ • (W - V) := by module
    rw [heq]
    calc
      _ ≤ ‖-(Y - X - δ • V)‖ + ‖δ • (W - V)‖ := norm_add_le _ _
      _ = ‖Y - X - δ • V‖ + |δ| * ‖V - W‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, norm_sub_rev W V]
      _ ≤ ‖Y - X - δ • V‖ + 1 * (K * ρ) :=
        add_le_add le_rfl (mul_le_mul hδ hnear (norm_nonneg _) zero_le_one)
      _ ≤ _ := by linarith [lt_of_not_ge hnot]
  exact hP ⟨br3_restricted_root_packet_bounds.mem_capSet_of_near hW hnear,
    br3_restricted_root_packet_bounds.mem_capSet_of_near hY hx⟩

/-- Full physical cross-scale cap Bessel with independently chosen test
times in one uncertainty interval. -/
theorem exists_moving_mixed_cap_bessel_bound (R D a₀ a₁ A Q : ℝ)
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
      ∀ (P : Fin n → Prop) [DecidablePred P], ∀ T : ℝ, 1 ≤ T →
      (∀ i j, ¬P j → ‖V j - W i‖ ≤ 2 * R * ρ →
        T * ρ ≤ ‖(Y i + (ct - c i) • W i) - X j - (ct - cr) • V j‖) →
      (∑ i, (ρ⁻¹ * ‖∫ v,
        Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
          ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v‖) ^ 2) ≤
        C * (∑ j, if P j then ‖co j‖ ^ 2 else 0) +
          (C / T ^ (2 * (N + 1))) * ∑ j, ‖co j‖ ^ 2 := by
  obtain ⟨Mt', hMt'⟩ := exists_moved_window_bounds
    (fun k => A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) Mt Q R
  obtain ⟨C, hC, hCap⟩ := exists_mixed_cap_bessel_bound R (2 * D) a₀ a₁ A
    hR (by positivity) ha₀ hA Js Jt Ms Mt' N
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs hsrho hρ1 hscale
    n V X η co cols hseps hcenters hη m c W Y ψ colt hc hclose hsept hcentert hψ P _ T hT hfar
  have hρ : 0 < ρ := hs.trans_le hsrho
  let Y' : Fin m → Plane := fun i => Y i + (ct - c i) • W i
  let ψ' : Fin m → Plane → ℂ := fun i => movedWindow Φ lam ct (c i) ρ (W i) (Y i) (ψ i)
  have hψ' (i : Fin m) : IsModelWindow R Mt' (ψ' i) :=
    hMt' ζ Φ hPhase.2.1 hPhase.2.2.2.2.1 hPhase.2.2.2.2.2
      lam ct (c i) ρ (W i) (Y i) (ψ i) hct (hc i) hρ.le hρ1 (hclose i) (hψ i)
  have hcenters' (j : Fin n) : ‖V j‖ ≤ 2 * D ∧ ‖X j‖ ≤ 2 * D := by
    constructor <;> linarith [(hcenters j).1, (hcenters j).2]
  have hY' (i : Fin m) : ‖Y' i‖ ≤ 2 * D := by
    have hgap : |ct - c i| ≤ 1 := abs_le.mpr
      ⟨by linarith [hct.1, (hc i).2], by linarith [hct.2, (hc i).1]⟩
    calc
      _ ≤ ‖Y i‖ + ‖(ct - c i) • W i‖ := norm_add_le _ _
      _ = ‖Y i‖ + |ct - c i| * ‖W i‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ D + 1 * D := add_le_add (hcentert i).2
        (mul_le_mul hgap (hcentert i).1 (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  have hint (i : Fin m) :
      (∫ v, Complex.exp (Complex.I * ((lam * Φ (c i) (Y i) v : ℝ) : ℂ)) *
        ψ i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v) =
      (∫ v, Complex.exp (Complex.I * ((lam * Φ ct (Y' i) v : ℝ) : ℂ)) *
        ψ' i (ρ⁻¹ • (v - W i)) * scaleSynthesis Φ lam cr s V X η co v) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v =>
      congrArg (fun q : ℂ => q * scaleSynthesis Φ lam cr s V X η co v)
        (kernel_eq_movedWindow Φ lam ct (c i) hρ.ne' (W i) (Y i) (ψ i) v)
  simpa only [hint] using hCap lam hlam σ hσ ζ Φ hPhase cr ct hcr hct s ρ hs
    (hsrho.trans hρ1) hsrho hρ1 hscale n V X η co cols hseps hcenters' hη
    m W Y' ψ' colt hsept hY' hψ' P T hT hfar

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Cap
