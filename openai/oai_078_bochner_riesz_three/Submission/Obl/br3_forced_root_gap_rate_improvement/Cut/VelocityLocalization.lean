-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/VelocityLocalization.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/VelocityLocalization.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PhysicalAtoms
import Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet

/-! Exact velocity localization. One fixed support margin makes the tests
of a restricted source synthesis equal the tests of the original input.
The same identity trims irrelevant intermediate atoms without an error. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

theorem timeAtom_as_packet (lam c s : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (V X : E2) (η : E2 → ℂ) :
    timeAtom lam c s Φ V X η =
      Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet
        Φ lam c s V X (fun v => star (η v)) := by
  funext v
  simp [timeAtom,
    Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet, mul_assoc]

theorem timeAtom_eq_zero {lam c s R : ℝ} {Φ : ℝ → E2 → E2 → ℝ} {V X : E2}
    {η : E2 → ℂ} (hs : 0 < s) (hη : ∀ z, η z ≠ 0 → ‖z‖ ≤ R)
    {v : E2} (hv : R * s < ‖v - V‖) : timeAtom lam c s Φ V X η v = 0 := by
  rw [timeAtom_as_packet]
  apply Submission.Obl.br3_restricted_root_packet_bounds.GramDecay.Packet.packet_eq_zero hs
    (fun z hz => hη z (by simpa using hz)) hv

/-- The equality is pointwise before integration, so no integrability or
phase regularity assumption is needed. Both source and test scales can
range independently up to the localizer velocity scale. -/
theorem windowed_timeSynthesis_velocity_restrict {n : ℕ} (F : Finset (Fin n))
    (lam cr : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (W VJ : E2) (ψ : E2 → ℂ)
    {s ρ sv Rη Rψ K B : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hssv : s ≤ sv) (hρsv : ρ ≤ sv) (hRη : 0 ≤ Rη) (hRψ : 0 ≤ Rψ)
    (hη : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ Rη)
    (hψ : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ Rψ)
    (hW : ‖W - VJ‖ ≤ K * sv) (hmargin : K + Rψ + Rη ≤ B) :
    ∀ v : E2,
      ψ (ρ⁻¹ • (v - W)) * (∑ i ∈ F, co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) =
      ψ (ρ⁻¹ • (v - W)) *
        (∑ i ∈ F.filter (fun i => ‖Vi i - VJ‖ ≤ B * sv),
          co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) := by
  classical
  have hsv : 0 < sv := hs.trans_le hssv
  have heq (v : E2) :
      ψ (ρ⁻¹ • (v - W)) * (∑ i ∈ F, co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) =
      ψ (ρ⁻¹ • (v - W)) *
        (∑ i ∈ F.filter (fun i => ‖Vi i - VJ‖ ≤ B * sv),
          co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) := by
    by_cases hz : ψ (ρ⁻¹ • (v - W)) = 0
    · simp only [hz, zero_mul]
    have hvW : ‖v - W‖ ≤ Rψ * ρ := by
      have hh := hψ _ hz
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ] at hh
      simpa only [mul_comm] using (inv_mul_le_iff₀ hρ).mp hh
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hout
    have hfar : Rη * s < ‖v - Vi i‖ := by
      by_contra! hnear
      have htriangle := (dist_triangle (Vi i) v VJ).trans
        (add_le_add le_rfl (dist_triangle v W VJ))
      simp only [dist_eq_norm] at htriangle
      rw [norm_sub_rev (Vi i) v] at htriangle
      have hηscale := mul_le_mul_of_nonneg_left hssv hRη
      have hψscale := mul_le_mul_of_nonneg_left hρsv hRψ
      have hbudget := mul_le_mul_of_nonneg_right hmargin hsv.le
      have hcenter : ‖Vi i - VJ‖ ≤ B * sv := by nlinarith
      exact hout (Finset.mem_filter.mpr ⟨hi, hcenter⟩)
    rw [timeAtom_eq_zero hs (hη i hi) hfar, mul_zero]
  exact heq

/-- Exact equality of the actual packet pairings with the whole synthesis
and its source restriction to a fixed enlarged velocity cell. -/
theorem packetTest_velocity_restrict {n : ℕ} (F : Finset (Fin n))
    (lam cr c : ℝ) (Φ : ℝ → E2 → E2 → ℝ)
    (Vi Xi : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (W Y VJ : E2) (ψ : E2 → ℂ)
    {s ρ sv Rη Rψ K B : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hssv : s ≤ sv) (hρsv : ρ ≤ sv) (hRη : 0 ≤ Rη) (hRψ : 0 ≤ Rψ)
    (hη : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ Rη)
    (hψ : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ Rψ)
    (hW : ‖W - VJ‖ ≤ K * sv) (hmargin : K + Rψ + Rη ≤ B) :
    packetTest lam Φ c ρ W Y ψ
      (fun v => ∑ i ∈ F, co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) =
    packetTest lam Φ c ρ W Y ψ
      (fun v => ∑ i ∈ F.filter (fun i => ‖Vi i - VJ‖ ≤ B * sv),
        co i * timeAtom lam cr s Φ (Vi i) (Xi i) (η i) v) := by
  have heq := windowed_timeSynthesis_velocity_restrict F lam cr Φ Vi Xi η co W VJ ψ
    hs hρ hssv hρsv hRη hRψ hη hψ hW hmargin
  unfold packetTest
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => by
    simp only [mul_assoc, heq v])

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
