-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CutLocalization.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/CutLocalization.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.VelocityLocalization

/-! Exact comparison with the ORIGINAL input at a velocity-localized cut.
The retained intermediate atoms lie in a fixed central velocity cell, so
the source cutoff margin is independent of the decomposition's output
radius. Approximation and every canonical coefficient retain their literal
integral meaning. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- Canonical coefficients of the restricted input are also canonical
coefficients of the original synthesis for every retained central atom.
The fixed margin is `K+4+Rη`, independent of the output center bound `D`. -/
theorem canonical_coefficient_velocity_localize {n m : ℕ}
    (F : Finset (Fin n)) (G : Finset (Fin m)) (lam cr Cr C : ℝ)
    (Φ : ℝ → E2 → E2 → ℝ) (Vi Xi : Fin n → E2)
    (η : Fin n → E2 → ℂ) (u : Fin n → ℂ)
    (W Y : Fin m → E2) (η' : Fin m → E2 → ℂ) (co : Fin m → ℂ) (VJ : E2)
    {s ρ sv Rη K B : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hssv : s ≤ sv) (hρsv : ρ ≤ sv) (hRη : 0 ≤ Rη)
    (hη : ∀ i ∈ F, ∀ z, η i z ≠ 0 → ‖z‖ ≤ Rη)
    (hη' : ∀ i ∈ G, ∀ z, η' i z ≠ 0 → ‖z‖ ≤ 4)
    (hW : ∀ i ∈ G, ‖W i - VJ‖ ≤ K * sv) (hmargin : K + 4 + Rη ≤ B)
    (hco : ∀ i ∈ G, co i = (C : ℂ) * packetTest lam Φ Cr ρ (W i) (Y i)
      (fun z => star (η' i z) / (C : ℂ))
      (fun v => ∑ j ∈ F.filter (fun j => ‖Vi j - VJ‖ ≤ B * sv),
        u j * timeAtom lam cr s Φ (Vi j) (Xi j) (η j) v)) :
    ∀ i ∈ G, co i = (C : ℂ) * packetTest lam Φ Cr ρ (W i) (Y i)
      (fun z => star (η' i z) / (C : ℂ))
      (fun v => ∑ j ∈ F, u j * timeAtom lam cr s Φ (Vi j) (Xi j) (η j) v) := by
  intro i hi
  have hψ (z : E2) (hz : star (η' i z) / (C : ℂ) ≠ 0) : ‖z‖ ≤ 4 := by
    apply hη' i hi z
    intro heq
    exact hz (by simp [heq])
  have h := packetTest_velocity_restrict F lam cr Cr Φ Vi Xi η u (W i) (Y i) VJ
    (fun z => star (η' i z) / (C : ℂ)) hs hρ hssv hρsv hRη (by norm_num)
    hη hψ (hW i hi) hmargin
  rw [hco i hi, ← h]

/-- The actual localized approximation error is EXACTLY the error against
the original input and the retained central intermediate family. This is
a pointwise identity under the test window, so Bochner linearity is never
used without integrability. -/
theorem packetTest_localized_error {n₀ n₁ : ℕ}
    (F₀ : Finset (Fin n₀)) (F₁ : Finset (Fin n₁)) (lam cr₀ cr₁ c : ℝ)
    (Φ : ℝ → E2 → E2 → ℝ) (V₀ X₀ : Fin n₀ → E2) (V₁ X₁ : Fin n₁ → E2)
    (η₀ : Fin n₀ → E2 → ℂ) (η₁ : Fin n₁ → E2 → ℂ)
    (co₀ : Fin n₀ → ℂ) (co₁ : Fin n₁ → ℂ) (W Y VJ : E2) (ψ : E2 → ℂ)
    {s₀ s₁ ρ sv R₀ R₁ Rψ K B₀ B₁ : ℝ}
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hρ : 0 < ρ)
    (hs₀sv : s₀ ≤ sv) (hs₁sv : s₁ ≤ sv) (hρsv : ρ ≤ sv)
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hRψ : 0 ≤ Rψ)
    (hη₀ : ∀ i ∈ F₀, ∀ z, η₀ i z ≠ 0 → ‖z‖ ≤ R₀)
    (hη₁ : ∀ i ∈ F₁, ∀ z, η₁ i z ≠ 0 → ‖z‖ ≤ R₁)
    (hψ : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ Rψ) (hW : ‖W - VJ‖ ≤ K * sv)
    (hmargin₀ : K + Rψ + R₀ ≤ B₀) (hmargin₁ : K + Rψ + R₁ ≤ B₁) :
    packetTest lam Φ c ρ W Y ψ (fun v =>
      (∑ i ∈ F₀, co₀ i * timeAtom lam cr₀ s₀ Φ (V₀ i) (X₀ i) (η₀ i) v) -
      ∑ i ∈ F₁.filter (fun i => ‖V₁ i - VJ‖ ≤ B₁ * sv),
        co₁ i * timeAtom lam cr₁ s₁ Φ (V₁ i) (X₁ i) (η₁ i) v) =
    packetTest lam Φ c ρ W Y ψ (fun v =>
      (∑ i ∈ F₀.filter (fun i => ‖V₀ i - VJ‖ ≤ B₀ * sv),
        co₀ i * timeAtom lam cr₀ s₀ Φ (V₀ i) (X₀ i) (η₀ i) v) -
      ∑ i ∈ F₁, co₁ i * timeAtom lam cr₁ s₁ Φ (V₁ i) (X₁ i) (η₁ i) v) := by
  have h₀ := windowed_timeSynthesis_velocity_restrict F₀ lam cr₀ Φ V₀ X₀ η₀ co₀ W VJ ψ
    hs₀ hρ hs₀sv hρsv hR₀ hRψ hη₀ hψ hW hmargin₀
  have h₁ := windowed_timeSynthesis_velocity_restrict F₁ lam cr₁ Φ V₁ X₁ η₁ co₁ W VJ ψ
    hs₁ hρ hs₁sv hρsv hR₁ hRψ hη₁ hψ hW hmargin₁
  unfold packetTest
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => by
    simp only [mul_sub, mul_assoc]
    rw [h₀ v, ← h₁ v])

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
