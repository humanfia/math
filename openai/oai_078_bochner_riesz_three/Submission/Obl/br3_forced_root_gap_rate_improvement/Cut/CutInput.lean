-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/CutInput.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/CutInput.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PhysicalDecomposition
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CutLocalization

/-! A concrete input factory for every affine cut. Source localization,
L2 regularity, bounded support, the actual finite decomposition, and exact
comparison with the original synthesis all use constants fixed BEFORE the
frequency/localizer/source family. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

def cutSourceRadius (R Rη : ℝ) : ℝ := 3 * R + 8 + Rη
def cutInputRadius (R Rη : ℝ) : ℝ := cutSourceRadius R Rη + Rη + 1

noncomputable def velocityCutInput {n : ℕ} (F : Finset (Fin n)) (lam s : ℝ)
    (Φ : ℝ → E2 → E2 → ℝ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (VJ : E2) (sv B : ℝ) (v : E2) : ℂ :=
  ∑ i ∈ F.filter (fun i => ‖V i - VJ‖ ≤ B * sv),
    co i * rootAtom lam s Φ (V i) (X i) (η i) v

/-- Uniform physical cut decomposition of a concrete localized original
packet sum. Every test in the central region agrees EXACTLY with its test
of the original input, including the retained canonical analysis tests. -/
theorem uniform_cut_input_decomposition (R Rη a₀ a₁ A P : ℝ)
    (hR : 1 ≤ R) (hRη : 0 ≤ Rη) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hP : 0 < P)
    (M : ℕ → ℝ) :
    ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ),
      cutInputRadius R Rη ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧
      (∀ k, 0 ≤ H k) ∧
      ∀ (lam sv sc Cr : ℝ) (VJ XJ : E2),
      0 < sv → sv ≤ 1 → 0 < sc → sc ≤ 1 → Cr ∈ Set.Icc (sc / 2) (1 - sc / 2) →
      2 ≤ lam * (sc * sv ^ 2) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = (lam * (sc * sv ^ 2)) ^ (-(1 : ℝ) / 2) →
      ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ sv →
      ∀ (n : ℕ) (F : Finset (Fin n)) (V X : Fin n → E2)
        (η : Fin n → E2 → ℂ) (co : Fin n → ℂ),
      (∀ i ∈ F, Continuous (η i) ∧ ∀ z, η i z ≠ 0 → ‖z‖ ≤ Rη) →
      let f := velocityCutInput F lam s₀ Φ V X η co VJ sv (cutSourceRadius R Rη)
      MemLp f 2 volume ∧
      (∀ v, f v ≠ 0 → ‖v - VJ‖ ≤ cutInputRadius R Rη * sv) ∧
      HasPhysicalFiniteDecomposition (cutInputRadius R Rη) D C Q B P J H M
        lam sv sc Cr s VJ XJ Φ f (eLpNorm f 2 volume).toReal ∧
      ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ), 0 < ρ → ρ ≤ sv →
        ‖W - VJ‖ ≤ (2 * R + 4) * sv → (∀ z, ψ z ≠ 0 → ‖z‖ ≤ R + 4) →
        packetTest lam Φ c ρ W Y ψ f = packetTest lam Φ c ρ W Y ψ
          (fun v => ∑ i ∈ F, co i * rootAtom lam s₀ Φ (V i) (X i) (η i) v) := by
  have hRad : 1 ≤ cutInputRadius R Rη := by
    dsimp [cutInputRadius, cutSourceRadius]
    linarith
  obtain ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, hdec⟩ :=
    uniform_physical_decomposition (cutInputRadius R Rη) a₀ a₁ A P hRad ha₀ hA hP M
  refine ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, ?_⟩
  intro lam sv sc Cr VJ XJ hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs s₀ hs₀ hs₀sv
    n F V X η co hη
  let FJ := F.filter (fun i => ‖V i - VJ‖ ≤ cutSourceRadius R Rη * sv)
  let f := velocityCutInput F lam s₀ Φ V X η co VJ sv (cutSourceRadius R Rη)
  have hf : MemLp f 2 volume := memLp_rootSynthesis FJ hphase.2.2.2.2.2 lam hs₀ V X η co
    (fun i hi => (hη i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => (hη i (Finset.mem_filter.mp hi).1).2)
  have hsupport₀ := rootSynthesis_local_support FJ lam s₀ Φ V X η co hs₀ hs₀sv hRη VJ
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (hη i (Finset.mem_filter.mp hi).1).2)
  have hsupport : ∀ v, f v ≠ 0 → ‖v - VJ‖ ≤ cutInputRadius R Rη * sv := by
    intro v hv
    apply (hsupport₀ v hv).trans
    apply mul_le_mul_of_nonneg_right _ hsv.le
    dsimp [cutInputRadius]
    linarith
  refine ⟨hf, hsupport,
    hdec lam sv sc Cr VJ XJ hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs f hf hsupport,
    ?_⟩
  intro c ρ W Y ψ hρ hρsv hW hψ
  have ht := packetTest_velocity_restrict F lam (1 / 2) c Φ V X η co W Y VJ ψ
    hs₀ hρ hs₀sv hρsv hRη (by linarith : 0 ≤ R + 4)
    (fun i hi => (hη i hi).2) hψ hW
    (by dsimp [cutSourceRadius]; linarith : (2 * R + 4) + (R + 4) + Rη ≤ cutSourceRadius R Rη)
  change packetTest lam Φ c ρ W Y ψ (fun v =>
    ∑ i ∈ F.filter (fun i => ‖V i - VJ‖ ≤ cutSourceRadius R Rη * sv),
      co i * rootAtom lam s₀ Φ (V i) (X i) (η i) v) = _
  simpa only [rootAtom, Submission.Obl.br3_mixed_packet_decay_and_tails.atom, timeAtom] using ht.symm

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
