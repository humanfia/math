-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalDecomposition.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalDecomposition.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PairingRescale
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.Atoms
import Submission.Obl.br3_intermediate_packet_decomposition

/-!
The intermediate decomposition, used uniformly in every affine localizer.
The constants precede the localizer scales and centers. Its coefficient
energy and all transport errors use the ORIGINAL input norm, by the exact
L2 isometry. This module applies the accepted o083 decomposition theorem.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- Concrete finite atoms, canonical coefficient tests, energy, approximation,
and all-subset transport tails at one normalized local root. -/
def HasFiniteDecomposition (R D C Q B P : ℝ) (J : ℕ) (H M : ℕ → ℝ)
    (lam s : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (f : E2 → ℂ) (N : ℝ) : Prop :=
  ∃ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ)
    (co : Fin n → ℂ) (col : Fin n → Fin J),
    (n : ℝ) ≤ C * lam ^ Q ∧
    (∀ i j, i ≠ j → col i = col j → s ≤ ‖V i - V j‖ ∨ s ≤ ‖X i - X j‖) ∧
    (∀ i, ‖V i‖ ≤ D ∧ ‖X i‖ ≤ D ∧
      PacketWindow 4 (fun k => D ^ (k + 1) * (Nat.factorial k : ℝ) ^ 5) (η i)) ∧
    (∀ i, PacketWindow 100 (fun k => (100 : ℝ) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 10)
      (fun v => star (η i v) / (C : ℂ)) ∧
      co i = (C : ℂ) * packetTest lam Φ (1 / 2) s (V i) (X i)
        (fun v => star (η i v) / (C : ℂ)) f) ∧
    (∑ i, ‖co i‖ ^ 2) ≤ C * N ^ 2 ∧
    (∀ i, lam ^ (-B) * N ^ 2 ≤ ‖co i‖ ^ 2) ∧
    ∀ (c ρ : ℝ) (W Y : E2) (ψ : E2 → ℂ),
      c ∈ Set.Icc (0 : ℝ) 1 → s ≤ ρ → ρ ≤ 1 → ‖W‖ ≤ R → ‖Y‖ ≤ R →
      PacketWindow R M ψ →
      ‖packetTest lam Φ c ρ W Y ψ
        (fun v => f v - ∑ i, co i * rootAtom lam s Φ (V i) (X i) (η i) v)‖ ≤
          C * lam ^ (-P) * N ∧
      ∀ (F : Finset (Fin n)) (T : ℝ), 2 ≤ T → ∀ k : ℕ,
        ‖packetTest lam Φ c ρ W Y ψ (fun v =>
          ∑ i ∈ F.filter (fun i => T * s ≤ ‖Y - X i - (c - 1 / 2) • V i‖),
            co i * rootAtom lam s Φ (V i) (X i) (η i) v)‖ ≤
          H k * T ^ (-((k : ℝ) + 1)) * N

/-- The registered decomposition theorem in the local packet notation. -/
theorem uniform_finite_decomposition (R a₀ a₁ A P : ℝ)
    (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hP : 0 < P) (M : ℕ → ℝ) :
    ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ),
      R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧ (∀ k, 0 ≤ H k) ∧
      ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = lam ^ (-(1 : ℝ) / 2) →
      ∀ f : E2 → ℂ, MemLp f 2 volume →
      (∀ v, v ∉ Metric.closedBall 0 R → f v = 0) →
      HasFiniteDecomposition R D C Q B P J H M lam s Φ f (eLpNorm f 2 volume).toReal := by
  simpa only [PhaseHyp, PacketWindow, Submission.Obl.br3_packet_preliminary_rate.IsModelWindow,
    HasFiniteDecomposition, packetTest, rootAtom,
    Submission.Obl.br3_mixed_packet_decay_and_tails.atom]
    using Submission.br3_intermediate_packet_decomposition R a₀ a₁ A P hR ha₀ hA hP M

/-- One set of decomposition constants works for EVERY affine localizer.
The rescaled phase has constant `4*A`, and both energy and error use the
original input L2 norm. -/
theorem uniform_local_decomposition (R a₀ a₁ A P : ℝ)
    (hR : 1 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (hP : 0 < P) (M : ℕ → ℝ) :
    ∃ (D C Q B : ℝ) (J : ℕ) (H : ℕ → ℝ),
      R ≤ D ∧ 1 ≤ D ∧ 0 < C ∧ 0 ≤ Q ∧ 0 ≤ B ∧ 0 < J ∧ (∀ k, 0 ≤ H k) ∧
      ∀ (lam sv sc Cr : ℝ) (V X : E2),
      0 < sv → sv ≤ 1 → 0 < sc → sc ≤ 1 → Cr ∈ Set.Icc (sc / 2) (1 - sc / 2) →
      2 ≤ lam * (sc * sv ^ 2) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, s = (lam * (sc * sv ^ 2)) ^ (-(1 : ℝ) / 2) →
      ∀ f : E2 → ℂ, MemLp f 2 volume →
      (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R * sv) →
      HasFiniteDecomposition R D C Q B P J H M (lam * (sc * sv ^ 2)) s
        (localPhase Φ sv sc Cr V X)
        (normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f)
        (eLpNorm f 2 volume).toReal := by
  obtain ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, hdec⟩ :=
    uniform_finite_decomposition R a₀ a₁ (4 * A) P hR ha₀ (by linarith) hP M
  refine ⟨D, C, Q, B, J, H, hRD, hD, hC, hQ, hB, hJ, hH, ?_⟩
  intro lam sv sc Cr V X hsv hsv1 hsc hsc1 hCr hlam σ hσ ζ Φ hphase s hs f hf hsupp
  have hp := phaseHyp_localPhase hphase hA hsv hsv1 hsc hsc1 hCr V X
  have hφ : Continuous (fun v : E2 => Φ Cr X v) :=
    hphase.1.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have href : Continuous (fun v : E2 => lam * Φ Cr X v) := continuous_const.mul hφ
  have hlocal := memLp_normalizedLocalInput hf hsv V href
  have hsupport : ∀ v, v ∉ Metric.closedBall (0 : E2) R →
      normalizedLocalInput sv V (fun v => lam * Φ Cr X v) f v = 0 := by
    intro v hv
    by_contra hz
    exact hv (by simpa using normalizedLocalInput_support hsv V _ f hsupp v hz)
  have hd := hdec _ hlam σ hσ _ _ hp s hs _ hlocal hsupport
  simpa only [eLpNorm_normalizedLocalInput hf hsv V href] using hd

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
