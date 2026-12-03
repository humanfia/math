-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/InputEnergy.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/InputEnergy.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CutInput
import Submission.Obl.br3_packet_preliminary_rate.ScaleAtoms

/-! Uniform energy of the literal localized input, from ACCEPTED synthesis
Bessel. The bound holds for every subset using the same constant. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory
open scoped BigOperators

/-- The actual L2 energy of every root-source restriction is bounded by its
literal coefficient energy. No source count or frequency enters C. -/
theorem uniform_root_subset_input_energy (R a₀ a₁ A : ℝ)
    (hR : 0 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        s ≤ ‖V i - V j‖ ∨ (lam * s)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, PacketWindow R M (η i)) → ∀ (co : Fin n → ℂ) (F : Finset (Fin n)),
      (eLpNorm (fun v => ∑ i ∈ F, co i * rootAtom lam s Φ (V i) (X i) (η i) v)
        2 volume).toReal ^ 2 ≤ C * ∑ i ∈ F, ‖co i‖ ^ 2 := by
  obtain ⟨C, hC, henergy⟩ :=
    Submission.Obl.br3_packet_preliminary_rate.exists_scale_synthesis_bound
      R a₀ a₁ A hR ha₀ hA J M
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hphase s hs hs1 n V X η col hsep hη co F
  classical
  let coF : Fin n → ℂ := fun i => if i ∈ F then co i else 0
  have hb := henergy lam hlam σ hσ ζ Φ hphase (1 / 2) (by norm_num) s hs hs1
    n V X η coF col hsep hη
  have hsum : Submission.Obl.br3_packet_preliminary_rate.scaleSynthesis
      Φ lam (1 / 2) s V X η coF =
      (fun v => ∑ i ∈ F, co i * rootAtom lam s Φ (V i) (X i) (η i) v) := by
    funext v
    simp [Submission.Obl.br3_packet_preliminary_rate.scaleSynthesis,
      Submission.Obl.br3_packet_preliminary_rate.modelAtom, coF, rootAtom,
      Submission.Obl.br3_mixed_packet_decay_and_tails.atom,
      ite_mul, Finset.sum_ite_mem]
  rw [hsum] at hb
  have he : (∑ i, ‖coF i‖ ^ 2) = ∑ i ∈ F, ‖co i‖ ^ 2 := by
    have hpoint (i : Fin n) : ‖coF i‖ ^ 2 = if i ∈ F then ‖co i‖ ^ 2 else 0 := by
      by_cases hi : i ∈ F <;> simp [coF, hi]
    simp_rw [hpoint]
    simp
  rw [he] at hb
  exact hb

/-- The input in the physical cut factory has a uniform energy bound by
the coefficient energy of its ACTUAL source-center cutoff, simultaneously
for all centers and all cutoff radii. -/
theorem uniform_velocity_cut_input_energy (R a₀ a₁ A : ℝ)
    (hR : 0 ≤ R) (ha₀ : 0 < a₀) (hA : 1 ≤ A) (J : ℕ) (M : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (col : Fin n → Fin J),
      (∀ i j, i ≠ j → col i = col j →
        s ≤ ‖V i - V j‖ ∨ (lam * s)⁻¹ ≤ ‖X i - X j‖) →
      (∀ i, PacketWindow R M (η i)) →
      ∀ (co : Fin n → ℂ) (F : Finset (Fin n)) (VJ : E2) (sv B : ℝ),
      (eLpNorm (velocityCutInput F lam s Φ V X η co VJ sv B) 2 volume).toReal ^ 2 ≤
        C * ∑ i ∈ F.filter (fun i => ‖V i - VJ‖ ≤ B * sv), ‖co i‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := uniform_root_subset_input_energy R a₀ a₁ A hR ha₀ hA J M
  refine ⟨C, hC, ?_⟩
  intro lam hlam σ hσ ζ Φ hphase s hs hs1 n V X η col hsep hη co F VJ sv B
  exact hb lam hlam σ hσ ζ Φ hphase s hs hs1 n V X η col hsep hη co _

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
