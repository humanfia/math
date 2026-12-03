-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/TransverseCaps.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.SourceCaps
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3RootAlignment.NormalStrips

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

namespace PacketSystem

/-- Nonzero original source atoms in two normal strips in EACH root
column. The centers may differ between the two frames. -/
noncomputable def transverseRootSources (S : PacketSystem) (e C : ℝ)
    (r₁ r₂ zv₁ zv₂ zx₁ zx₂ : ℂ) : Finset (Fin S.n) := by
  classical
  exact Finset.univ.filter fun i => S.co i ≠ 0 ∧
    |((planeComplex (S.V i) - zv₁) * r₁).im| ≤ C * S.ε ^ e ∧
    |((planeComplex (S.V i) - zv₂) * r₂).im| ≤ C * S.ε ^ e ∧
    |((planeComplex (S.X i) - zx₁) * r₁).im| ≤ C * S.ε ^ e ∧
    |((planeComplex (S.X i) - zx₂) * r₂).im| ≤ C * S.ε ^ e

/-- Uniformly absorb the fixed transverse-intersection factor. The
literal intersection is contained in ONE isotropic cap of the original
root source, so its cap-count bound applies to every biased sample law. -/
theorem exists_transverse_root_count_precision {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g e d : ℝ, 0 ≤ d → 0 ≤ e - d - η → e - d - η ≤ S.HP / 2 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w (e - d - η) (e - d - η)).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ (e - d - η) (e - d - η))) →
      ∀ (r₁ r₂ zv₁ zv₂ zx₁ zx₂ : ℂ), ‖r₁‖ = 1 → ‖r₂‖ = 1 →
        S.ε ^ d ≤ |(r₂ / r₁).im| →
        ((transverseRootSources S e C r₁ r₂ zv₁ zv₂ zx₁ zx₂).card : ℝ) ≤
          (1 / S.ε) ^ (g - 2 * e + 2 * d + 2 * η) := by
  classical
  refine ⟨Real.exp (-Real.log (6 * C) / η), Real.exp_pos _, ?_⟩
  intro S hε hsmall γ g e d hd hdepth hHP hcount r₁ r₂ zv₁ zv₂ zx₁ zx₂ hr₁ hr₂ hangle
  have hε1 : S.ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hε0 := hsmall.trans_le (min_le_left _ _)
  have hlog := Real.log_lt_log hε hε0
  rw [Real.log_exp] at hlog
  have hlog' := (lt_div_iff₀ hη).mp hlog
  have hcost : (6 * C) * S.ε ^ η ≤ 1 := by
    apply (Real.log_le_log_iff (by positivity : 0 < (6 * C) * S.ε ^ η) zero_lt_one).mp
    rw [Real.log_one, Real.log_mul (mul_pos (by norm_num) hC).ne'
      (Real.rpow_pos_of_pos hε η).ne', Real.log_rpow hε]
    linarith
  have hfactor : 6 * C * S.ε ^ (e - d) ≤ S.ε ^ (e - d - η) := by
    have heq : S.ε ^ (e - d) = S.ε ^ η * S.ε ^ (e - d - η) := by
      rw [← Real.rpow_add hε]
      congr 1
      ring
    rw [heq]
    nlinarith [Real.rpow_pos_of_pos hε (e - d - η)]
  let F := transverseRootSources S e C r₁ r₂ zv₁ zv₂ zx₁ zx₂
  by_cases hF : F.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hF
    have hi₀' := (Finset.mem_filter.mp hi₀).2
    have hsub : F ⊆ activeRootCap S LinearIsometry.id (S.V i₀) (S.X i₀)
        (e - d - η) (e - d - η) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hV := Submission.Lib.BR3RootAlignment.Cut.normal_strip_intersection_distance hC hε hε1.le hd hr₁ hr₂ hangle
        hi'.2.1 hi₀'.2.1 hi'.2.2.1 hi₀'.2.2.1
      have hX := Submission.Lib.BR3RootAlignment.Cut.normal_strip_intersection_distance hC hε hε1.le hd hr₁ hr₂ hangle
        hi'.2.2.2.1 hi₀'.2.2.2.1 hi'.2.2.2.2 hi₀'.2.2.2.2
      have hV' : ‖S.V i - S.V i₀‖ ≤ S.ε ^ (e - d - η) := by
        rw [← map_sub, planeComplex_norm] at hV
        exact hV.trans hfactor
      have hX' : ‖S.X i - S.X i₀‖ ≤ S.ε ^ (e - d - η) := by
        rw [← map_sub, planeComplex_norm] at hX
        exact hX.trans hfactor
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hi'.1, ?_, ?_⟩
      · exact ⟨(abs_coord_le_norm _ 0).trans hV', (abs_coord_le_norm _ 1).trans hV'⟩
      · exact ⟨(abs_coord_le_norm _ 0).trans hX', (abs_coord_le_norm _ 1).trans hX'⟩
    have hc := hcount LinearIsometry.id (S.V i₀) (S.X i₀)
    have heq : g - apWeight γ (e - d - η) (e - d - η) = g - 2 * e + 2 * d + 2 * η := by
      dsimp [apWeight]
      ring
    rw [heq] at hc
    exact (show (F.card : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans hc
  · have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change (F.card : ℝ) ≤ _
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos (one_div_pos.mpr hε) _).le

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
