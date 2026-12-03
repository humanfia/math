/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicComposition.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicStatistics
import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicRootComposition
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

attribute [local instance] anisotropicObservationDecidableEq

variable {γ ρ t L b a d : ℝ}

abbrev AnisoRootFamily (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ) :=
  ∀ q : AnisoCell F N d, RootObservation ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
    (anisoParticleLaw F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q)

/-- Actual finite root tests approach the exact conditional suprema; the
finite alphabet may depend on the coarse cell. -/
theorem exists_anisoRootFamily {η : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hhor : 0 ≤ a - b - d + (t - dyadicTimeDepth ρ N)) (hη : 0 < η) :
    ∃ O : AnisoRootFamily F N d, ∀ q,
      rootSupremum ρ γ (a - b - d + (t - dyadicTimeDepth ρ N))
        (anisoParticleLaw F N d q) (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q) - η <
        (O q).score := by
  classical
  have H (q : AnisoCell F N d) := exists_rootObservation_near_supremum
    (anisoParticleLaw_nonneg F N d q) hhor hη
    (rootBound_twice_horizon hρ hρ1 hγ hγ1 (anisoParticleLaw F N d q)
      (anisoLocalVelocity F N d q) (anisoLocalPosition F N d q)
      (anisoParticleLaw_nonneg F N d q) (anisoParticleLaw_sum F N d q))
  choose O hO using H
  exact ⟨O, hO⟩

/-- The local roots compose into an actual earlier aperture on the
original particle law and physical coordinates, at horizon a+t. -/
theorem exists_anisoRootComposition
    (F : ApertureTable γ ρ t L b a) (N : ℕ) (d : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2) (O : AnisoRootFamily F N d) :
    ∃ G : ApertureData ρ (dyadicTimeDepth ρ N) (a + t),
      G.n = F.n ∧ HEq G.μ F.μ ∧ HEq G.V F.V ∧ HEq G.A₀ F.A₀ ∧ (∀ j, b ≤ G.b j) ∧
      (apertureWeight γ b (b + d) +
        (2 * Obs.condEnt (Function.uncurry F.p) (fun ω => dyadicTimeCell N (F.c ω.2)) Prod.fst -
          Obs.mutInf (Function.uncurry F.p) Prod.fst (anisoObservation F N d)) / Real.log (1 / ρ)) +
        (∑ q, anisoMass F N d q * (O q).score) ≤ G.score γ + Real.log 16 / Real.log (1 / ρ) := by
  classical
  let r := dyadicTimeDepth ρ N
  let O' (q : AnisoCell F N d) : RootObservation ρ γ (a + t - r - b - d)
      (anisoParticleLaw F N d q)
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) (anisoFrame F N d q)
        (anisoVelocityCenter F N d q) (F.V i))
      (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) (anisoFrame F N d q)
        ((ρ ^ r)⁻¹ • anisoPositionCenter F N d q)
        ((ρ ^ r)⁻¹ • (F.A₀ i + anisoTimeCenter F N d q • F.V i))) := {
    O q with
    shape := by
      intro j
      have hh := (O q).shape j
      dsimp only [r]
      exact ⟨hh.1, hh.2.1, by linarith [hh.2.2.1], hh.2.2.2⟩
    compat := by
      intro i j hij
      simpa only [anisotropicCoordinates_scaled_rpow hρ, anisoLocalVelocity, anisoLocalPosition, r] using (O q).compat i j hij
  }
  obtain ⟨G, hn, hμ, hV, hA, hmin, hs⟩ := exists_anisotropic_root_composition_with_min_depth
    (Bmin := b) (r := r) (L := a + t) hρ hρ1 hγ F.μ (anisoParticleLaw F N d)
    (anisoMass F N d) (fun _ => b) (fun _ => d) (anisoTimeCenter F N d) F.V F.A₀
    (anisoFrame F N d) (anisoVelocityCenter F N d) (anisoPositionCenter F N d)
    (anisoMass_nonneg F N d) (anisoMass_sum F N d) (anisoParticleLaw_sum F N d)
    (anisoParticleLaw_mixture F N d) (fun _ => hb) (fun _ => le_rfl) (fun _ => hd)
    (anisoFrame_norm F N d) hnorm (anisoTimeCenter_range F N d) (anisoTimeCenter_sep F hρ hρ1 N d) O'
  have hscore (q : AnisoCell F N d) : (O' q).score = (O q).score := rfl
  simp only [hscore, mul_add, sum_add_distrib, ← sum_mul, anisoMass_sum F N d, one_mul,
    anisoParticleLaw_information F N d] at hs
  have htime := anisoParticleLaw_time F N d
  refine ⟨G, hn, hμ, hV, hA, hmin, ?_⟩
  linear_combination (norm := ring_nf) hs - (2 / Real.log (1 / ρ)) * htime
  norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws
