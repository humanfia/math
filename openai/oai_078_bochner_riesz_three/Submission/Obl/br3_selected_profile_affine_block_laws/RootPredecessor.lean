/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RootPredecessor.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseKernels

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_fixed_shape_cap_standardization

noncomputable def coarseVelocityCenter {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) : ℂ :=
  gridOrigin (ρ ^ b) q.val.2.1

noncomputable def coarsePositionCenter {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) : ℂ :=
  gridOrigin (ρ ^ b * dyadicTimeWidth N) q.val.2.2

noncomputable def coarseLocalVelocity {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) (i : Fin F.n) : ℂ :=
  (ρ ^ b)⁻¹ • (F.V i - coarseVelocityCenter F N q)

noncomputable def coarseLocalPosition {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ)
    (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) (i : Fin F.n) : ℂ :=
  (ρ ^ (b + dyadicTimeDepth ρ N))⁻¹ •
    (F.A₀ i + coarseTimeCenter F N q • F.V i - coarsePositionCenter F N q)

abbrev CoarseRootFamily {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (N : ℕ) :=
  ∀ q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c,
    RootObservation ρ γ (L - b - dyadicTimeDepth ρ N)
      (coarseParticleLaw F N q) (coarseLocalVelocity F N q) (coarseLocalPosition F N q)

/-- Choose actual finite root tests on every coarse cell. The root alphabets
may differ from cell to cell and no uniform alphabet bound is imposed. -/
theorem exists_coarse_root_family {γ ρ t L b a η : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (N : ℕ)
    (hH : 0 ≤ L - b - dyadicTimeDepth ρ N) (hη : 0 < η) :
    ∃ O : CoarseRootFamily F N, ∀ q,
      rootSupremum ρ γ (L - b - dyadicTimeDepth ρ N)
        (coarseParticleLaw F N q) (coarseLocalVelocity F N q) (coarseLocalPosition F N q) - η <
        (O q).score := by
  classical
  have H (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c) :=
    exists_rootObservation_near_supremum (coarseParticleLaw_nonneg F N q) hH hη
      (rootBound_twice_horizon hρ hρ1 hγ hγ1 (coarseParticleLaw F N q)
        (coarseLocalVelocity F N q) (coarseLocalPosition F N q)
        (coarseParticleLaw_nonneg F N q) (coarseParticleLaw_sum F N q))
  choose O hO using H
  exact ⟨O, hO⟩

/-- Compose the local roots into a genuine earlier aperture. This keeps the
original particle coordinates and marginal, and uses the actual coarse time. -/
noncomputable def coarseRootPredecessor {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (N : ℕ) (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (O : CoarseRootFamily F N) : ApertureData ρ (dyadicTimeDepth ρ N) L :=
  compose_root_observations scalarRectanglePullback hρ hb F.μ (coarseParticleLaw F N)
    (coarseMass F N) F.V F.A₀ (coarseVelocityCenter F N) (coarsePositionCenter F N)
    (coarseTimeCenter F N) (coarseMass_nonneg F N) (coarseMass_sum F N)
    (coarseParticleLaw_sum F N) (coarseParticleLaw_mixture F N) hnorm
    (coarseTimeCenter_range F N) (coarseTimeCenter_sep F hρ hρ1 N) O

/-- The predecessor score has the exact retained coarse-information and
coarse-time contributions. All its local roots are the chosen finite tests. -/
theorem coarseRootPredecessor_score {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b)
    (N : ℕ) (hnorm : ∀ i, ‖F.V i‖ ≤ 2 ∧ ‖F.A₀ i‖ ≤ 2)
    (O : CoarseRootFamily F N) :
    (coarseRootPredecessor F hρ hρ1 hb N hnorm O).score γ =
      2 * b - tableInformation (fun i q => coarseMass F N q * coarseParticleLaw F N q i) /
        Real.log (1 / ρ) + (∑ q, coarseMass F N q * (O q).score) -
      2 * (∑ i, ∑ q, (coarseMass F N q * coarseParticleLaw F N q i) *
        Real.log (fiberMass (fun q => coarseMass F N q * coarseParticleLaw F N q i)
          (coarseTimeCenter F N) (coarseTimeCenter F N q) / F.μ i)) / Real.log (1 / ρ) :=
  compose_root_observations_score scalarRectanglePullback hρ hb F.μ (coarseParticleLaw F N)
    (coarseMass F N) F.V F.A₀ (coarseVelocityCenter F N) (coarsePositionCenter F N)
    (coarseTimeCenter F N) (coarseMass_nonneg F N) (coarseMass_sum F N)
    (coarseParticleLaw_sum F N) (coarseParticleLaw_mixture F N) hnorm
    (coarseTimeCenter_range F N) (coarseTimeCenter_sep F hρ hρ1 N) O

end Submission.Obl.br3_selected_profile_affine_block_laws
