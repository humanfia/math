/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileObstacle.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileObstacle.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileObstacle.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileAperture
import Submission.Lib.BR3RootSupremum.Supremum

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information (tableMeasure)

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- Applying the uniform aperture estimate to the constructed canonical
matched aperture proves the finite obstacle for the ACTUAL physical
profile and ACTUAL original-law root benchmark. -/
theorem matchedPhysicalProfile_finite_obstacle {ρ γ β κ m i v L : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hL : i + m * v + dyadicClockDepth ρ (parameterDepthLevel ρ v) ≤ L)
    (p : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (time normal : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hnorm : ∀ j, ‖V j‖ ≤ 2 ∧ ‖A j‖ ≤ 2)
    (htime : ∀ ω, time ω ∈ Set.Icc (0 : ℝ) 1) (hnormal : ∀ ω, |normal ω| ≤ 1)
    (Hupper : ∀ F : ApertureData ρ (dyadicClockDepth ρ (parameterDepthLevel ρ v)) L,
      F.score γ ≤ rootSupremum ρ γ L F.μ F.V F.A₀ + β * dyadicClockDepth ρ (parameterDepthLevel ρ v) + κ) :
    2 * i + (1 - γ) * m * v + 2 * finiteTimeProfile (tableMeasure p) particle ρ time v -
        β * dyadicClockDepth ρ (parameterDepthLevel ρ v) ≤
      matchedPhysicalProfile (tableMeasure p) particle V A ρ m time normal (matchedAperturePoint m i v) +
        rootSupremum ρ γ L (fun j => fiberMass p particle j) V A + κ +
        3 * Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨F, hn, hμ, hV, hA, hscore⟩ := exists_matchedProfile_aperture (γ := γ)
    hρ hρ1 hm hi hv hL p particle V A time normal hp hp1 hnorm htime hnormal
  have hupper := Hupper F
  subst n
  rw [eq_of_heq hμ, eq_of_heq hV, eq_of_heq hA] at hupper
  linear_combination hscore + hupper

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
