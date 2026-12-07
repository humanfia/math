/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedProfileObstacleLimit.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedProfileObstacleLimit.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileObstacleLimit.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileObstacle

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory Filter Topology
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3PacketFinite.Information (tableMeasure)

lemma dyadicClockDepth_parameter_tendsto {ρ : ℕ → ℝ} {v : ℝ}
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0)) (hv : 0 ≤ v) :
    Tendsto (fun l => dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v)) atTop (𝓝 v) := by
  have he := (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).const_div_atTop (Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds.add he :
      Tendsto (fun l => v + Real.log 2 / Real.log (1 / ρ l)) atTop (𝓝 (v + 0))))
  · intro l
    exact (dyadicClockDepth_parameter_bounds (hρ l) (hρ1 l) hv).1
  · intro l
    exact (dyadicClockDepth_parameter_bounds (hρ l) (hρ1 l) hv).2.le

variable {Ω : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, Nonempty (Ω l)]
  [∀ l, MeasurableSpace (Ω l)] [∀ l, MeasurableSingletonClass (Ω l)] {n : ℕ → ℕ}

/-- The canonical finite-aperture construction passes the actual uniform
rate bound to the physical profile limit. The original root benchmarks
and the time profiles converge on this SAME sequence of probability laws. -/
theorem matchedPhysicalProfile_limiting_obstacle
    {ρ κ : ℕ → ℝ} {γ β m i v L value timeValue rootValue : ℝ}
    (p : ∀ l, Ω l → ℝ) (particle : ∀ l, Ω l → Fin (n l))
    (V A : ∀ l, Fin (n l) → ℂ) (time normal : ∀ l, Ω l → ℝ)
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hstrict : i + m * v + v < L)
    (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (hnorm : ∀ l j, ‖V l j‖ ≤ 2 ∧ ‖A l j‖ ≤ 2)
    (htime : ∀ l ω, time l ω ∈ Set.Icc (0 : ℝ) 1) (hnormal : ∀ l ω, |normal l ω| ≤ 1)
    (hκ : Tendsto κ atTop (𝓝 0))
    (Hupper : ∀ᶠ l in atTop,
      ∀ F : ApertureData (ρ l) (dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v)) L,
        F.score γ ≤ rootSupremum (ρ l) γ L F.μ F.V F.A₀ +
          β * dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v) + κ l)
    (hprofile : Tendsto (fun l => matchedPhysicalProfile (tableMeasure (p l)) (particle l) (V l) (A l)
      (ρ l) m (time l) (normal l) (matchedAperturePoint m i v)) atTop (𝓝 value))
    (htimeProfile : Tendsto (fun l => finiteTimeProfile (tableMeasure (p l)) (particle l) (ρ l) (time l) v)
      atTop (𝓝 timeValue))
    (hroot : Tendsto (fun l => rootSupremum (ρ l) γ L
      (fun j => fiberMass (p l) (particle l) j) (V l) (A l)) atTop (𝓝 rootValue)) :
    2 * i + (1 - γ) * m * v + 2 * timeValue - β * v ≤ value + rootValue := by
  have hclock := dyadicClockDepth_parameter_tendsto hρ hρ1 hlim hv
  have hLl : Tendsto (fun l => i + m * v + dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v))
      atTop (𝓝 (i + m * v + v)) := tendsto_const_nhds.add hclock
  have hhor : ∀ᶠ l in atTop, i + m * v + dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v) ≤ L :=
    (hLl.eventually (gt_mem_nhds hstrict)).mono (fun _ h => h.le)
  have herr : Tendsto (fun l => 3 * Real.log 16 / Real.log (1 / ρ l)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim)
  have hleft : Tendsto (fun l =>
      2 * i + (1 - γ) * m * v + 2 * finiteTimeProfile (tableMeasure (p l)) (particle l) (ρ l) (time l) v -
        β * dyadicClockDepth (ρ l) (parameterDepthLevel (ρ l) v))
      atTop (𝓝 (2 * i + (1 - γ) * m * v + 2 * timeValue - β * v)) :=
    (tendsto_const_nhds.add (htimeProfile.const_mul 2)).sub (hclock.const_mul β)
  have hright : Tendsto (fun l =>
      matchedPhysicalProfile (tableMeasure (p l)) (particle l) (V l) (A l) (ρ l) m (time l) (normal l)
          (matchedAperturePoint m i v) +
        rootSupremum (ρ l) γ L (fun j => fiberMass (p l) (particle l) j) (V l) (A l) + κ l +
        3 * Real.log 16 / Real.log (1 / ρ l)) atTop (𝓝 (value + rootValue)) := by
    simpa only [add_zero] using ((hprofile.add hroot).add hκ).add herr
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [Hupper, hhor] with l hu hL
  exact matchedPhysicalProfile_finite_obstacle (hρ l) (hρ1 l) hm hi hv hL
    (p l) (particle l) (V l) (A l) (time l) (normal l) (hp l) (hp1 l) (hnorm l) (htime l) (hnormal l) hu

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
