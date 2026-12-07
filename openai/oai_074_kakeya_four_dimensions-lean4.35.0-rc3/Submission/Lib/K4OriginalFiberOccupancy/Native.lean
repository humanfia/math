/- Adapted from: here:o289
Original source: x1048@d19f4f04,
Submission/Obl/k4_profile_adapted_potential_completion/NativeProfileWindows.lean. -/

import Submission.Lib.K4OriginalFiberOccupancy.Basic
import Submission.Lib.K4ChartLifting.NormCompare

/-! The window comparison for the literal native observations. -/

namespace Submission.Lib.K4OriginalFiberOccupancy.NativeProfileWindows

open MeasureTheory
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The native hidden observation coarsens by the exact dyadic fiber map. -/
theorem coarsen_native_observation {N s r : ℝ} (hN : 1 ≤ N) (hsr : s ≤ r)
    (B : ℝ) (m : ℕ) (hm : binRatio N s r = 2 ^ m) :
    Submission.Lib.K4ExactProblemOps.coarsenO m ∘ obs B (dyWidth N r) =
      obs B (dyWidth N s) := by
  funext p
  have hc := obs_coarsen B hN hsr p
  rw [hm] at hc
  exact hc.symm

/-- The two actual native density identities give the exact original
fine-fiber sum almost everywhere in the native reference measure. -/
theorem native_coarse_density_eq_fiberSum (mu : Measure Incidence)
    {N s r : ℝ} (hN : 1 ≤ N) (hsr : s ≤ r) (B : ℝ)
    (m : ℕ) (hm : binRatio N s r = 2 ^ m)
    (gf gc : (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal)
    (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map (obs B (dyWidth N r)) mu =
      (volume.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (obs B (dyWidth N s)) mu =
      (volume.prod Measure.count).withDensity gc) :
    Submission.Lib.K4ExactProblemOps.fiberSumO m gf =ᵐ[volume.prod Measure.count] gc := by
  apply original_coarse_density_eq_fiberSum volume mu (obs B (dyWidth N r))
    (measurable_obs _ _) m gf gc hgf hgc hfine
  rw [coarsen_native_observation hN hsr B m hm]
  exact hcoarse

/-- At actual native observations, a typical coarse density bounds the
number of typical surviving fine bins, uniformly over every subfamily. -/
theorem native_typical_fiber_occupancy (mu : Measure Incidence)
    {N s r fs fr eps : ℝ} (hN : 1 ≤ N) (hsr : s ≤ r) (B : ℝ)
    (m : ℕ) (hm : binRatio N s r = 2 ^ m)
    (gf gc : (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal)
    (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map (obs B (dyWidth N r)) mu =
      (volume.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (obs B (dyWidth N s)) mu =
      (volume.prod Measure.count).withDensity gc) :
    ∀ᵐ p ∂mu, ∀ I : Finset (Fin (2 ^ m)),
      (∀ i ∈ I, ENNReal.ofReal (N ^ (-fr - eps)) ≤
        gf ((obs B (dyWidth N r) p).1, Submission.Lib.K4ExactProblemOps.fineIdx m
          (obs B (dyWidth N s) p).2 i)) →
      gc (obs B (dyWidth N s) p) ≤ ENNReal.ofReal (N ^ (-fs + eps)) →
      (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  have hid := coarsen_native_observation hN hsr B m hm
  have hmap : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘
      obs B (dyWidth N r)) mu = (volume.prod Measure.count).withDensity gc := by
    rw [hid]
    exact hcoarse
  have ho := original_typical_fiber_occupancy (fs := fs) (fr := fr) (eps := eps)
    volume mu (obs B (dyWidth N r)) (measurable_obs _ _) m gf gc hgf hgc hfine hmap
    (lt_of_lt_of_le zero_lt_one hN)
  filter_upwards [ho] with p hp
  have hc : Submission.Lib.K4ExactProblemOps.coarsenO m (obs B (dyWidth N r) p) =
      obs B (dyWidth N s) p := congrFun hid p
  have hcbin : Submission.Lib.K4ExactProblemOps.coarseIdx m
      (obs B (dyWidth N r) p).2 = (obs B (dyWidth N s) p).2 := congrArg Prod.snd hc
  simpa only [hcbin, hc] using hp

end
end Submission.Lib.K4OriginalFiberOccupancy.NativeProfileWindows
