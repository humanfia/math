/- Adapted from: here:o289
Original source: x1048@d19f4f04, ProfileWindows.lean and ProfileWindowOccupancy.lean
under Submission/Obl/k4_profile_adapted_potential_completion/.
These are the current session's own original-density lemmas. -/

import Submission.Lib.K4ExactProblemOps.FiberSum

namespace Submission.Lib.K4OriginalFiberOccupancy
open MeasureTheory Set
open scoped ENNReal
noncomputable section

theorem original_coarse_density_eq_fiberSum {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu : Measure Omega)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map phi mu = (nu.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu =
      (nu.prod Measure.count).withDensity gc) :
    Submission.Lib.K4ExactProblemOps.fiberSumO m gf =ᵐ[nu.prod Measure.count] gc := by
  apply (withDensity_eq_iff_of_sigmaFinite
    (Submission.Lib.K4ExactProblemOps.measurable_fiberSumO m hgf).aemeasurable
    hgc.aemeasurable).mp
  calc
    _ = Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m)
        ((nu.prod Measure.count).withDensity gf) :=
      (Submission.Lib.K4ExactProblemOps.map_coarsenO_withDensity m nu hgf).symm
    _ = Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu := by
      rw [← hfine, Measure.map_map
        (Submission.Lib.K4ExactProblemOps.measurable_coarsenO m) hphi]
    _ = _ := hcoarse

/-- Typical bins in a subset of a hidden fiber are all charged to that
same full original coarse density. -/
theorem fiber_occupancy_density_lower {X : Type*} (m : ℕ)
    (g : X × ℤ → ENNReal) (x : X) (n : ℤ)
    (I : Finset (Fin (2 ^ m))) (a : ENNReal)
    (hI : ∀ i ∈ I, a ≤ g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i)) :
    (I.card : ENNReal) * a ≤ Submission.Lib.K4ExactProblemOps.fiberSumO m g (x, n) := by
  have hlo : (I.card : ENNReal) * a ≤
      ∑ i ∈ I, g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hI
  exact hlo.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ I))

/-- The profile increment bounds how many fine bins can have their typical
lower density inside one coarse fiber. -/
theorem fiber_typical_occupancy_bound {X : Type*} (m : ℕ)
    (g : X × ℤ → ENNReal) (x : X) (n : ℤ) (I : Finset (Fin (2 ^ m)))
    {N fs fr eps : ℝ} (hN : 0 < N)
    (hI : ∀ i ∈ I, ENNReal.ofReal (N ^ (-fr - eps)) ≤
      g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i))
    (hcoarse : Submission.Lib.K4ExactProblemOps.fiberSumO m g (x, n) ≤
      ENNReal.ofReal (N ^ (-fs + eps))) :
    (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  have hlo := (fiber_occupancy_density_lower m g x n I _ hI).trans hcoarse
  have hreal : (I.card : ℝ) * N ^ (-fr - eps) ≤ N ^ (-fs + eps) := by
    apply (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hN.le _)).mp
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg I.card), ENNReal.ofReal_natCast] using hlo
  have hpower : N ^ (fr - fs + 2 * eps) * N ^ (-fr - eps) = N ^ (-fs + eps) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hN (-fr - eps))).mp
  rwa [hpower]

/-- The same bound holds almost everywhere under the original sample law,
for every subset of the fine fiber, using the supplied coarse density. -/
theorem original_typical_fiber_occupancy {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu : Measure Omega)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map phi mu = (nu.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu =
      (nu.prod Measure.count).withDensity gc)
    {N fs fr eps : ℝ} (hN : 0 < N) :
    ∀ᵐ p ∂mu, ∀ I : Finset (Fin (2 ^ m)),
      (∀ i ∈ I, ENNReal.ofReal (N ^ (-fr - eps)) ≤
        gf ((phi p).1, Submission.Lib.K4ExactProblemOps.fineIdx m
          (Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) i)) →
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤
        ENNReal.ofReal (N ^ (-fs + eps)) →
      (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  have heq := original_coarse_density_eq_fiberSum nu mu phi hphi m gf gc hgf hgc hfine hcoarse
  have hac : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu ≪
      nu.prod Measure.count := by
    rw [hcoarse]
    exact withDensity_absolutelyContinuous _ _
  have hsample := ae_of_ae_map
    ((Submission.Lib.K4ExactProblemOps.measurable_coarsenO m).comp hphi).aemeasurable
    (hac.ae_eq heq)
  filter_upwards [hsample] with p hp
  intro I hI hcap
  exact fiber_typical_occupancy_bound m gf (phi p).1
    (Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) I hN hI (hp.le.trans hcap)


end
end Submission.Lib.K4OriginalFiberOccupancy
