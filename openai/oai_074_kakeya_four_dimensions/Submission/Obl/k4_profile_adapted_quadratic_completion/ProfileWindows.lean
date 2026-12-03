/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04;
source: Submission/Obl/k4_profile_adapted_potential_completion/ProfileWindows.lean. These are this session's original profile-window lemmas. -/

import Submission.Lib.K4OriginalFiberOccupancy.Basic
import Submission.Obl.k4_finite_affine_parent_sources.ProfileNumerics

/-!
# Filled hidden windows and the profile tolerance

A filled dyadic window is a full fiber of the original hidden observation.
Counting its typical fine-bin densities against its coarse density bounds
its logarithmic length.  This file records that comparison, keeping the two
profile errors and the two density errors explicit.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- A lower density in every fine bin is charged to the same coarse fiber. -/
theorem filled_fiber_density_lower {X : Type*} (m : ℕ)
    (g : X × ℤ → ENNReal) (x : X) (n : ℤ) (a : ENNReal)
    (hfill : ∀ i : Fin (2 ^ m),
      a ≤ g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i)) :
    (2 ^ m : ENNReal) * a ≤ Submission.Lib.K4ExactProblemOps.fiberSumO m g (x, n) := by
  simpa only [Submission.Lib.K4ExactProblemOps.fiberSumO, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hfill i)

/-- A filled window at typical fine and coarse densities pays one error at each scale. -/
theorem filled_window_profile_gap {N s r fs fr eps : ℝ} (hN : 1 < N)
    (hwindow : N ^ (r - s) * N ^ (-fr - eps) ≤ N ^ (-fs + eps)) :
    r - s ≤ fr - fs + 2 * eps := by
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  rw [← Real.rpow_add hNpos] at hwindow
  have h := (Real.rpow_le_rpow_left_iff hN).mp hwindow
  linarith

/-- A full dyadic hidden fiber cannot be longer than the density-profile increment. -/
theorem filled_dyadic_window_profile_gap {X : Type*} (m : ℕ)
    (g : X × ℤ → ENNReal) (x : X) (n : ℤ)
    {N s r fs fr eps : ℝ} (hN : 1 < N)
    (hcount : N ^ (r - s) ≤ (2 : ℝ) ^ m)
    (hfill : ∀ i : Fin (2 ^ m),
      ENNReal.ofReal (N ^ (-fr - eps)) ≤
        g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i))
    (hcoarse : Submission.Lib.K4ExactProblemOps.fiberSumO m g (x, n) ≤
      ENNReal.ofReal (N ^ (-fs + eps))) :
    r - s ≤ fr - fs + 2 * eps := by
  apply filled_window_profile_gap hN
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hlo := filled_fiber_density_lower m g x n _ hfill
  have hmul : ENNReal.ofReal (N ^ (r - s) * N ^ (-fr - eps)) ≤
      ENNReal.ofReal (N ^ (-fs + eps)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hcount) le_rfl).trans ?_
    simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using hlo.trans hcoarse
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hNpos.le _)).mp hmul

/-- Dyadic rounding can be charged as an additive exponent loss. -/
theorem filled_dyadic_window_profile_gap_with_rounding {X : Type*} (m : ℕ)
    (g : X × ℤ → ENNReal) (x : X) (n : ℤ)
    {N s r fs fr eps rounding : ℝ} (hN : 1 < N)
    (hcount : N ^ (r - s - rounding) ≤ (2 : ℝ) ^ m)
    (hfill : ∀ i : Fin (2 ^ m),
      ENNReal.ofReal (N ^ (-fr - eps)) ≤
        g (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i))
    (hcoarse : Submission.Lib.K4ExactProblemOps.fiberSumO m g (x, n) ≤
      ENNReal.ofReal (N ^ (-fs + eps))) :
    r - s ≤ fr - fs + 2 * eps + rounding := by
  have hcount' : N ^ ((r - rounding) - s) ≤ (2 : ℝ) ^ m := by
    convert hcount using 1
    congr 1
    ring
  have h := filled_dyadic_window_profile_gap m g x n hN hcount' hfill hcoarse
  linarith

export Submission.Lib.K4OriginalFiberOccupancy (original_coarse_density_eq_fiberSum)

/-- An approximately affine profile rules out long intervals of full dimension. -/
theorem filled_window_length_bound {f : ℝ → ℝ} {d L delta s r eps : ℝ}
    (hd : d < 1)
    (hprofile : ∀ q, 0 ≤ q → q ≤ L → |f q - f 0 - d * q| ≤ delta * L)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hfilled : r - s ≤ f r - f s + 2 * eps) :
    r - s ≤ (2 * delta * L + 2 * eps) / (1 - d) := by
  have hrelative := Submission.Obl.k4_finite_affine_parent_sources.flat_profile_difference
    f d L delta hprofile s r hs hsL hr hrL
  have hupper := (abs_le.mp hrelative).2
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  nlinarith

/-- The requested tolerance makes the profile contribution at most one five-hundredth
of the original `rho * gain * L` budget. -/
theorem profile_window_tolerance_budget {d rho gain theta delta L : ℝ}
    (hd : d < 1) (hgain : 0 ≤ gain) (hL : 0 ≤ L)
    (htheta : theta ≤ (1 - d) * rho / 1000) (hdelta : delta ≤ theta * gain) :
    2 * delta * L / (1 - d) ≤ rho * gain * L / 500 := by
  have htheta' := mul_le_mul_of_nonneg_right htheta hgain
  have hdelta' : delta ≤ (1 - d) * rho / 1000 * gain := hdelta.trans htheta'
  have hscaled := mul_le_mul_of_nonneg_right hdelta' hL
  apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
  nlinarith

/-- The remaining density slack is chosen after `tau` and keeps its own denominator. -/
theorem filled_window_length_with_repaired_tolerance {f : ℝ → ℝ}
    {d rho gain theta delta L s r eps : ℝ}
    (hd : d < 1) (hgain : 0 ≤ gain) (hL : 0 ≤ L)
    (htheta : theta ≤ (1 - d) * rho / 1000) (hdelta : delta ≤ theta * gain)
    (hprofile : ∀ q, 0 ≤ q → q ≤ L → |f q - f 0 - d * q| ≤ delta * L)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hfilled : r - s ≤ f r - f s + 2 * eps) :
    r - s ≤ rho * gain * L / 500 + 2 * eps / (1 - d) := by
  calc
    r - s ≤ (2 * delta * L + 2 * eps) / (1 - d) :=
      filled_window_length_bound hd hprofile hs hsL hr hrL hfilled
    _ = 2 * delta * L / (1 - d) + 2 * eps / (1 - d) := add_div _ _ _
    _ ≤ rho * gain * L / 500 + 2 * eps / (1 - d) :=
      add_le_add (profile_window_tolerance_budget hd hgain hL htheta hdelta) le_rfl

/-- A filled-window bound at observations of the original source. The two
map identities identify its own coarse density with its own fine fiber sum;
there is no selected-source denominator. -/
theorem original_filled_window_bound {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu : Measure Omega)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map phi mu = (nu.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu =
      (nu.prod Measure.count).withDensity gc)
    {N d rho gain theta delta L s r eps rounding : ℝ} {f : ℝ → ℝ}
    (hN : 1 < N) (hd : d < 1) (hgain : 0 ≤ gain) (hL : 0 ≤ L)
    (htheta : theta ≤ (1 - d) * rho / 1000) (hdelta : delta ≤ theta * gain)
    (hprofile : ∀ q, 0 ≤ q → q ≤ L → |f q - f 0 - d * q| ≤ delta * L)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hcount : N ^ (r - s - rounding) ≤ (2 : ℝ) ^ m) :
    ∀ᵐ p ∂mu,
      (∀ i : Fin (2 ^ m), ENNReal.ofReal (N ^ (-f r - eps)) ≤
        gf ((phi p).1, Submission.Lib.K4ExactProblemOps.fineIdx m
          (Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) i)) →
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤
        ENNReal.ofReal (N ^ (-f s + eps)) →
      r - s ≤ rho * gain * L / 500 + (2 * eps + rounding) / (1 - d) := by
  have heq := original_coarse_density_eq_fiberSum nu mu phi hphi m gf gc hgf hgc hfine hcoarse
  have hac : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu ≪
      nu.prod Measure.count := by
    rw [hcoarse]
    exact withDensity_absolutelyContinuous _ _
  have hsample := ae_of_ae_map
    ((Submission.Lib.K4ExactProblemOps.measurable_coarsenO m).comp hphi).aemeasurable
    (hac.ae_eq heq)
  filter_upwards [hsample] with p hp
  intro hfill hcap
  have hsum : Submission.Lib.K4ExactProblemOps.fiberSumO m gf
      ((phi p).1, Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) ≤
      ENNReal.ofReal (N ^ (-f s + eps)) := by
    change Submission.Lib.K4ExactProblemOps.fiberSumO m gf
      (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤ _
    exact hp.le.trans hcap
  have hgap := filled_dyadic_window_profile_gap_with_rounding m gf (phi p).1
    (Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) hN hcount hfill hsum
  have hgap' : r - s ≤ f r - f s + 2 * (eps + rounding / 2) := by linarith
  have hbound := filled_window_length_with_repaired_tolerance hd hgain hL htheta hdelta
    hprofile hs hsL hr hrL hgap'
  convert hbound using 1
  ring

/-- A typical coarse observation cannot have every fine bin typical in a
window longer than the repaired profile budget. -/
theorem original_long_window_has_light_bin {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu : Measure Omega)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : Measure.map phi mu = (nu.prod Measure.count).withDensity gf)
    (hcoarse : Measure.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) mu =
      (nu.prod Measure.count).withDensity gc)
    {N d rho gain theta delta L s r eps rounding : ℝ} {f : ℝ → ℝ}
    (hN : 1 < N) (hd : d < 1) (hrho : 0 < rho) (hgain : 0 < gain) (hL : 0 < L)
    (htheta : theta ≤ (1 - d) * rho / 1000) (hdelta : delta ≤ theta * gain)
    (hprofile : ∀ q, 0 ≤ q → q ≤ L → |f q - f 0 - d * q| ≤ delta * L)
    (hs : 0 ≤ s) (hsL : s ≤ L) (hr : 0 ≤ r) (hrL : r ≤ L)
    (hcount : N ^ (r - s - rounding) ≤ (2 : ℝ) ^ m)
    (hslack : 2 * eps + rounding ≤ (1 - d) * (rho * gain * L) / 500)
    (hlong : rho * gain * L / 100 ≤ r - s) :
    ∀ᵐ p ∂mu,
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤
        ENNReal.ofReal (N ^ (-f s + eps)) →
      ∃ i : Fin (2 ^ m),
        gf ((phi p).1, Submission.Lib.K4ExactProblemOps.fineIdx m
          (Submission.Lib.K4ExactProblemOps.coarseIdx m (phi p).2) i) <
          ENNReal.ofReal (N ^ (-f r - eps)) := by
  have hwindow := original_filled_window_bound (eps := eps) nu mu phi hphi m gf gc hgf hgc hfine
    hcoarse hN hd hgain.le hL.le htheta hdelta hprofile hs hsL hr hrL hcount
  have hslack' : (2 * eps + rounding) / (1 - d) ≤ rho * gain * L / 500 := by
    apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
    nlinarith
  filter_upwards [hwindow] with p hp
  intro hcap
  by_contra hn
  push_neg at hn
  have hb := hp hn hcap
  have hpos : 0 < rho * gain * L := by positivity
  linarith

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
