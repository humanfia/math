import Submission.Obl.k4_profile_adapted_quadratic_completion.ProfileWindowOccupancy
import Submission.Obl.k4_profile_adapted_quadratic_completion.NativeProfileWindows
import Submission.Lib.K4CoreTools

/-! Density-good restrictions retain the occupancy bound of the original law.
The selected density is chosen with pointwise support in the original bands.
Consequently, a geometric count may count its positive bins without imposing
an additional typicality hypothesis on every bin in that count. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem exists_good_source_observation_density {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu source : Measure Omega)
    [IsFiniteMeasure source] (hsource : source ≪ mu)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : mu.map phi = (nu.prod Measure.count).withDensity gf)
    (lo hi : ENNReal)
    (hgood : ∀ᵐ p ∂source, lo ≤ gf (phi p) ∧
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤ hi) :
    ∃ j : X × ℤ → ENNReal, Measurable j ∧
      source.map phi = (nu.prod Measure.count).withDensity j ∧
      ∀ z, j z ≠ 0 → lo ≤ gf z ∧
        gc (Submission.Lib.K4ExactProblemOps.coarsenO m z) ≤ hi := by
  let Good : Set (X × ℤ) := {z | lo ≤ gf z ∧
    gc (Submission.Lib.K4ExactProblemOps.coarsenO m z) ≤ hi}
  have hGood : MeasurableSet Good :=
    (measurableSet_le measurable_const hgf).inter
      (measurableSet_le (hgc.comp
        (Submission.Lib.K4ExactProblemOps.measurable_coarsenO m)) measurable_const)
  have hac : source.map phi ≪ nu.prod Measure.count := by
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
    rw [Measure.map_apply hphi hS]
    apply hsource
    rw [← Measure.map_apply hphi hS, hfine]
    exact withDensity_absolutelyContinuous _ _ hzero
  obtain ⟨j, hj, hlaw, hsupp⟩ :=
    Submission.Lib.K4CoreTools.Framework.exists_density_with_support
      (source.map phi) (nu.prod Measure.count) hac Good hGood
      ((ae_map_iff hphi.aemeasurable hGood).mpr hgood)
  refine ⟨j, hj, hlaw, ?_⟩
  intro z hz
  by_contra hn
  exact hz (hsupp z hn)

/-- A positive selected bin is charged at its ORIGINAL typical density.
The bound holds at reference-almost every coarse state, including states
not sampled by a particular later restriction. -/
theorem positive_good_fiber_occupancy {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu : Measure Omega)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc j : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : mu.map phi = (nu.prod Measure.count).withDensity gf)
    (hcoarse : mu.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) =
      (nu.prod Measure.count).withDensity gc)
    {N fs fr eps : ℝ} (hN : 0 < N)
    (hgood : ∀ z, j z ≠ 0 → ENNReal.ofReal (N ^ (-fr - eps)) ≤ gf z ∧
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m z) ≤
        ENNReal.ofReal (N ^ (-fs + eps))) :
    ∀ᵐ z ∂nu.prod Measure.count, ∀ I : Finset (Fin (2 ^ m)),
      (∀ i ∈ I, j (z.1, Submission.Lib.K4ExactProblemOps.fineIdx m z.2 i) ≠ 0) →
      (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  have heq := original_coarse_density_eq_fiberSum nu mu phi hphi m gf gc
    hgf hgc hfine hcoarse
  filter_upwards [heq] with z hz
  intro I hI
  by_cases hempty : I = ∅
  · simp only [hempty, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg hN.le _
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hcap : gc z ≤ ENNReal.ofReal (N ^ (-fs + eps)) := by
    have hc := (hgood _ (hI i hi)).2
    simpa only [Submission.Lib.K4ExactProblemOps.coarsenO,
      Submission.Lib.K4ExactProblemOps.coarseIdx_fineIdx, Prod.mk.eta] using hc
  exact fiber_typical_occupancy_bound m gf z.1 z.2 I hN
    (fun i hi => (hgood _ (hI i hi)).1) (hz.le.trans hcap)

/-- A density-good original restriction supplies a density whose occupied
fine bins satisfy the original profile count, without a selected-source
density denominator. -/
theorem exists_good_source_density_with_occupancy {Omega X : Type*}
    [MeasurableSpace Omega] [MeasurableSpace X]
    (nu : Measure X) [SigmaFinite nu] (mu source : Measure Omega)
    [IsFiniteMeasure source] (hsource : source ≪ mu)
    (phi : Omega → X × ℤ) (hphi : Measurable phi)
    (m : ℕ) (gf gc : X × ℤ → ENNReal) (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : mu.map phi = (nu.prod Measure.count).withDensity gf)
    (hcoarse : mu.map (Submission.Lib.K4ExactProblemOps.coarsenO m ∘ phi) =
      (nu.prod Measure.count).withDensity gc)
    {N fs fr eps : ℝ} (hN : 0 < N)
    (hgood : ∀ᵐ p ∂source, ENNReal.ofReal (N ^ (-fr - eps)) ≤ gf (phi p) ∧
      gc (Submission.Lib.K4ExactProblemOps.coarsenO m (phi p)) ≤
        ENNReal.ofReal (N ^ (-fs + eps))) :
    ∃ j : X × ℤ → ENNReal, Measurable j ∧
      source.map phi = (nu.prod Measure.count).withDensity j ∧
      ∀ᵐ x ∂nu, ∀ n : ℤ, ∀ I : Finset (Fin (2 ^ m)),
        (∀ i ∈ I, j (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i) ≠ 0) →
        (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  obtain ⟨j, hj, hlaw, hsupp⟩ := exists_good_source_observation_density
    nu mu source hsource phi hphi m gf gc hgf hgc hfine _ _ hgood
  refine ⟨j, hj, hlaw, ?_⟩
  have hoc := positive_good_fiber_occupancy nu mu phi hphi m gf gc j
    hgf hgc hfine hcoarse hN hsupp
  filter_upwards [Measure.ae_ae_of_ae_prod hoc] with x hx
  exact Measure.ae_count_iff.mp hx

theorem exists_good_source_native_density_with_occupancy
    (mu source : Measure Submission.Lib.K4ChartLifting.Incidence)
    [IsFiniteMeasure source] (hsource : source ≪ mu)
    {N s r fs fr eps : ℝ} (hN : 1 ≤ N) (hsr : s ≤ r) (B : ℝ)
    (m : ℕ) (hm : Submission.Lib.K4ChartLifting.binRatio N s r = 2 ^ m)
    (gf gc : (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal)
    (hgf : Measurable gf) (hgc : Measurable gc)
    (hfine : mu.map (Submission.Lib.K4ChartLifting.obs B
        (Submission.Lib.K4ChartLifting.dyWidth N r)) =
      (volume.prod Measure.count).withDensity gf)
    (hcoarse : mu.map (Submission.Lib.K4ChartLifting.obs B
        (Submission.Lib.K4ChartLifting.dyWidth N s)) =
      (volume.prod Measure.count).withDensity gc)
    (hgood : ∀ᵐ p ∂source,
      ENNReal.ofReal (N ^ (-fr - eps)) ≤ gf (Submission.Lib.K4ChartLifting.obs B
        (Submission.Lib.K4ChartLifting.dyWidth N r) p) ∧
      gc (Submission.Lib.K4ChartLifting.obs B
        (Submission.Lib.K4ChartLifting.dyWidth N s) p) ≤
          ENNReal.ofReal (N ^ (-fs + eps))) :
    ∃ j : (EuclideanSpace ℝ (Fin 3) × ℤ) → ENNReal, Measurable j ∧
      source.map (Submission.Lib.K4ChartLifting.obs B
        (Submission.Lib.K4ChartLifting.dyWidth N r)) =
          (volume.prod Measure.count).withDensity j ∧
      ∀ᵐ x ∂volume, ∀ n : ℤ, ∀ I : Finset (Fin (2 ^ m)),
        (∀ i ∈ I, j (x, Submission.Lib.K4ExactProblemOps.fineIdx m n i) ≠ 0) →
        (I.card : ℝ) ≤ N ^ (fr - fs + 2 * eps) := by
  have hid := NativeProfileWindows.coarsen_native_observation hN hsr B m hm
  apply exists_good_source_density_with_occupancy volume mu source hsource _
    (Submission.Lib.K4ChartLifting.measurable_obs _ _) m gf gc hgf hgc hfine
  · simpa only [hid] using hcoarse
  · exact zero_lt_one.trans_le hN
  · filter_upwards [hgood] with p hp
    refine ⟨hp.1, ?_⟩
    have hc := congrFun hid p
    exact (congrArg gc hc).le.trans hp.2

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
