import Submission.Obl.E197__realizes_backward_limit_on_retained_phases.Empirical
import Submission.Obl.E197__realizes_backward_limit_on_retained_phases.MovingRanks

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace Submission.Obl.E197__realizes_backward_limit_on_retained_phases

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation

theorem empirical_real_nonneg (e : Bool → ℕ → ℕ) {N : ℝ} (hN : 0 < N) (p : Phase) :
    ∀ᵐ u ∂empirical e N p, 0 ≤ u.1.1 := by
  apply Measure.ae_sum_iff.mpr
  intro a
  apply Measure.ae_smul_measure
  exact (ae_dirac_iff (measurableSet_le measurable_const measurable_fst.fst)).mpr
    (div_nonneg (Nat.cast_nonneg _) hN.le)

theorem empirical_limit_of_realizes {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) {m : Model}
    (hm : m.Realizes e) :
    Tendsto (fun j ↦ empiricalFinite he (hm.1 j) (m.frequency j)) atTop (𝓝 m.law.toFiniteMeasure) := by
  have hm' := hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hm'
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact (h f).congr' (.of_forall fun j ↦ (integral_empirical e (hm.1 j) (m.frequency j) f).symm)

private noncomputable def reweightedSample {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {N t : ℝ} (hN : 0 < N) (ht : 0 < t) (p : Phase) : FiniteMeasure Entry :=
  ⟨weightedAtoms e (N*t) N p, finite_weightedAtoms he (mul_pos hN ht) N p⟩

private theorem tendsto_reweighted {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) {m : Model}
    (hm : m.Realizes e) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {P : Law}
    (hP : (P : Measure Entry) = (m.law : Measure Entry).withDensity (densityChange t)) :
    Tendsto (fun j ↦ reweightedSample he (hm.1 j) ht (m.frequency j))
        atTop (𝓝 P.toFiniteMeasure) := by
  let w (u : Entry) := Real.exp ((1 - 1/t) * max 0 u.1.1) / t
  have hcoeff : 1 - 1/t ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ ht).mpr (by simpa using ht'))
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hwle (u : Entry) : ‖w u‖ ≤ 1/t := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg hcoeff (le_max_left _ _))) ht.le
  let W := BoundedContinuousFunction.ofNormedAddCommGroup w hw (1/t) hwle
  have hInt (μ : Measure Entry) (hμ : ∀ᵐ u ∂μ, 0 ≤ u.1.1) (g : Entry →ᵇ ℝ) :
      (∫ u, g u ∂μ.withDensity (densityChange t)) = ∫ u, (W*g) u ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_densityChange _)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    change (densityChange t u).toReal * g u = w u * g u
    simp only [densityChange, w, max_eq_right hu, ENNReal.toReal_ofReal
      (div_pos (Real.exp_pos _) ht).le]
    ring_nf
  have hm' := hm
  obtain ⟨_, _, _, _, hp, _, _, _, _, _, hb, _, _⟩ := hm'
  have : IsProbabilityMeasure m.haar := ⟨hp⟩
  have hpos := Submission.Lib.RankInheritance.old_real_pos hb
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun j ↦ ∫ u, f u ∂weightedAtoms e (m.scale j*t) (m.scale j) (m.frequency j)) _
    (𝓝 (∫ u, f u ∂(P : Measure Entry)))
  rw [hP, hInt _ (hpos.mono fun _ hu ↦ hu.le)]
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (empirical_limit_of_realizes he hm) (W*f)
  apply hlim.congr' (.of_forall fun j ↦ ?_)
  rw [← empirical_withDensity e (hm.1 j) t, hInt _ (empirical_real_nonneg e (hm.1 j) _)]
  rfl

/-- For each fixed contraction, the empirical laws sampled at the contracted
scales converge to the corresponding normalized dilation on the old phases. -/
theorem empirical_fixed_scale {e : Bool → ℕ → ℕ} (he : AvoidingPartition e) {m : Model}
    (hm : m.Realizes e) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {Q : Law}
    (hQ : (Q : Measure Entry) = dilate t m.law) :
    Tendsto (fun j ↦ empiricalFinite he (mul_pos (hm.1 j) ht) (m.frequency j)) atTop
      (𝓝 Q.toFiniteMeasure) := by
  have hm' := hm
  obtain ⟨_, _, _, _, hp, _, _, _, _, _, hb, hranks, _⟩ := hm'
  have : IsProbabilityMeasure m.haar := ⟨hp⟩
  let P : Law := ⟨(m.law : Measure Entry).withDensity (densityChange t), probability_reweighted hb ht⟩
  have hP : (P : Measure Entry) = _ := rfl
  have hn (c : Bool) (r : ℝ) : rankMarginal P c {r} = 0 := by
    obtain ⟨b, _, heq⟩ := hranks c
    exact rankMarginal_ac (withDensity_absolutelyContinuous _ _) c (heq ▸ measure_singleton r)
  have hlim := tendsto_finite_rankChange (tendsto_reweighted he hm ht ht' hP) t hn
  have hrow (j : ℕ) : (reweightedSample he (hm.1 j) ht (m.frequency j)).map
      (rankChange t (weightedAtoms e (m.scale j*t) (m.scale j) (m.frequency j))) =
      empiricalFinite he (mul_pos (hm.1 j) ht) (m.frequency j) := by
    apply FiniteMeasure.toMeasure_injective
    change (weightedAtoms e _ _ _).map _ = empirical e _ _
    simp_rw [← empirical_withDensity e (hm.1 j) t]
    exact rescale_empirical e (hm.1 j) ht _
  have htar : P.toFiniteMeasure.map (rankChange t P) = Q.toFiniteMeasure :=
    FiniteMeasure.toMeasure_injective hQ.symm
  rw [htar] at hlim
  exact hlim.congr' (.of_forall hrow)

end Submission.Obl.E197__realizes_backward_limit_on_retained_phases
