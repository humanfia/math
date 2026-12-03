import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Orbit
import Submission.Lib.RankInheritance.Maximality

/-! The ordinary empirical phases lie on the shift orbit. Its compact closure therefore
projects onto a set of full ordinary measure. This lets one select a single affine
doubling map that carries a positive part of one ordinary set into another. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation Submission.Lib.RankInheritance
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology BoundedContinuousFunction

noncomputable section

theorem ordinary_in_shift_image {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈
      project m.ordinaryCoordinate '' (shiftGroup m : Set Phase) := by
  let π := project m.ordinaryCoordinate
  have hπ : Continuous π := continuous_pi (fun _ ↦ continuous_apply _)
  let K := π '' (shiftGroup m : Set Phase)
  have hK : IsClosed K :=
    ((AddSubgroup.isClosed_topologicalClosure _).isCompact.image hπ).isClosed
  have hn : K.Nonempty := ⟨π 0, 0, (shiftGroup m).zero_mem, rfl⟩
  obtain ⟨_, _, _, _, hprob, _, _, hlim, hord, _, hbase, _, hweak⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  have heq (j : ℕ) : π (m.frequency j) = π m.shift := by
    funext d
    exact (hord j d).trans (tendsto_nhds_unique
      (tendsto_pi_nhds.mp hlim (m.ordinaryCoordinate d))
      (tendsto_const_nhds.congr (fun k ↦ (hord k d).symm))).symm
  let : PseudoMetricSpace Phase := pseudoMetrizableSpacePseudoMetric Phase
  let f : Phase →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun p ↦ Metric.infDist p K, Metric.continuous_infDist_pt _⟩
  let probe : Entry →ᵇ ℝ := f.compContinuous
    ⟨fun u ↦ π u.1.2, hπ.comp (continuous_snd.comp continuous_fst)⟩
  have hz (j n : ℕ) (x : ℝ) (c : Bool) (r : ℝ) : probe ((x, n • m.frequency j), c, r) = 0 := by
    apply Metric.infDist_zero_of_mem
    have hs : m.shift ∈ shiftGroup m :=
      AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)
    refine ⟨n • m.shift, (shiftGroup m).nsmul_mem hs n, ?_⟩
    change n • π m.shift = n • π (m.frequency j)
    rw [heq]
  have hw := hweak probe
  simp only [hz, mul_zero, tsum_zero, zero_div] at hw
  have hi : ∫ u, probe u ∂(m.law : Measure Entry) = 0 := tendsto_nhds_unique hw tendsto_const_nhds
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg)
    (probe.integrable (m.law : Measure Entry))).mp hi
  have hfull : ∀ᵐ u ∂(m.law : Measure Entry), π u.1.2 ∈ K :=
    hzero.mono fun u hu ↦ (hK.mem_iff_infDist_zero hn).mpr hu
  change ∀ᵐ p ∂m.haar, π p ∈ K
  rw [← phase_marginal_of_base hbase, ae_map_iff measurable_fst.snd.aemeasurable
    (hπ.measurable hK.measurableSet)]
  exact hfull

theorem exists_shift_hitting {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    {A D : Set Phase} (hA : MeasurableSet A) (ha : 0 < m.ordinaryHaar A)
    (hD : MeasurableSet D) (hd : 0 < m.ordinaryHaar D) :
    ∃ s ∈ shiftGroup m, ∃ᵐ v ∂m.haar, project m.ordinaryCoordinate v ∈ A ∧
      project m.ordinaryCoordinate ((2 : ℕ) • v - s) ∈ D := by
  have hlift := ordinary_in_shift_image hm
  obtain ⟨_, _, _, _, hprob, hgroup, hhaar, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let π := project m.ordinaryCoordinate
  have hπ : Measurable π := measurable_project _
  have hfA : ∃ᵐ v ∂m.haar, π v ∈ A := by
    apply frequently_ae_iff.mpr
    exact (Measure.map_apply hπ hA ▸ ha).ne'
  have hfD : ∃ᵐ v ∂m.haar, π v ∈ D := by
    apply frequently_ae_iff.mpr
    exact (Measure.map_apply hπ hD ▸ hd).ne'
  by_contra hn
  have havoid (s : Phase) (hs : s ∈ shiftGroup m) :
      ∀ᵐ v ∂m.haar, ¬ (π v ∈ A ∧ π ((2 : ℕ) • v - s) ∈ D) :=
    not_frequently.mp fun h ↦ hn ⟨s, hs, h⟩
  have hz : ∀ᵐ z ∂m.haar, ∀ᵐ v ∂m.haar, ¬ (π v ∈ A ∧ π ((2 : ℕ) • v + z) ∈ D) := by
    filter_upwards [hlift] with z hz
    obtain ⟨p, hp, heq⟩ := hz
    filter_upwards [havoid (-p) ((shiftGroup m).neg_mem hp)] with v hv
    have he : π ((2 : ℕ) • v - -p) = π ((2 : ℕ) • v + z) := by
      rw [sub_neg_eq_add]
      exact congrArg (π ((2 : ℕ) • v) + ·) heq
    rwa [he] at hv
  have hs : MeasurableSet {z : Phase × Phase | π z.2 ∈ A ∧ π ((2 : ℕ) • z.2 + z.1) ∈ D} :=
    ((hπ.comp measurable_snd) hA).inter
      ((hπ.comp (((continuous_nsmul 2).measurable.comp measurable_snd).add measurable_fst)) hD)
  have hvz := (Measure.ae_ae_comm (p := fun z v ↦ ¬ (π v ∈ A ∧ π ((2 : ℕ) • v + z) ∈ D))
    hs.compl).mp hz
  obtain ⟨v, hv, hg, hz'⟩ := (hfA.and_eventually (hgroup.and hvz)).exists
  have hmiss : ∀ᵐ z ∂m.haar, π z ∉ D := by
    rw [← hhaar ((2 : ℕ) • v) (m.group.nsmul_mem hg 2)]
    apply (ae_map_iff (p := fun w ↦ π w ∉ D) (measurable_const_add _).aemeasurable (hπ hD).compl).mpr
    exact hz'.mono fun z h hD' ↦ h ⟨hv, hD'⟩
  exact hfD hmiss

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
