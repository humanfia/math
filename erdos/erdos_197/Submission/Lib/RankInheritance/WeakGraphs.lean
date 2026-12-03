-- Adapted from: here:o009
import Submission.Lib.RankedDilation

namespace Submission.Lib.RankInheritance

open Submission.Lib.RankedDilation
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- The open-set part of Portmanteau still detects exclusions on a measurable phase
domain when the approximating phase marginals are all the same finite measure. -/
theorem avoid_open_on_domain {P : ℕ → Law} {Q : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hlim : Tendsto P atTop (𝓝 Q)) (hphase : ∀ j, Measure.map (fun u : Entry ↦ u.1.2) (P j) = μ)
    {S : Set Phase} (hS : MeasurableSet S) {G : Set Entry} (hG : IsOpen G)
    (hrows : ∀ᶠ j in atTop, ∀ᵐ u ∂(P j : Measure Entry), u ∈ G → u.1.2 ∉ S) :
    ∀ᵐ u ∂(Q : Measure Entry), u ∈ G → u.1.2 ∉ S := by
  let π (u : Entry) := u.1.2
  have hπ : Continuous π := continuous_snd.comp continuous_fst
  suffices hzero : (Q : Measure Entry) (G ∩ π ⁻¹' S) = 0 from
    (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun _ hu h1 h2 ↦ hu ⟨h1, h2⟩
  by_contra hpos
  obtain ⟨V, hSV, hV, _, hdiff⟩ := hS.exists_isOpen_sdiff_lt (measure_ne_top μ S) hpos
  have hrow : ∀ᶠ j in atTop, (P j : Measure Entry) (G ∩ π ⁻¹' V) ≤ μ (V \ S) := by
    filter_upwards [hrows] with j hj
    rw [← hphase j, Measure.map_apply hπ.measurable (hV.measurableSet.diff hS)]
    exact measure_mono_ae (hj.mono fun u hu hug ↦ ⟨hug.2, hu hug.1⟩)
  have hbound := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (hG.inter (hV.preimage hπ))
  exact hdiff.not_ge ((measure_mono (inter_subset_inter_right _ (preimage_mono hSV))).trans
    (hbound.trans (liminf_le_of_frequently_le' hrow.frequently)))

private theorem graph_lower_bound {P : ℕ → Law} {Q : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hlim : Tendsto P atTop (𝓝 Q)) (hphase : ∀ j, Measure.map (fun u : Entry ↦ u.1.2) (P j) = μ)
    {S : Set Phase} (hS : MeasurableSet S) {G : Set Entry} (hG : IsOpen G)
    {g : Entry → ℝ} (hg : Continuous g) {F : ℕ → Phase → ℝ} {R : Phase → ℝ}
    (hF : ∀ j, Measurable (F j)) (hcon : ∀ p, Tendsto (fun j ↦ F j p) atTop (𝓝 (R p)))
    (hrows : ∀ᶠ j in atTop, ∀ᵐ u ∂(P j : Measure Entry), u ∈ G → u.1.2 ∈ S → F j u.1.2 ≤ g u) :
    ∀ᵐ u ∂(Q : Measure Entry), u ∈ G → u.1.2 ∈ S → R u.1.2 ≤ g u := by
  let T (q : ℚ) (N : ℕ) := S ∩ ⋂ j ≥ N, {p : Phase | (q : ℝ) < F j p}
  have hT (q : ℚ) (N : ℕ) : MeasurableSet (T q N) :=
    hS.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const (hF j))
  have hexcl (q : ℚ) (N : ℕ) : ∀ᵐ u ∂(Q : Measure Entry),
      u ∈ G ∩ g ⁻¹' Iio (q : ℝ) → u.1.2 ∉ T q N := by
    apply avoid_open_on_domain hlim hphase (hT q N) (hG.inter (isOpen_Iio.preimage hg))
    filter_upwards [hrows, eventually_ge_atTop N] with j hj hNj
    filter_upwards [hj] with u hu hug ht
    have hstrict : (q : ℝ) < F j u.1.2 := mem_iInter₂.mp ht.2 j hNj
    exact (hstrict.trans_le (hu hug.1 ht.1)).not_gt hug.2
  filter_upwards [ae_all_iff.mpr fun q ↦ ae_all_iff.mpr (hexcl q)] with u hu hug hs
  by_contra! hlt
  obtain ⟨q, hgq, hqr⟩ := exists_rat_btwn hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hcon u.1.2).eventually_const_lt hqr)
  exact hu q N ⟨hug, hgq⟩ ⟨hs, mem_iInter₂.mpr hN⟩

/-- Pointwise convergent fields on a fixed measurable phase domain retain their graph
in a weak limit. Only entries in the specified open window have to satisfy the graph. -/
theorem graph_in_weak_limit {P : ℕ → Law} {Q : Law} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hlim : Tendsto P atTop (𝓝 Q)) (hphase : ∀ j, Measure.map (fun u : Entry ↦ u.1.2) (P j) = μ)
    {S : Set Phase} (hS : MeasurableSet S) {G : Set Entry} (hG : IsOpen G)
    {F : ℕ → Phase → ℝ} {R : Phase → ℝ} (hF : ∀ j, Measurable (F j))
    (hcon : ∀ p, Tendsto (fun j ↦ F j p) atTop (𝓝 (R p)))
    (hrows : ∀ᶠ j in atTop, ∀ᵐ u ∂(P j : Measure Entry), u ∈ G → u.1.2 ∈ S → u.2.2 = F j u.1.2) :
    ∀ᵐ u ∂(Q : Measure Entry), u ∈ G → u.1.2 ∈ S → u.2.2 = R u.1.2 := by
  have hr : Continuous (fun u : Entry ↦ u.2.2) := continuous_snd.comp continuous_snd
  have hlo := graph_lower_bound hlim hphase hS hG hr hF hcon
    (hrows.mono fun _ h ↦ h.mono fun _ hh hu hs ↦ (hh hu hs).ge)
  have hhi := graph_lower_bound hlim hphase hS hG hr.neg (fun j ↦ (hF j).neg)
    (fun p ↦ (hcon p).neg) (hrows.mono fun _ h ↦ h.mono fun _ hh hu hs ↦ neg_le_neg (hh hu hs).le)
  filter_upwards [hlo, hhi] with u hl hh hu hs
  exact le_antisymm (neg_le_neg_iff.mp (hh hu hs)) (hl hu hs)

end Submission.Lib.RankInheritance
