-- Adapted from: here:o009
import Submission.Lib.RankInheritance.Dilation
import Submission.Lib.RankInheritance.Maximality
import Submission.Lib.RankInheritance.Selection
import Submission.Lib.RankInheritance.WeakGraphs

/-!
Absence and single-rank support on positive initial bands survive every weak limit
of shrinking normalized dilations. In a full maximal model with a full descendant,
the same phase domains already persist throughout the original law.
-/

namespace Submission.Lib.RankInheritance

open Submission.Lib.RankedDilation
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem phase_marginal_accumulates {P Q : Law} {haar : Measure Phase} [IsProbabilityMeasure haar]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar)
    (hacc : Accumulates P Q) : Measure.map (fun u : Entry ↦ u.1.2) Q = haar := by
  obtain ⟨seq, k, _, hlim, hrows⟩ := hacc
  let π (u : Entry) := u.1.2
  let H : ProbabilityMeasure Phase := ⟨haar, inferInstance⟩
  have heq (n : ℕ) : (seq n).map π = H := Subtype.ext (dilate_phase_marginal hbase (hrows n))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous seq Q hlim
    (f := π) (continuous_snd.comp continuous_fst)
  simp only [heq] at h
  exact congrArg Subtype.val (tendsto_nhds_unique h tendsto_const_nhds : Q.map π = H)

private def colourWindow (N : ℕ) (c : Bool) : Set Entry := {u | u.1.1 < N ∧ u.2.1 = c}

private theorem isOpen_colourWindow (N : ℕ) (c : Bool) : IsOpen (colourWindow N c) :=
  (isOpen_Iio.preimage (continuous_fst.comp continuous_fst)).inter
    ((isOpen_discrete ({c} : Set Bool)).preimage (continuous_fst.comp continuous_snd))

private theorem ae_dilate_of_ae {P Q : Law} {t : ℝ} (hrow : (Q : Measure Entry) = dilate t P)
    {p : Entry → Prop} (hp : MeasurableSet {u | p u})
    (h : ∀ᵐ u ∂(P : Measure Entry), p (dilatedEntry t P u)) :
    ∀ᵐ u ∂(Q : Measure Entry), p u := by
  rw [hrow, ← map_dilatedEntry, ae_map_iff (measurable_dilatedEntry t P).aemeasurable hp]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Every law accumulated by shrinking the real scale inherits absence and stable
rank graphs from each positive initial band. -/
theorem inherits_initial_of_accumulates {P Q : Law} {haar : Measure Phase} [IsProbabilityMeasure haar]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar)
    (hacc : Accumulates P Q) {b : ℝ} (hb : 0 < b) :
    Inherits P Q haar (Ioo 0 b) := by
  have hP := phase_marginal_of_base hbase
  have hQ := phase_marginal_accumulates hbase hacc
  obtain ⟨seq, k, hk, hlim, hrows⟩ := hacc
  let t (n : ℕ) := (2 : ℝ)⁻¹ ^ k n
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hk.tendsto_atTop
  have hsmall (N : ℕ) : ∀ᶠ n in atTop, (N : ℝ) * t n < b := by
    have h := htlim.const_mul (N : ℝ)
    rw [mul_zero] at h
    exact h.eventually_lt_const hb
  have hphase (n : ℕ) := dilate_phase_marginal hbase (hrows n)
  have hpos := old_real_pos hbase
  intro c
  let S := stable P haar c (Ioo 0 b)
  let Z := absent P haar c (Ioo 0 b)
  have hS : MeasurableSet S := measurableSet_stable
  have hZ : MeasurableSet Z := measurableSet_absent
  have hz := (absent_on_iff hZ measurableSet_Ioo hP).mp
    (Eventually.of_forall (fun _ h ↦ h) : Z ≤ᵐ[haar] Z)
  have hold (n N : ℕ) (hu : (N : ℝ) * t n < b) (x : Entry) (hx : 0 < x.1.1)
      (hwin : dilatedEntry (t n) P x ∈ colourWindow N c) : x.1.1 ∈ Ioo 0 b ∧ x.2.1 = c :=
    ⟨⟨hx, ((div_lt_iff₀ (ht n)).mp hwin.1).trans hu⟩, hwin.2⟩
  have hzlim (N : ℕ) : ∀ᵐ u ∂(Q : Measure Entry), u ∈ colourWindow N c → u.1.2 ∉ Z := by
    apply avoid_open_on_domain hlim hphase hZ (isOpen_colourWindow N c)
    filter_upwards [hsmall N] with n hn
    apply ae_dilate_of_ae (hrows n)
      ((isOpen_colourWindow N c).measurableSet.imp (measurable_fst.snd hZ.compl))
    filter_upwards [hz, hpos] with u he hx hu
    exact he (hold n N hn u hx hu)
  have hfinalZ : Z ≤ᵐ[haar] absent Q haar c univ := by
    apply (absent_on_iff hZ MeasurableSet.univ hQ).mpr
    filter_upwards [ae_all_iff.mpr hzlim] with u h hz'
    obtain ⟨N, hN⟩ := exists_nat_gt u.1.1
    exact h N ⟨hN, hz'.2⟩
  obtain ⟨R, hR, hgraph⟩ := (stable_on_iff hS measurableSet_Ioo hP).mp
    (Eventually.of_forall (fun _ h ↦ h) : S ≤ᵐ[haar] S)
  let f (n : ℕ) := rankMap (reweighted (t n) P) c
  have hf (n : ℕ) : Monotone (f n) ∧ ∀ x, f n x ∈ Icc 0 1 := by
    let := reweighted_prob (t := t n) (hrows n)
    exact rankMap_mono_bound _ _
  obtain ⟨j, g, hj, hg, hconv⟩ := select_monotone_rank_maps f (fun n ↦ (hf n).1)
    (fun n ↦ (hf n).2)
  have hslim (N : ℕ) : ∀ᵐ u ∂(Q : Measure Entry), u ∈ colourWindow N c →
      u.1.2 ∈ S → u.2.2 = g (R u.1.2) := by
    apply graph_in_weak_limit (P := seq ∘ j) (hlim.comp hj.tendsto_atTop) (fun n ↦ hphase (j n))
      hS (isOpen_colourWindow N c) (F := fun n p ↦ f (j n) (R p))
      (fun n ↦ (measurable_rankMap _ _).comp hR) (fun p ↦ hconv (R p))
    filter_upwards [hj.tendsto_atTop.eventually (hsmall N)] with n hn
    apply ae_dilate_of_ae (hrows (j n))
      ((isOpen_colourWindow N c).measurableSet.imp ((measurable_fst.snd hS).imp
        (measurableSet_eq_fun measurable_snd.snd
          ((measurable_rankMap _ _).comp (hR.comp measurable_fst.snd)))))
    filter_upwards [hgraph, hpos] with u he hx hu hs
    obtain ⟨hxband, hc⟩ := hold (j n) N hn u hx hu
    change rankMap _ u.2.1 u.2.2 = rankMap _ c (R u.1.2)
    rw [he ⟨hxband, hc⟩ hs, hc]
  have hfinalS : S ≤ᵐ[haar] stable Q haar c univ := by
    apply (stable_on_iff hS MeasurableSet.univ hQ).mpr
    refine ⟨g ∘ R, hg.measurable.comp hR, ?_⟩
    filter_upwards [ae_all_iff.mpr hslim] with u h hu
    obtain ⟨N, hN⟩ := exists_nat_gt u.1.1
    exact h N ⟨hN, hu.2⟩
  exact hfinalZ.and hfinalS

theorem inherits_univ_of_accumulates {P Q : Law} {haar : Measure Phase} [IsProbabilityMeasure haar]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar)
    (hacc : Accumulates P Q) : Inherits P Q haar univ := by
  intro c
  have h := domains_antitone (c := c) (subset_univ (Ioo (0 : ℝ) 1)) measurableSet_Ioo
    MeasurableSet.univ (phase_marginal_of_base hbase)
  filter_upwards [h.1, h.2, inherits_initial_of_accumulates hbase hacc zero_lt_one c]
    with p hz hs hlim
  exact ⟨hlim.1 ∘ hz, hlim.2 ∘ hs⟩

/-- One full descendant suffices to promote every initial-band domain of a maximal model. -/
theorem maximal_inherits_initial {m d : Model} {e : Bool → ℕ → ℕ}
    (hm : m.Full e) (hd : d.Full e) (hmax : m.Maximal e) (hdesc : Descends d m)
    {b : ℝ} (hb : 0 < b) : Inherits m.law m.law m.haar (Ioo 0 b) := by
  obtain ⟨_, _, _, _, hmprob, _, _, _, _, _, hmbase, _, _⟩ := hm.1
  obtain ⟨_, _, _, _, hdprob, _, _, _, _, _, hdbase, _, _⟩ := hd.1
  let : IsProbabilityMeasure m.haar := ⟨hmprob⟩
  let : IsProbabilityMeasure d.haar := ⟨hdprob⟩
  obtain ⟨i, hf, ha⟩ := hdesc
  have hpres : MeasurePreserving (project i) d.haar m.haar := by
    refine ⟨measurable_project _, ?_⟩
    rw [← phase_marginal_of_base hdbase, ← phase_projectLaw]
    exact phase_marginal_accumulates hmbase ha
  exact maximal_inherits_of_descendant hm hd hmax ⟨i, hf, ha⟩ hpres measurableSet_Ioo
    (inherits_initial_of_accumulates hmbase ha hb)

end Submission.Lib.RankInheritance
