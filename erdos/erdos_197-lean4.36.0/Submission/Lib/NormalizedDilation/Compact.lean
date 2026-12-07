-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.BaseMarginal
import Submission.Lib.NormalizedDilation.RankMarginal

open Filter Set MeasureTheory ProbabilityTheory Function TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

def normalized (h : Measure Phase) : Set Law :=
  {P | (P : Measure Entry).map Prod.fst = (expMeasure 1).prod h ∧ NormalRanks P}

noncomputable def finiteRank (μ : FiniteMeasure Entry) (c : Bool) : FiniteMeasure ℝ :=
  ⟨rankMarginal μ c, ((μ : Measure Entry).restrict _).isFiniteMeasure_map _⟩

theorem continuous_finiteRank (c : Bool) : Continuous (fun μ ↦ finiteRank μ c) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  let C : Set Entry := {u | u.2.1 = c}
  have hc : IsClopen C :=
    (isClopen_discrete ({c} : Set Bool)).preimage (continuous_fst.comp continuous_snd)
  let g := f.compContinuous (⟨fun u : Entry ↦ u.2.2, continuous_snd.comp continuous_snd⟩ : C(Entry, ℝ))
  let k := BoundedContinuousFunction.indicator C hc * g
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction k).congr
  intro μ
  change (∫ u, k u ∂(μ : Measure Entry)) = ∫ r, f r ∂(rankMarginal μ c)
  delta rankMarginal
  rw [integral_map (φ := fun u : Entry ↦ u.2.2) measurable_snd.snd.aemeasurable f.continuous.aestronglyMeasurable,
    ← integral_indicator hc.isClosed.measurableSet]
  apply integral_congr_ae
  filter_upwards with u
  change (BoundedContinuousFunction.indicator C hc u) * f u.2.2 =
    C.indicator (fun v : Entry ↦ f v.2.2) u
  rw [BoundedContinuousFunction.indicator_apply]
  by_cases hu : u ∈ C <;> simp [hu]

noncomputable def uniformRank (b : Icc (0 : ℝ) 1) : FiniteMeasure ℝ :=
  ⟨volume.restrict (Icc 0 (b : ℝ)), inferInstance⟩

theorem continuous_uniformRank : Continuous uniformRank := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have h := (intervalIntegral.continuous_primitive (μ := volume) f.continuous.intervalIntegrable 0).comp
    (continuous_subtype_val (p := (· ∈ Icc (0:ℝ) 1)))
  exact h.congr fun b ↦ by
    change (∫ x in 0..(b : ℝ), f x) = ∫ x in Icc 0 (b : ℝ), f x
    rw [intervalIntegral.integral_of_le b.property.1, integral_Icc_eq_integral_Ioc]

private theorem rank_in_interval {μ : Measure Entry} (hn : NormalRanks μ) (c : Bool) :
    ∃ b ∈ Icc (0 : ℝ) 1, rankMarginal μ c = volume.restrict (Icc 0 b) ∧
      ∀ᵐ u ∂μ, u.2.1 = c → u.2.2 ∈ Icc 0 b := by
  obtain ⟨b, hb, heq⟩ := hn c
  refine ⟨b, hb, heq, ?_⟩
  have h : ∀ᵐ r ∂(rankMarginal μ c), r ∈ Icc 0 b := heq ▸ ae_restrict_mem measurableSet_Icc
  exact (ae_restrict_iff' (measurableSet_eq_fun measurable_snd.fst measurable_const)).mp
    (ae_of_ae_map measurable_snd.snd.aemeasurable h)

theorem ae_rank_unit {μ : Measure Entry} (hn : NormalRanks μ) : ∀ᵐ u ∂μ, u.2.2 ∈ Icc 0 1 := by
  choose b hb _ ha using rank_in_interval hn
  filter_upwards [ae_all_iff.mpr ha] with u hu using
    ⟨(hu _ rfl).1, (hu _ rfl).2.trans (hb _).2⟩

theorem rescale_one {μ : Measure Entry} (h : NormalRanks μ) : rescale 1 μ = μ := by
  have hw : densityChange 1 = fun _ ↦ 1 := by funext u; simp [densityChange]
  have hμ : μ.withDensity (densityChange 1) = μ := by rw [hw, withDensity_const, one_smul]
  delta rescale
  rw [hμ]
  apply Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
  choose b hb heq hcut using rank_in_interval h
  filter_upwards [ae_all_iff.mpr hcut] with u hu
  have hu' := hu u.2.1 rfl
  have hit : Iio u.2.2 ∩ Icc 0 (b u.2.1) = Ico 0 u.2.2 := by ext; simp; grind
  simp [rankChange, heq, Measure.restrict_apply measurableSet_Iio, hit, hu'.1]

theorem isClosed_normalized (h : Measure Phase) [IsProbabilityMeasure h] : IsClosed (normalized h) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let B : ProbabilityMeasure (ℝ × Phase) := ⟨(expMeasure 1).prod h, inferInstance⟩
  have : T2Space (ProbabilityMeasure (ℝ × Phase)) :=
    @t2Space_of_metrizableSpace _ _ (instMetrizableSpaceProbabilityMeasure _)
  have hbase := isClosed_eq (ProbabilityMeasure.continuous_map (continuous_fst (X := ℝ × Phase)
    (Y := Bool × ℝ))) (continuous_const (y := B))
  have hfinite : Continuous (ProbabilityMeasure.toFiniteMeasure (Ω := Entry)) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding _).continuous
  have hcell (c : Bool) := (isCompact_range continuous_uniformRank).isClosed.preimage
    ((continuous_finiteRank c).comp hfinite)
  convert hbase.inter (isClosed_iInter hcell) using 1
  ext P
  simp only [normalized, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_range,
    comp_apply, NormalRanks]
  constructor
  · rintro ⟨hbase, hr⟩
    refine ⟨ProbabilityMeasure.toMeasure_injective hbase, fun c ↦ ?_⟩
    obtain ⟨b, hb, heq⟩ := hr c
    exact ⟨⟨b,hb⟩, FiniteMeasure.toMeasure_injective heq.symm⟩
  · rintro ⟨hb, hr⟩
    refine ⟨congrArg Subtype.val hb, fun c ↦ ?_⟩
    obtain ⟨b, h⟩ := hr c
    exact ⟨b, b.property, congrArg Subtype.val h.symm⟩

theorem isCompact_normalized (h : Measure Phase) [IsProbabilityMeasure h] : IsCompact (normalized h) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← (isClosed_normalized h).closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (expMeasure 1).prod h)) ε hε
  refine ⟨K ×ˢ ((univ : Set Bool) ×ˢ Icc 0 1), hK.prod (isCompact_univ.prod isCompact_Icc), ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  calc
    _ = (P : Measure Entry) (Prod.fst ⁻¹' Kᶜ) := by
      apply measure_congr
      filter_upwards [ae_rank_unit hP.2] with u hu
      simp [hu]
    _ = ((expMeasure 1).prod h) Kᶜ := by rw [← hP.1, Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl]
    _ ≤ _ := hsmall _ (mem_singleton _)

end Submission.Lib.NormalizedDilation
