-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation

/-!
Compactness of normalized rank laws with varying phase marginals, including
limits with countably many closed coordinate projection constraints.
-/

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace Function
open scoped Topology ENNReal

namespace Submission.Lib.RankLawCompactness

open Submission.Lib.RankedDilation Submission.Lib.NormalizedDilation

private theorem isClosed_normal_rank_condition :
    IsClosed {P : Law | NormalRanks P} := by
  have hm : Continuous (ProbabilityMeasure.toFiniteMeasure (Ω := Entry)) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding _).continuous
  have hc (c : Bool) := (isCompact_range continuous_uniformRank).isClosed.preimage
    ((continuous_finiteRank c).comp hm)
  convert isClosed_iInter hc using 1
  ext P
  simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_range, comp_apply, NormalRanks]
  refine forall_congr' fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨⟨b,hb⟩, FiniteMeasure.toMeasure_injective h.symm⟩
  · rintro ⟨b,h⟩
    exact ⟨b,b.property,congrArg Subtype.val h.symm⟩

/-- Compactness also holds when the phase marginal varies. The fixed exponential
real marginal controls the tails because the entire phase space is compact. -/
theorem isCompact_varying_normalized :
    IsCompact {P : Law | ∃ h : ProbabilityMeasure Phase, P ∈ normalized h} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let E : ProbabilityMeasure ℝ := ⟨expMeasure 1, inferInstance⟩
  let S := {P : Law | ∃ h : ProbabilityMeasure Phase, P ∈ normalized h}
  have : T2Space (ProbabilityMeasure (ℝ × Phase)) :=
    @t2Space_of_metrizableSpace _ _ (instMetrizableSpaceProbabilityMeasure _)
  have hC : Continuous fun h : ProbabilityMeasure Phase ↦ E.prod h :=
    ProbabilityMeasure.continuous_prod.comp (continuous_const.prodMk continuous_id)
  have hB := (isCompact_range hC).isClosed.preimage
    (ProbabilityMeasure.continuous_map (continuous_fst (X := ℝ × Phase) (Y := Bool × ℝ)))
  have hS : IsClosed S := by
    convert hB.inter isClosed_normal_rank_condition using 1
    ext P
    constructor
    · rintro ⟨h, hb, hr⟩
      exact ⟨⟨h, ProbabilityMeasure.toMeasure_injective hb.symm⟩,hr⟩
    · rintro ⟨⟨h,hb⟩,hr⟩
      exact ⟨h,congrArg Subtype.val hb.symm,hr⟩
  change IsCompact S
  rw [← hS.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hsmall⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := expMeasure 1)) ε hε
  refine ⟨(K ×ˢ (univ : Set Phase)) ×ˢ ((univ : Set Bool) ×ˢ Icc 0 1),
    (hK.prod isCompact_univ).prod (isCompact_univ.prod isCompact_Icc), ?_⟩
  rintro _ ⟨P, ⟨h, hb, hr⟩, rfl⟩
  have hx : (P : Measure Entry).map (fun u ↦ u.1.1) = expMeasure 1 := by
    change (P : Measure Entry).map ((@Prod.fst ℝ Phase) ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hb]
    simp
  calc
    _ = (P : Measure Entry) ((fun u ↦ u.1.1) ⁻¹' Kᶜ) := by
      apply measure_congr
      filter_upwards [ae_rank_unit hr] with u hu
      simp [hu]
    _ = (expMeasure 1) Kᶜ := by rw [← hx, Measure.map_apply measurable_fst.fst hK.isClosed.measurableSet.compl]
    _ ≤ _ := hsmall _ (mem_singleton _)

theorem project_mem_normalized {P : Law} {h : ProbabilityMeasure Phase} (hn : P ∈ normalized h)
    (i : ℕ → ℕ) : projectLaw i P ∈ normalized (h.map (project i)) := by
  have hp : Continuous (project i) := continuous_pi fun j ↦ continuous_apply (i j)
  refine ⟨?_, fun c ↦ ?_⟩
  · change ((P : Measure Entry).map (projectEntry i)).map Prod.fst = _
    have heq : Prod.fst ∘ projectEntry i = Prod.map id (project i) ∘ Prod.fst := rfl
    rw [Measure.map_map measurable_fst (continuous_projectEntry i).measurable, heq,
      ← Measure.map_map (measurable_id.prodMap hp.measurable) measurable_fst, hn.1,
      ← Measure.map_prod_map _ _ measurable_id hp.measurable, Measure.map_id]
    rfl
  · change ∃ b ∈ Icc (0 : ℝ) 1, rankMarginal ((P : Measure Entry).map (projectEntry i)) c = _
    rw [rankMarginal_map_projectEntry]
    exact hn.2 c

theorem exists_limit_with_closed_projections (P : ℕ → Law) (h : ℕ → ProbabilityMeasure Phase)
    (hP : ∀ n, P n ∈ normalized (h n)) (K : ℕ → Set Law) (hK : ∀ n, IsClosed (K n))
    (π : ℕ → ℕ → ℕ) (he : ∀ n, ∀ᶠ j in atTop, projectLaw (π n) (P j) ∈ K n) :
    ∃ (Q : Law) (H : ProbabilityMeasure Phase) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (P ∘ s) atTop (𝓝 Q) ∧ Q ∈ normalized H ∧ ∀ n, projectLaw (π n) Q ∈ K n := by
  have : MetrizableSpace Law := instMetrizableSpaceProbabilityMeasure _
  obtain ⟨Q, ⟨H, hQ⟩, s, hs, hlim⟩ := isCompact_varying_normalized.tendsto_subseq
    (fun n ↦ ⟨h n, hP n⟩)
  exact ⟨Q, H, s, hs, hlim, hQ, fun n ↦ (hK n).mem_of_tendsto
    ((continuous_projectLaw (π n)).continuousAt.tendsto.comp hlim) (hs.tendsto_atTop (he n))⟩

end Submission.Lib.RankLawCompactness
