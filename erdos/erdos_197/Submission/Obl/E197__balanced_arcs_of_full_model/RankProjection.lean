import Submission.Obl.E197__balanced_arcs_of_full_model.Disintegration
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__half_arc_at_two_varying_ranks.RankDisintegration

namespace Submission.Obl.E197__balanced_arcs_of_full_model

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

private local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
private local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
private local instance (m : Model) : IsMarkovKernel (liftBase m) := by delta liftBase; infer_instance
private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private abbrev density (μ : Measure (Base × ℝ)) (B : Measure Base) (u : Base) : ℝ≥0∞ :=
  min (μ.fst.rnDeriv B u) 1

private theorem measurable_density (μ : Measure (Base × ℝ)) (B : Measure Base) :
    Measurable (density μ B) := (Measure.measurable_rnDeriv _ _).min measurable_const

private def rankKernel (μ : Measure (Base × ℝ)) [IsFiniteMeasure μ] (B : Measure Base) :
    Kernel Base ℝ :=
  μ.condKernel.withDensity (fun u _ ↦ density μ B u)

private local instance (μ : Measure (Base × ℝ)) [IsFiniteMeasure μ] (B : Measure Base) :
    IsFiniteKernel (rankKernel μ B) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top fun _ _ ↦ min_le_right _ _

private theorem rankKernel_eq (μ : Measure (Base × ℝ)) [IsFiniteMeasure μ] (B : Measure Base)
    (u : Base) : rankKernel μ B u = density μ B u • μ.condKernel u := by
  delta rankKernel
  rw [Kernel.withDensity_apply (f := fun b (_ : ℝ) ↦ density μ B b) _
    ((measurable_density μ B).comp measurable_fst),
    withDensity_const]

private theorem measure_rankKernel {μ : Measure (Base × ℝ)} [IsFiniteMeasure μ] {B : Measure Base}
    [IsFiniteMeasure B] (hle : μ.fst ≤ B) : B ⊗ₘ rankKernel μ B = μ := by
  let : IsFiniteKernel (μ.condKernel.withDensity fun b (_ : ℝ) ↦ density μ B b) :=
    inferInstanceAs (IsFiniteKernel (rankKernel μ B))
  have hD := measurable_density μ B
  have hmass : B.withDensity (density μ B) = μ.fst :=
    (withDensity_congr_ae ((Measure.rnDeriv_le_one_of_le hle).mono fun b hb ↦ min_eq_left hb)).trans
      (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle))
  calc
    B ⊗ₘ rankKernel μ B = (B ⊗ₘ μ.condKernel).withDensity (fun p ↦ density μ B p.1) :=
      Measure.compProd_withDensity (g := fun u (_ : ℝ) ↦ density μ B u) (hD.comp measurable_fst)
    _ = (B.withDensity (density μ B)) ⊗ₘ μ.condKernel := (Measure.withDensity_compProd hD).symm
    _ = μ := by rw [hmass, μ.disintegrate μ.condKernel]

private theorem project_ranks (m : Model) (c : Bool) :
    (layerRanks m.law c).map (Prod.map (projectBase m) id) =
      layerRanks (projectLaw m.ordinaryCoordinate m.law) c := by
  let f := fun u : Entry ↦ (u.1, u.2.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.snd
  have hc : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton _)
  let F := projectEntry m.ordinaryCoordinate
  have hF : Measurable F := measurable_projectEntry _
  change (((m.law : Measure Entry).restrict _).map f).map _ =
    (((m.law : Measure Entry).map F).restrict _).map f
  rw [Measure.map_map ((measurable_projectBase _).prodMap measurable_id) hf,
    Measure.restrict_map hF hc, Measure.map_map hf hF]
  rfl

private theorem lift_rankKernel {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e)
    (κ : Kernel Base ℝ) [IsFiniteKernel κ] :
    ((expMeasure 1).prod m.ordinaryHaar) ⊗ₘ (κ ∘ₖ liftBase m) =
      (((expMeasure 1).prod m.haar) ⊗ₘ κ).map (Prod.map (projectBase m) id) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hq := measurable_projectBase m
  have hmap := hq.prodMap (measurable_id (α := ℝ))
  apply Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let g (ab : Base × Base) := ∫⁻ r, f (ab.1,r) ∂κ ab.2
  have hg : Measurable g :=
    (show Measurable (fun p : (Base × Base) × ℝ ↦ f (p.1.1,p.2)) from
      hf.comp (measurable_fst.fst.prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := κ.comap Prod.snd measurable_snd)
  have h := Measure.lintegral_compProd (μ := (expMeasure 1).prod m.ordinaryHaar) (κ := liftBase m) hg
  rw [base_graph hm, lintegral_map hg (show Measurable (fun b ↦ (projectBase m b,b)) from
    hq.prodMk measurable_id)] at h
  rw [Measure.lintegral_compProd hf, lintegral_map hf hmap,
    Measure.lintegral_compProd (f := fun p ↦ f (Prod.map (projectBase m) id p)) (hf.comp hmap)]
  apply Eq.trans _ h.symm
  apply lintegral_congr fun a ↦ ?_
  exact Kernel.lintegral_comp _ _ _ (hf.comp measurable_prodMk_left)

private theorem rankKernel_eq_weight {P : Law} {H : Measure Phase} [IsFiniteMeasure H] {c : Bool}
    (hle : (layerRanks P c).fst ≤ (expMeasure 1).prod H) :
    ∀ᵐ b ∂(expMeasure 1).prod H, rankKernel (layerRanks P c) ((expMeasure 1).prod H) b =
      ENNReal.ofReal (weight P H c b) • (layerRanks P c).condKernel b := by
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with b hb
  change _ ≤ (1 : ℝ≥0∞) at hb
  rw [rankKernel_eq, density, min_eq_left hb]
  congr 1
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)).symm

/-- The ordinary conditional rank measure is the pushforward of the colour-weighted
full phase fibre by its deterministic rank. Both sides include the colour mass. -/
theorem fibre_rank_law {m : Model} {e : Bool → ℕ → ℕ} (ha : AvoidingPartition e)
    (hm : m.Full e) (c : Bool) :
    let P := projectLaw m.ordinaryCoordinate m.law
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expMeasure 1,
      ENNReal.ofReal (weight P m.ordinaryHaar c (x,s)) • (layerRanks P c).condKernel (x,s) =
      ((fibre m s).withDensity (fun z ↦ ENNReal.ofReal (weight m.law m.haar c (x,z)))).map
        (fun z ↦ phaseRank m c (x,z)) := by
  let P := projectLaw m.ordinaryCoordinate m.law
  let μ := layerRanks m.law c
  let ν := layerRanks P c
  let B := (expMeasure 1).prod m.haar
  let D := (expMeasure 1).prod m.ordinaryHaar
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hb := hm.1.2.2.2.2.2.2.2.2.2.2.1
  have hμ : μ.fst ≤ B := map_fst_phaseColourLaw_le
    (model := m) hb c
  have hν : ν.fst ≤ D := by
    let N : Model := {m with haar := m.ordinaryHaar, law := P}
    exact map_fst_phaseColourLaw_le (model := N)
      (Submission.Lib.RetainedColourWeights.project_base hb _) c
  have heq : rankKernel ν D =ᵐ[D] rankKernel μ B ∘ₖ liftBase m :=
    Kernel.ae_eq_of_compProd_eq (by
      rw [measure_rankKernel hν, lift_rankKernel hm, measure_rankKernel hμ, project_ranks])
  have hr := (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull
    ha.2 hm c).1
  have hfull : ∀ᵐ b ∂B, rankKernel μ B b = ENNReal.ofReal (weight m.law m.haar c b) •
      Measure.dirac (phaseRank m c b) := by
    filter_upwards [rankKernel_eq_weight hμ, hr] with b hk hd
    rw [hk]
    by_cases hp : 0 < weight m.law m.haar c b
    · rw [show μ.condKernel b = _ from hd hp]
    · simp only [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp), zero_smul]
  have hbase := heq.symm.trans (rankKernel_eq_weight hν)
  have hord := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hbase)
  filter_upwards [hord, ae_ordinary_fibre_of_ae_base hm hfull] with s hs hfs
  filter_upwards [hs,hfs] with x hx hfx
  apply hx.symm.trans
  change (rankKernel μ B ∘ₖ liftBase m) (x,s) = _
  have hrm : Measurable (fun z ↦ phaseRank m c (x,z)) :=
    (measurable_phaseRank m c).comp measurable_prodMk_left
  ext T hT
  rw [Kernel.comp_apply' _ _ _ hT, liftBase_apply,
    lintegral_map ((rankKernel μ B).measurable_coe hT) measurable_prodMk_left,
    Measure.map_apply hrm hT, withDensity_apply _ (hrm hT), ← lintegral_indicator (hrm hT)]
  apply lintegral_congr_ae
  filter_upwards [hfx] with z hz
  rw [hz, smul_apply, Measure.dirac_apply' _ hT]
  by_cases h : phaseRank m c (x,z) ∈ T
  · rw [indicator_of_mem h, indicator_of_mem (by exact h : z ∈ (fun z ↦ phaseRank m c (x,z)) ⁻¹' T)]
    simp
  · rw [indicator_of_notMem h, indicator_of_notMem (by exact h : z ∉ (fun z ↦ phaseRank m c (x,z)) ⁻¹' T)]
    simp

end
end Submission.Obl.E197__balanced_arcs_of_full_model
