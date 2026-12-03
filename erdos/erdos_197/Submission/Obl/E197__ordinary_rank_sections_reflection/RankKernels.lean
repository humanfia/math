import Submission.Lib.FibreRankSlices
import Submission.Lib.OrdinaryRankSections
import Submission.Lib.RetainedColourWeights
import Submission.Lib.DyadicSections
import Submission.Obl.E197__ordinary_rank_sections_reflection.Disintegration

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.RankComponents
open Submission.Lib.OrdinaryRankSections Submission.Lib.FibreRankSlices
open scoped ENNReal Submission.Lib.FibreRankSlices
noncomputable section

abbrev Base := ℝ × Phase
abbrev baseLaw (H : Measure Phase) := (expMeasure 1).prod H
local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

theorem rankKernel_apply (P : Law) (c : Bool) (x : Base) {B : Set ℝ} (hB : MeasurableSet B) :
    rankKernel P c x B = (P : Measure Entry).condKernel x ({c} ×ˢ B) := by
  delta rankKernel
  rw [Kernel.map_apply _ measurable_snd, Kernel.restrict_apply, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext z
  exact and_comm

theorem rankKernel_univ_le (P : Law) (c : Bool) (x : Base) : rankKernel P c x univ ≤ 1 := by
  rw [rankKernel_apply P c x .univ]
  exact prob_le_one

theorem rankKernel_complementary (P : Law) (x : Base) :
    rankKernel P false x univ + rankKernel P true x univ = 1 := by
  rw [rankKernel_apply P false x .univ, rankKernel_apply P true x .univ, ← measure_union]
  · rw [← union_prod, show ({false} ∪ {true} : Set Bool) = univ by
        ext k; cases k <;> simp, univ_prod_univ, measure_univ]
  · exact Disjoint.mono (prod_subset_prod_left (subset_refl _)) (subset_refl _)
      (disjoint_iff_inter_eq_empty.mpr (by ext z; simp))
  · exact (measurableSet_singleton _).prod .univ

theorem rankKernel_rectangle {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : (P : Measure Entry).fst = baseLaw H) (c : Bool)
    {S : Set Base} (hS : MeasurableSet S) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ x in S, rankKernel P c x B ∂baseLaw H = layerRanks P c (S ×ˢ B) := by
  simp_rw [rankKernel_apply P c _ hB]
  rw [← hb, ← Measure.compProd_apply_prod hS ((measurableSet_singleton c).prod hB),
    Measure.disintegrate, layerRanks, Measure.map_apply (measurable_fst.prodMk measurable_snd.snd)
      (hS.prod hB), Measure.restrict_apply ((measurable_fst.prodMk measurable_snd.snd) (hS.prod hB))]
  congr 1
  ext u
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto

/-- Disintegrating the marked law and keeping one colour gives the colour marginal
density times the disintegration of its rank law. -/
theorem rankKernel_eq_weighted {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : (P : Measure Entry).fst = baseLaw H) (c : Bool) :
    ∀ᵐ x ∂baseLaw H, rankKernel P c x =
      ENNReal.ofReal (weight P H c x) • (layerRanks P c).condKernel x := by
  let J := layerRanks P c
  let b := baseLaw H
  let f := J.fst.rnDeriv b
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hle : J.fst ≤ b := by
    change Measure.map Prod.fst (Measure.map _ _) ≤ _
    rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)]
    exact (Measure.map_mono Measure.restrict_le_self measurable_fst).trans_eq hb
  let k : Kernel Base ℝ := ⟨fun x ↦ min (f x) 1 • J.condKernel x, by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    exact (hf.min measurable_const).mul (J.condKernel.measurable_coe hB)⟩
  have hku (x : Base) : k x univ ≤ 1 := by
    change min (f x) 1 * J.condKernel x univ ≤ 1
    simp
  let : IsFiniteKernel k := ⟨1, ENNReal.one_lt_top, hku⟩
  have he : rankKernel P c =ᵐ[b] k := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro S B hS hB
    rw [Measure.compProd_apply_prod hS hB, rankKernel_rectangle hb c hS hB,
      Measure.compProd_apply_prod hS hB]
    change J (S ×ˢ B) = ∫⁻ x in S, min (f x) 1 * J.condKernel x B ∂b
    calc J (S ×ˢ B) = ∫⁻ x in S, J.condKernel x B ∂J.fst :=
           (Measure.setLIntegral_condKernel_eq_measure_prod hS hB).symm
      _ = ∫⁻ x in S, f x * J.condKernel x B ∂b :=
           (setLIntegral_rnDeriv_mul hle.absolutelyContinuous (J.condKernel.measurable_coe hB).aemeasurable hS).symm
      _ = _ := lintegral_congr_ae ((ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le hle)).mono
        fun x hx ↦ by rw [min_eq_left (show f x ≤ 1 from hx)])
  filter_upwards [he, Measure.rnDeriv_le_one_of_le hle] with x hx hf
  change rankKernel P c x = ENNReal.ofReal (f x).toReal • J.condKernel x
  change rankKernel P c x = min (f x) 1 • J.condKernel x at hx
  rwa [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hf), ← min_eq_left hf]

def profile (Q : Law) (s : Phase) : RankSection := fun c ↦
  (rankKernel Q c).comap (fun x : ℝ ↦ (x,s)) measurable_prodMk_right

theorem profile_represents {Q : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : (Q : Measure Entry).fst = baseLaw H) :
    ∀ᵐ s ∂H, Represents (profile Q s) Q H s := by
  apply ae_all_iff.mpr
  intro c
  exact Measure.ae_ae_of_ae_prod (p := fun sx : Phase × ℝ ↦ rankKernel Q c sx.swap =
    ENNReal.ofReal (weight Q H c sx.swap) • (layerRanks Q c).condKernel sx.swap)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (rankKernel_eq_weighted hb c))

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
