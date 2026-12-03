import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.FibreMeasure
import Submission.Lib.LayerTileRanks

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open Set MeasureTheory ProbabilityTheory Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Lib.LayerTileRanks Submission.Lib.RankInheritance
noncomputable section

theorem ae_positive_ray_of_ae_exp {P : ℝ → Prop} (h : ∀ᵐ x ∂expMeasure 1, P x) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), P x at h
  rw [ae_withDensity_iff hm] at h
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [h] with x hx hpos
  exact hx (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos one_pos hpos)).ne'

/-- Read a stable rank graph first over phase and then over (layer, phase).
The implication on supported ranks also holds on the absent part of the stable set. -/
theorem ae_stable_layer_rank {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ p ∂m.haar, ∀ c, p ∈ stable m.law m.haar c univ →
      ∃ a : ℝ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ∀ r, HasRank m c (x, p) r → r = a := by
  obtain ⟨_, _, _, _, hprob, _, _, _, _, _, hbase, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply ae_all_iff.mpr
  intro c
  let S := stable m.law m.haar c univ
  have hS : MeasurableSet S := measurableSet_stable
  obtain ⟨R, hR, hg⟩ := (stable_on_iff (P := m.law) (c := c) hS MeasurableSet.univ
    (phase_marginal_of_base hbase)).mp (Eventually.of_forall fun _ hp ↦ hp)
  let μ := layerRanks m.law c
  let : IsFiniteMeasure μ := ((m.law : Measure Entry).restrict _).isFiniteMeasure_map _
  have hμ : ∀ᵐ v ∂μ, v.1.2 ∈ S → v.2 = R v.1.2 := by
    apply (ae_map_iff (measurable_fst.prodMk measurable_snd.snd).aemeasurable
      ((measurable_fst.snd hS).imp
        (measurableSet_eq_fun measurable_snd (hR.comp measurable_fst.snd)))).mpr
    apply (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mpr
    filter_upwards [hg] with q hq hc hp
    exact hq ⟨mem_univ _, hc⟩ hp
  have hcond : ∀ᵐ q ∂μ.fst, ∀ᵐ r ∂μ.condKernel q, q.2 ∈ S → r = R q.2 := by
    apply Measure.ae_ae_of_ae_compProd (p := fun v : (ℝ × Phase) × ℝ ↦ v.1.2 ∈ S → v.2 = R v.1.2)
    rwa [Measure.disintegrate]
  let base := (expMeasure 1).prod m.haar
  have hsite : ∀ᵐ q ∂base, ∀ r, HasRank m c q r → q.2 ∈ S → r = R q.2 := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae base hcond] with q hq r hr hs
    have hw : 0 < (μ.fst.rnDeriv base q).toReal := hr.1
    have hne : μ.fst.rnDeriv base q ≠ 0 := by
      intro hz
      simp [hz] at hw
    have h := (hq hne).mono (fun _ h ↦ h hs)
    have hdirac : μ.condKernel q = Measure.dirac r := hr.2
    rwa [hdirac, ae_dirac_eq] at h
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsite)] with p hp hs
  exact ⟨R p, ae_positive_ray_of_ae_exp (hp.mono fun x hx r hr ↦ hx r hr hs)⟩

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
