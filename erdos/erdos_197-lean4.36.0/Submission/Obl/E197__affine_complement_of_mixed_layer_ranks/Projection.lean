import Submission.Lib.ExclusiveFibreRanks.ExclusiveSections
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Fibres
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Ranks

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open Submission.Lib.RankInheritance

noncomputable section

theorem ordinaryLaw_factor {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hi : IsFactor d m i) :
    projectLaw m.ordinaryCoordinate (projectLaw i d.law) = projectLaw d.ordinaryCoordinate d.law := by
  let := (model_haar hd).prob
  have hbase := hd.2.2.2.2.2.2.2.2.2.2.1
  have hph := phase_marginal_of_base hbase
  have hg := (model_haar hd).support
  rw [← hph] at hg
  have hmem := ae_of_ae_map measurable_fst.snd.aemeasurable hg
  apply ProbabilityMeasure.toMeasure_injective
  change ((d.law : Measure Entry).map (projectEntry i)).map (projectEntry m.ordinaryCoordinate) = _
  rw [Measure.map_map (measurable_projectEntry _) (measurable_projectEntry _)]
  apply Measure.map_congr
  filter_upwards [hmem] with u hu
  exact congrArg (fun p : Phase ↦ ((u.1.1,p),u.2)) (factor_residue hi hu)

private def projectBase (i : ℕ → ℕ) := Prod.map (id : ℝ → ℝ) (project i)

private def colourMeasure (P : Law) (c : Bool) : Measure (ℝ × Phase) := (layerRanks P c).fst

private theorem colourMeasure_eq (P : Law) (c : Bool) : colourMeasure P c =
    ((P : Measure Entry).restrict {u | u.2.1 = c}).map Prod.fst :=
  Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd)

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (colourMeasure P c) := by
  rw [colourMeasure_eq]
  exact ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private theorem project_colourMeasure (P : Law) (c : Bool) (i : ℕ → ℕ) :
    MeasurePreserving (projectBase i) (colourMeasure P c) (colourMeasure (projectLaw i P) c) := by
  have hπ : Measurable (projectBase i) := measurable_id.prodMap (measurable_project i)
  refine ⟨hπ, ?_⟩
  rw [colourMeasure_eq, colourMeasure_eq, Measure.map_map (show Measurable (projectBase i) from hπ) measurable_fst]
  change _ = (((P : Measure Entry).map (projectEntry i)).restrict {u | u.2.1 = c}).map Prod.fst
  have hC : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton c)
  rw [Measure.restrict_map (measurable_projectEntry i) hC,
    Measure.map_map measurable_fst (measurable_projectEntry i)]
  rfl

/-- A projected zero of the varying weight gives unit common-colour weight at
almost every lift. This only uses the projection of the colour marginal. -/
theorem unit_of_projected_zero {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Realizes e) (hi : IsFactor d m i) (c : Bool) :
    ∀ᵐ u ∂axis.prod d.haar,
      sectionWeight m (projectLaw i d.law) (!c) (u.1,project i u.2) = 0 →
        weight d.law d.haar c u = 1 := by
  let := (model_haar hd).prob
  let := (model_haar hm).prob
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  let P := projectLaw i d.law
  let k := !c
  let F := projectBase i
  let b := axis.prod m.haar
  let ρ := colourMeasure P k
  have hbase := hd.2.2.2.2.2.2.2.2.2.2.1
  have hb : MeasurePreserving F (axis.prod d.haar) b :=
    (MeasurePreserving.id axis).prod (factor_haar hd hm hi)
  have hcol := project_colourMeasure d.law k i
  have hle : colourMeasure d.law k ≤ axis.prod d.haar := by
    rw [colourMeasure_eq, ← hbase]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have hac : ρ ≪ b := by
    rw [show ρ = (colourMeasure d.law k).map F from hcol.map_eq.symm, ← hb.map_eq]
    exact hle.absolutelyContinuous.map hb.measurable
  have hpos : ∀ᵐ u ∂ρ, 0 < sectionWeight m P k u := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top ρ b),
      hac.ae_le (sectionWeight_eq_weight m P k)] with u hu hfin hsw
    change sectionWeight m P k u = (ρ.rnDeriv b u).toReal at hsw
    rw [hsw]
    exact ENNReal.toReal_pos hu.ne' hfin.ne
  have hfull := hcol.quasiMeasurePreserving.ae hpos
  have h := Measure.ae_rnDeriv_ne_zero_imp_of_ae (axis.prod d.haar) hfull
  have hW (j : Bool) : Measurable (weight d.law d.haar j) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hsum' := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (((hW false).comp measurable_swap).add
    ((hW true).comp measurable_swap)) (measurable_const (a := (1 : ℝ))))).mpr
    (Submission.Lib.ExclusiveFibreRanks.ae_weights_add hbase)
  have hsum := (measurePreserving_swap (μ := axis) (ν := d.haar)).quasiMeasurePreserving.ae hsum'
  filter_upwards [h, hsum] with u hpos hsum hz
  have hzero : weight d.law d.haar (!c) u = 0 := by
    change ((colourMeasure d.law k).rnDeriv (axis.prod d.haar) u).toReal = 0
    rw [not_ne_iff.mp (fun hp ↦ (hpos hp).ne' hz), ENNReal.toReal_zero]
  change weight d.law d.haar false u + weight d.law d.haar true u = 1 at hsum
  cases c <;> simp_all

theorem section_eq_doubled {m : Model} [IsFiniteMeasure m.haar] {P Q : Law} {k : Bool}
    (hw : ∀ᵐ u ∂axis.prod m.haar, weight Q m.haar k u = weight P m.haar k (2*u.1,u.2)) :
    ∀ᵐ u ∂axis.prod m.haar, sectionWeight m Q k u = sectionWeight m P k (2*u.1,u.2) := by
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  have hp := (double_axis.prodMap (MeasurePreserving.id m.haar).quasiMeasurePreserving).ae
    (sectionWeight_eq_weight m P k)
  filter_upwards [hw, sectionWeight_eq_weight m Q k, hp] with u he hq hp
  exact hq.trans (he.trans hp.symm)

theorem region_measurable (m : Model) (P : Law) (k : Bool) (x : ℝ) :
    MeasurableSet (region m P k x) := by
  have h := (measurable_sectionWeight m k).comp (measurable_prodMk_left (x := P))
  have hh := h.comp (measurable_prodMk_left (x := x))
  have hs := measurableSet_lt (measurable_const (a := (1/2:ℝ))) hh
  exact hs

theorem halfArc_region {ν : Measure Phase} {f : Phase → ℝ} (h : IsHalfArc ν f) :
    ν {z | 1/2 < f z} = 1/2 ∧ ∀ᵐ z ∂ν, ¬1/2 < f z → f z = 0 := by
  classical
  obtain ⟨γ, cut, hchar, hf⟩ := h
  let I := Ioo cut (cut + 1/2)
  let arc := ((↑) : ℝ → AddCircle (1:ℝ)) '' I
  have hmeas : MeasurableSet arc := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  have hbin : ∀ᵐ z ∂ν, ((1/2 < f z) ↔ characterValue γ z ∈ arc) ∧ (¬1/2 < f z → f z = 0) := by
    filter_upwards [hf] with z hz
    change f z = arc.indicator (fun _ ↦ (1 : ℝ)) (characterValue γ z) at hz
    by_cases hm : characterValue γ z ∈ arc <;> norm_num [hz, hm]
  refine ⟨?_, hbin.mono fun _ h ↦ h.2⟩
  calc
    ν {z | 1/2 < f z} = ν (characterValue γ ⁻¹' arc) :=
      measure_congr (hbin.mono fun _ h ↦ h.1)
    _ = ν.map (characterValue γ) arc :=
      (Measure.map_apply (Submission.Lib.PhaseFlows.continuous_characterValue γ).measurable hmeas).symm
    _ = _ := by
      rw [hchar, AddCircle.add_projection_respects_measure 1 cut hmeas]
      have hI : I ⊆ Ioc cut (cut+1) := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
      have hpre : ((↑) : ℝ → AddCircle (1:ℝ)) ⁻¹' arc ∩ Ioc cut (cut+1) = I := by
        ext y
        constructor
        · rintro ⟨⟨w, hw, hwy⟩, hy⟩
          exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hI hw) hy).mp hwy ▸ hw
        · exact fun hy ↦ ⟨mem_image_of_mem _ hy, hI hy⟩
      rw [hpre, show I = Ioo cut (cut+1/2) from rfl, Real.volume_Ioo, add_sub_cancel_left]
      norm_num [ENNReal.ofReal_div_of_pos]

end
end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
