import Submission.Lib.AngularChartMeasure
import Submission.Lib.DyadicSections
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks
import Submission.Obl.E197__exists_flow_detecting_residue_arcs

namespace Submission.Obl.E197__carry_order_at_sublinear_anchor

open MeasureTheory Filter Set ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Lib.StationaryArcKernels Submission.Lib.LayerHalfArcs
open Submission.Lib.ResidueArcs Submission.Lib.AngularChartMeasure
open Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Obl.E197__exists_flow_detecting_residue_arcs
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {m : Model} {e : Bool → ℕ → ℕ} {lo hi : ℝ}

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- Pull a base-law test back to any positive layer and angle, up to null sets. -/
theorem ae_chart {γ : Coeff} (hm : m.Realizes e) (C : KernelChart m γ)
    {P : ℝ × Phase → Prop} (hP : ∀ᵐ z ∂(expMeasure 1).prod m.haar, P z) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ k : angleKernel m γ ∂C.haar,
      P (x,C.lift t+(k : Phase)) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
    (Submission.Lib.DyadicSections.positiveVolume_ac_exp.ae_le (Measure.ae_ae_of_ae_prod hP))]
    with x hp hx
  exact Measure.ae_ae_of_ae_prod (p := fun z : ℝ × angleKernel m γ ↦ P (x,C.lift z.1+(z.2 : Phase)))
    ((quasiMeasurePreserving_angular_chart hm C).ae (hp hx))

/-- Reassemble the pure colour statement from the ordinary fibres. -/
private theorem strip_purity (hm : m.Full e) (W : PureStrip m lo hi) :
    ∀ᵐ x ∂volume.restrict (Ioo lo hi), ∀ᵐ p ∂m.haar, project m.ordinaryCoordinate p ∈ W.residues →
      characterValue W.character p ∈ ((↑) : ℝ → Torus) '' Ioo W.left W.right →
      weight m.law m.haar false (x,p) = if W.colour then 0 else 1 := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let μ : Measure ℝ := volume.restrict (Ioo lo hi)
  let arc := ((↑) : ℝ → Torus) '' Ioo W.left W.right
  let G := {z : ℝ × Phase | characterValue W.character z.2 ∈ arc →
    weight m.law m.haar false z = if W.colour then 0 else 1}
  have hG : MeasurableSet G :=
    (((continuous_evalChar W.character).measurable.comp measurable_snd)
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet).imp
      (measurableSet_eq_fun (measurable_phaseWeight m false) measurable_const)
  let F := {p : Phase | ∀ᵐ x ∂μ, (x,p) ∈ G}
  have hF : MeasurableSet F :=
    (measurable_measure_prodMk_right (μ := μ) hG.compl) (measurableSet_singleton 0)
  have hpair : ∀ᵐ z ∂m.ordinaryHaar ⊗ₘ fibre m, z.1 ∈ W.residues → z.2 ∈ F := by
    apply (Measure.ae_compProd_iff ((measurable_fst W.measurable_residues).imp (measurable_snd hF))).mpr
    apply Eventually.of_forall
    intro s
    by_cases hs : s ∈ W.residues
    · have h := (Measure.ae_ae_comm (p := fun x p ↦ (x,p) ∈ G) (ν := fibre m s) hG).mp (W.pure s hs)
      exact h.mono fun p hp _ ↦ hp
    · exact .of_forall fun _ h ↦ (hs h).elim
  rw [ordinary_fibre_disintegration hm] at hpair
  have hπ := (continuous_ordinaryProjection m).measurable
  have hf := ae_of_ae_map (hπ.prodMk measurable_id).aemeasurable hpair
  apply (Measure.ae_ae_comm (p := fun x p ↦ project m.ordinaryCoordinate p ∈ W.residues → (x,p) ∈ G)
    (((hπ.comp measurable_snd) W.measurable_residues).imp hG)).mpr
  filter_upwards [hf] with p hp
  by_cases hs : project m.ordinaryCoordinate p ∈ W.residues
  · exact (hp hs : ∀ᵐ x ∂μ, (x,p) ∈ G).mono fun x hx _ ↦ hx
  · exact .of_forall fun _ h ↦ (hs h).elim

/-- A window containing the represented rank on an eligible strip site has
full density there, throughout the real part of the window. -/
theorem strip_window_density (hm : m.Full e) (hlo : 0 < lo) (W : PureStrip m lo hi)
    (C : KernelChart m W.character) (R : KernelRank W C) (l : Label) (hl : l.colour = W.colour) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo lo hi → ∀ᵐ t ∂(volume : Measure ℝ),
      t ∈ Ioo W.left W.right → ∀ᵐ k ∂C.haar, k ∈ sites m W.character W.residues →
      x ∈ Ioo (l.realLower : ℝ) l.realUpper → R.rank k ∈ Ioo (l.rankLower : ℝ) l.rankUpper →
      l.density m (x,C.lift t+(k : Phase)) = 1 := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  have ⟨_,_,_,_,_,_,_,_,_,_,hbase,_⟩ := hm.1
  have hsum := ae_chart hm.1 C (ae_phaseWeight_false_add_phaseWeight_true_eq_one hbase)
  have hden := ae_chart hm.1 C (ae_density_eq_phaseWeight_mul_condKernel hm.1 l)
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (strip_purity hm W),
    (ae_restrict_iff' measurableSet_Ioo).mp R.represents, hsum, hden] with x hpx hrx hsx hdx hx
  have hx' := hlo.trans hx.1
  have hp := Measure.ae_ae_of_ae_prod (p := fun z : ℝ × angleKernel m W.character ↦
    project m.ordinaryCoordinate (C.lift z.1+(z.2 : Phase)) ∈ W.residues →
    characterValue W.character (C.lift z.1+(z.2 : Phase)) ∈ ((↑) : ℝ → Torus) '' Ioo W.left W.right →
    weight m.law m.haar false (x,C.lift z.1+(z.2 : Phase)) = if W.colour then 0 else 1)
    ((quasiMeasurePreserving_angular_chart hm.1 C).ae (hpx hx))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hrx hx), hsx hx', hdx hx', hp]
    with t hr hs hd hp ht
  filter_upwards [hr ht, hs, hd, hp] with k hr hs hd hp hk hreal hrank
  have hres : project m.ordinaryCoordinate (C.lift t+(k : Phase)) ∈ W.residues := by
    change ordinaryProjection m (C.lift t+(k : Phase)) ∈ W.residues
    rw [(ordinaryProjection m).map_add, show ordinaryProjection m (C.lift t) = 0 from (C.lift_mem t).2, zero_add]
    exact hk
  have hang : characterValue W.character (C.lift t+(k : Phase)) = (t : Torus) := by
    change evalChar W.character _ = _
    rw [map_add, show evalChar W.character (k : Phase) = 0 from k.property.2,
      add_zero]
    exact C.angle_lift t
  have hc := hp hres ⟨t,ht,hang.symm⟩
  have hw : weight m.law m.haar W.colour (x,C.lift t+(k : Phase)) = 1 := by
    cases h : W.colour <;> simp [h] at hc ⊢
    · exact hc
    · linarith
  have hbin : (layerRanks m.law W.colour).condKernel (x,C.lift t+(k : Phase))
      (Ioo (l.rankLower : ℝ) l.rankUpper) = 1 := by
    rw [← measure_univ (μ := (layerRanks m.law W.colour).condKernel (x,C.lift t+(k : Phase)))]
    apply measure_congr
    filter_upwards [hr hk] with r he
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ he ▸ hrank⟩
  rw [hd, indicator_of_mem (show 0 < x ∧ x ∈ Ioo (l.realLower : ℝ) l.realUpper from ⟨hx',hreal⟩),
    hl, hw, hbin, ENNReal.toReal_one, mul_one]

end
end Submission.Obl.E197__carry_order_at_sublinear_anchor
