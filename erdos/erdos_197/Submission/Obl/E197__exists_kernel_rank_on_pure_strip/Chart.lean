import Submission.Lib.AngularChartMeasure
import Submission.Obl.E197__exists_flow_detecting_residue_arcs
import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalRanks

namespace Submission.Obl.E197__exists_kernel_rank_on_pure_strip

open MeasureTheory ProbabilityTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Lib.StationaryArcKernels Submission.Lib.LayerHalfArcs
open Submission.Lib.ResidueArcs (fibre fibre_markov)
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open Submission.Obl.E197__half_arc_at_two_varying_ranks

noncomputable section

variable {e : Bool → ℕ → ℕ} {m : Model} {γ : Coeff} {lo hi : ℝ}

abbrev Plane := ℝ × ℝ
abbrev plane : Measure Plane := (volume : Measure ℝ).prod volume
abbrev Domain (m : Model) (γ : Coeff) := Plane × angleKernel m γ
abbrev chartMeasure (C : KernelChart m γ) : Measure (Domain m γ) := plane.prod C.haar

def stripBox (W : PureStrip m lo hi) : Set Plane := Ioo lo hi ×ˢ Ioo W.left W.right
def stripSites (W : PureStrip m lo hi) : Set (Domain m W.character) :=
  stripBox W ×ˢ sites m W.character W.residues

def chartSite (C : KernelChart m γ) : Domain m γ →+ ℝ × Phase :=
  ((AddMonoidHom.fst ℝ ℝ).comp (.fst ..)).prod
    ((C.lift.comp ((AddMonoidHom.snd ℝ ℝ).comp (.fst ..))) +
      ((angleKernel m γ).subtype.comp (.snd ..)))

theorem measurable_chartSite (C : KernelChart m γ) : Measurable (chartSite C) :=
  measurable_fst.fst.prodMk ((C.continuous_lift.measurable.comp measurable_fst.snd).add
    (measurable_subtype_coe.comp measurable_snd))

theorem measurable_sites (W : PureStrip m lo hi) : MeasurableSet (sites m W.character W.residues) :=
  ((continuous_ordinaryProjection m).measurable.comp measurable_subtype_coe) W.measurable_residues

theorem measurable_stripSites (W : PureStrip m lo hi) : MeasurableSet (stripSites W) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).prod (measurable_sites W)

theorem closed_angleKernel (hm : m.Realizes e) (γ : Coeff) : IsClosed (angleKernel m γ : Set Phase) :=
  hm.2.2.1.inter (isClosed_singleton.preimage (continuous_evalChar γ))

theorem chartSite_qmp (hm : m.Realizes e) (C : KernelChart m γ) :
    QuasiMeasurePreserving (chartSite C) (chartMeasure C) ((volume : Measure ℝ).prod m.haar) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  exact ((QuasiMeasurePreserving.id volume).prodMap
    (Submission.Lib.AngularChartMeasure.quasiMeasurePreserving_angular_chart hm C)).comp (measurePreserving_prodAssoc volume volume C.haar).quasiMeasurePreserving

/-- Pull back a full-base almost-everywhere statement wherever the numerical
coordinate is positive. -/
theorem ae_chart_of_ae {P : ℝ × Phase → Prop} (hm : m.Realizes e) (C : KernelChart m γ)
    (hP : ∀ᵐ z ∂(expMeasure 1).prod m.haar, P z) :
    ∀ᵐ q ∂chartMeasure C, 0 < q.1.1 → P (chartSite C q) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  have h := (ae_expMeasure_prod_iff m.haar one_pos).mp hP
  rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (measurableSet_Ioi.prod .univ)] at h
  filter_upwards [(chartSite_qmp hm C).ae h] with q hq hx
  exact hq ⟨hx, mem_univ _⟩

/-- Undo the ordinary-fibre disintegration in the definition of purity. -/
theorem chart_weight_pos (hm : m.Full e) (W : PureStrip m lo hi) (hlo : 0 < lo)
    (C : KernelChart m W.character) :
    ∀ᵐ q ∂chartMeasure C, q ∈ stripSites W → 0 < weight m.law m.haar W.colour (chartSite C q) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let J := ((↑) : ℝ → Torus) '' Ioo W.left W.right
  have hJ : MeasurableSet J := (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
  let v : ℝ := if W.colour then 0 else 1
  let I := Ioo lo hi
  let pure (p : Phase) (x : ℝ) := characterValue W.character p ∈ J →
    weight m.law m.haar false (x,p) = v
  have hmeas : MeasurableSet {z : Phase × ℝ | pure z.1 z.2} :=
    (((continuous_evalChar W.character).measurable.comp measurable_fst) hJ).imp
      (measurableSet_eq_fun ((measurable_phaseWeight m false).comp measurable_swap) measurable_const)
  have hprop : MeasurableSet {p : Phase | ∀ᵐ x ∂volume.restrict I, pure p x} := by
    simp only [ae_iff]
    exact (measurable_measure_prodMk_left (ν := volume.restrict I) hmeas.compl)
      (measurableSet_singleton 0)
  have hcoupled : ∀ᵐ z ∂m.ordinaryHaar ⊗ₘ fibre m, z.1 ∈ W.residues →
      ∀ᵐ x ∂volume.restrict I, pure z.2 x := by
    apply Measure.ae_compProd_of_ae_ae ((measurable_fst W.measurable_residues).imp (measurable_snd hprop))
    refine .of_forall fun s ↦ ?_
    by_cases hs : s ∈ W.residues
    · have hs' : ∀ᵐ x ∂volume.restrict I, ∀ᵐ p ∂fibre m s, pure p x := W.pure s hs
      exact ((Measure.ae_ae_comm (p := pure) hmeas).mpr hs').mono fun _ hp _ ↦ hp
    · exact .of_forall fun _ h ↦ (hs h).elim
  rw [ordinary_fibre_disintegration hm] at hcoupled
  have hp := ae_of_ae_map ((continuous_ordinaryProjection m).measurable.prodMk measurable_id).aemeasurable
    hcoupled
  have hbase : ∀ᵐ z ∂(volume : Measure ℝ).prod m.haar, z.1 ∈ I → project m.ordinaryCoordinate z.2 ∈ W.residues →
      pure z.2 z.1 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioo).imp
      (((continuous_ordinaryProjection m).measurable.comp measurable_snd W.measurable_residues).imp
        (measurable_swap hmeas)))).mpr
    apply (Measure.ae_ae_comm (p := fun p x ↦ x ∈ I → project m.ordinaryCoordinate p ∈ W.residues →
      pure p x) ((measurable_snd measurableSet_Ioo).imp
        ((((continuous_ordinaryProjection m).measurable.comp measurable_fst) W.measurable_residues).imp hmeas))).mp
    filter_upwards [hp] with p h
    by_cases hs : project m.ordinaryCoordinate p ∈ W.residues
    · exact ((ae_restrict_iff' measurableSet_Ioo).mp (h hs)).mono fun x hx hi _ ↦ hx hi
    · exact .of_forall fun _ _ h ↦ (hs h).elim
  have hsum := ae_chart_of_ae hm.1 C (ae_phaseWeight_false_add_phaseWeight_true_eq_one
    (model := m) hm.1.2.2.2.2.2.2.2.2.2.2.1)
  filter_upwards [(chartSite_qmp hm.1 C).ae hbase, hsum] with q hq hadd hS
  have hp' : ordinaryProjection m (C.lift q.1.2 + (q.2 : Phase)) = ordinaryProjection m q.2 := by
    rw [map_add, (show ordinaryProjection m (C.lift q.1.2) = 0 from (C.lift_mem _).2), zero_add]
  have hγ : evalChar W.character (C.lift q.1.2 + (q.2 : Phase)) = (q.1.2 : Torus) := by
    rw [map_add, (show evalChar W.character (q.2 : Phase) = 0 from q.2.property.2), add_zero]
    exact C.angle_lift _
  have hpure := hq hS.1.1 (show ordinaryProjection m (C.lift q.1.2 + (q.2 : Phase)) ∈ W.residues from hp'.symm ▸ hS.2) ⟨q.1.2,hS.1.2,hγ.symm⟩
  specialize hadd (hlo.trans hS.1.1.1)
  change weight m.law m.haar false (chartSite C q) = v at hpure
  cases hcol : W.colour <;> simp [v,hcol] at hpure <;> linarith

end
end Submission.Obl.E197__exists_kernel_rank_on_pure_strip
