import Submission.Obl.E197__balanced_arcs_of_stable_factor.Layers

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open Submission.Lib.RetainedColourWeights
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

theorem colourLayer_fst (m : Model) (P : Law) (c : Bool) (v : Base) :
    (colourLayer m P c v).fst = (fibre m v.2).withDensity (fun z ↦ density P m.haar c (v.1,z)) := by
  ext B hB
  rw [Measure.fst_apply hB, layer_apply, ← prod_univ, Measure.compProd_apply_prod hB .univ,
    withDensity_apply _ hB]
  simp only [Kernel.sectR_apply, massKernel_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]

theorem colourLayer_snd {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) {P : Law}
    (hb : (P : Measure Entry).map Prod.fst = expo.prod m.haar) (c : Bool) :
    ∀ᵐ v ∂expo.prod m.ordinaryHaar, (colourLayer m P c v).snd =
      massKernel (projectLaw m.ordinaryCoordinate P) m.ordinaryHaar c v := by
  let := haarProb hm
  have ho : (projectLaw m.ordinaryCoordinate P : Measure Entry).map Prod.fst = expo.prod m.ordinaryHaar := project_base hb m.ordinaryCoordinate
  have h : (colourLayer m P c).map Prod.snd =ᵐ[expo.prod m.ordinaryHaar]
      massKernel (projectLaw m.ordinaryCoordinate P) m.ordinaryHaar c := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map measurable_snd, comp_colourLayer hm hb,
      Measure.map_map (measurable_id.prodMap measurable_snd) (measurable_record m),
      comp_massKernel ho, projected_ranks]
    rfl
  filter_upwards [h] with v hv
  exact (Kernel.map_apply _ measurable_snd _).symm.trans hv

theorem factor_base {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) :
    (projectLaw i d.law : Measure Entry).map Prod.fst = expo.prod m.haar := by
  let := haarProb hd
  rw [project_base (base_eq hd), (factor_haar hd hm hf).map_eq]

def phaseRankMap (i : ℕ → ℕ) : Phase × ℝ → Phase × ℝ := Prod.map (project i) id

theorem measurable_phaseRankMap (i : ℕ → ℕ) : Measurable (phaseRankMap i) :=
  (measurable_project _).prodMap measurable_id

theorem layer_transport {e : Bool → ℕ → ℕ} {d m : Model} {i : ℕ → ℕ}
    (hd : d.Full e) (hm : m.Full e) (hf : IsFactor d m i) (c : Bool) :
    ∀ᵐ v ∂expo.prod d.ordinaryHaar, MeasurePreserving (phaseRankMap i) (colourLayer d d.law c v)
      (colourLayer m (projectLaw i d.law) c v) := by
  let := haarProb hd
  let := haarProb hm
  have hH := (ordinary_map hd hm hf).1
  have hs : ∀ᵐ y ∂layerRanks d.law c, y.1.2 ∈ d.group := by
    apply ae_of_ae_map (p := fun v : Base ↦ v.2 ∈ d.group) (f := Prod.fst) measurable_fst.aemeasurable
    exact (layer_le (base_eq hd) c).absolutelyContinuous.ae_le
      (Measure.quasiMeasurePreserving_snd.ae (group_support hd))
  have h : (colourLayer d d.law c).map (phaseRankMap i) =ᵐ[expo.prod d.ordinaryHaar]
      colourLayer m (projectLaw i d.law) c := by
    apply Kernel.ae_eq_of_compProd_eq
    rw [Measure.compProd_map (measurable_phaseRankMap i), comp_colourLayer hd (base_eq hd), hH,
      comp_colourLayer hm (factor_base hd hm hf), projected_ranks,
      Measure.map_map (measurable_id.prodMap (measurable_phaseRankMap _)) (measurable_record _),
      Measure.map_map (measurable_record _) (measurable_rankProjection _)]
    exact Measure.map_congr (hs.mono fun y hy ↦ congrArg
      (fun z ↦ ((y.1.1,z), project i y.1.2,y.2)) (funext (hf.2.2 _ hy)))
  filter_upwards [h] with v hv
  exact ⟨measurable_phaseRankMap i,(Kernel.map_apply _ (measurable_phaseRankMap _) _).symm.trans hv⟩

def jointStable (m : Model) : Set Phase := stable m.law m.haar false univ ∩ stable m.law m.haar true univ

theorem measurable_jointStable (m : Model) : MeasurableSet (jointStable m) :=
  measurableSet_stable.inter measurableSet_stable

theorem positive_stable_fibres {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) (hreg : m.Regular) :
    ∀ᵐ s ∂m.ordinaryHaar, 0 < fibre m s (jointStable m) := by
  let := haarProb hm
  let J := jointStable m
  have hJ := measurable_jointStable m
  let f := fun s ↦ fibre m s J
  have hf : Measurable f := (fibre m).measurable_coe hJ
  have hD : m.ordinaryHaar.withDensity f = (m.haar.restrict J).map (project m.ordinaryCoordinate) := by
    ext S hS
    rw [withDensity_apply _ hS, ← Measure.compProd_apply_prod hS hJ, ordinary_fibre_disintegration hm,
      Measure.map_apply (show Measurable (fun z : Phase ↦ (project m.ordinaryCoordinate z,z)) from (measurable_project _).prodMk measurable_id) (hS.prod hJ),
      Measure.map_apply (measurable_project _) hS, Measure.restrict_apply ((measurable_project _) hS)]
    rfl
  have heq := m.ordinaryHaar.rnDeriv_withDensity hf
  rw [hD] at heq
  exact (hreg.2.and heq).mono fun _ h ↦ h.1.trans_eq h.2

theorem layer_stable_graph {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) {P : Law}
    (hb : (P : Measure Entry).map Prod.fst = expo.prod m.haar) (hi : Inherits m.law P m.haar univ)
    (c : Bool) : ∃ R : Phase → ℝ, Measurable R ∧ ∀ᵐ v ∂expo.prod m.ordinaryHaar,
      ∀ᵐ zr ∂colourLayer m P c v, zr.1 ∈ jointStable m → zr.2 = R zr.1 := by
  let := haarProb hm
  have hsub : jointStable m ≤ᵐ[m.haar] stable P m.haar c univ := by
    filter_upwards [hi c] with p hp hJ
    apply hp.2
    cases c
    · exact hJ.1
    · exact hJ.2
  obtain ⟨R,hR,h⟩ := (stable_on_iff (measurable_jointStable m) MeasurableSet.univ
    (phase_marginal_of_base hb)).mp hsub
  refine ⟨R,hR,?_⟩
  let T := {yr : Base × Phase × ℝ | yr.2.1 ∈ jointStable m → yr.2.2 = R yr.2.1}
  have hT : MeasurableSet T := (measurable_snd.fst (measurable_jointStable m)).imp
    (measurableSet_eq_fun measurable_snd.snd (hR.comp measurable_snd.fst))
  apply Measure.ae_ae_of_ae_compProd (p := fun y ↦ y ∈ T)
  rw [comp_colourLayer hm hb]
  apply (ae_map_iff (p := fun x ↦ x ∈ T) (measurable_record _).aemeasurable hT).mpr
  change ∀ᵐ y ∂Measure.map (fun u : Entry ↦ (u.1,u.2.2)) ((P : Measure Entry).restrict _), record m y ∈ T
  apply (ae_map_iff (p := fun y ↦ record m y ∈ T) (measurable_fst.prodMk measurable_snd.snd).aemeasurable
    (measurable_record _ hT)).mpr
  have hc : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton c)
  exact (ae_restrict_iff' hc).mpr (h.mono fun u hv hc ↦ hv ⟨mem_univ _,hc⟩)

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor
