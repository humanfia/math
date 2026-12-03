import Submission.Obl.E197__balanced_arcs_of_stable_factor.Fibre
import Submission.Lib.RetainedColourWeights

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.RankInheritance
open Submission.Lib.RetainedColourWeights
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

abbrev Base := ℝ × Phase

scoped instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

def density (P : Law) (H : Measure Phase) (c : Bool) (v : Base) : ℝ≥0∞ :=
  min ((layerRanks P c).fst.rnDeriv (expo.prod H) v) 1

theorem measurable_density (P : Law) (H : Measure Phase) (c : Bool) :
    Measurable (density P H c) := (Measure.measurable_rnDeriv _ _).min measurable_const

theorem layer_le {P : Law} {H : Measure Phase}
    (hb : (P : Measure Entry).map Prod.fst = expo.prod H) (c : Bool) :
    (layerRanks P c).fst ≤ expo.prod H := by
  change Measure.map Prod.fst (Measure.map _ _) ≤ _
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd), ← hb]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

theorem density_eq {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : (P : Measure Entry).map Prod.fst = expo.prod H) (c : Bool) :
    density P H c =ᵐ[expo.prod H] (layerRanks P c).fst.rnDeriv (expo.prod H) :=
  (Measure.rnDeriv_le_one_of_le (layer_le hb c)).mono fun _ hz ↦ min_eq_left hz

theorem section_eq_density {m : Model} [IsFiniteMeasure m.haar] {P : Law}
    (hb : (P : Measure Entry).map Prod.fst = expo.prod m.haar) (c : Bool) :
    ∀ᵐ v ∂expo.prod m.haar, sectionWeight m P c v = (density P m.haar c v).toReal := by
  filter_upwards [sectionWeight_eq_weight m P c, density_eq hb c] with v hv hd
  rw [hv, hd]
  rfl

def massKernel (P : Law) (H : Measure Phase) (c : Bool) : Kernel Base ℝ :=
  (layerRanks P c).condKernel.withDensity fun v _ ↦ density P H c v

scoped instance (P : Law) (H : Measure Phase) (c : Bool) : IsFiniteKernel (massKernel P H c) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top (fun _ _ ↦ min_le_right _ _)

theorem massKernel_apply (P : Law) (H : Measure Phase) (c : Bool) (v : Base) :
    massKernel P H c v = density P H c v • (layerRanks P c).condKernel v := by
  change Kernel.withDensity _ _ v = _
  rw [Kernel.withDensity_apply _ (f := fun (v : Base) (_ : ℝ) ↦ density P H c v) ((measurable_density _ _ _).comp measurable_fst), withDensity_const]

theorem comp_massKernel {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hb : (P : Measure Entry).map Prod.fst = expo.prod H) (c : Bool) :
    expo.prod H ⊗ₘ massKernel P H c = layerRanks P c := by
  let K := (layerRanks P c).condKernel
  let : IsFiniteKernel (K.withDensity (fun v _ ↦ density P H c v)) := inferInstanceAs (IsFiniteKernel (massKernel P H c))
  have h := Measure.compProd_withDensity (μ := expo.prod H) (κ := K)
    (g := fun v _ ↦ density P H c v) ((measurable_density P H c).comp measurable_fst)
  change expo.prod H ⊗ₘ K.withDensity _ = _
  rw [h, ← Measure.withDensity_compProd (measurable_density _ _ _),
    withDensity_congr_ae (density_eq hb c), Measure.withDensity_rnDeriv_eq _ _ (layer_le hb c).absolutelyContinuous]
  exact Measure.disintegrate _ _

def rankProjection (j : ℕ → ℕ) (v : Base × ℝ) : Base × ℝ := ((v.1.1,project j v.1.2), v.2)

theorem measurable_rankProjection (j : ℕ → ℕ) : Measurable (rankProjection j) :=
  (measurable_fst.fst.prodMk ((measurable_project j).comp measurable_fst.snd)).prodMk measurable_snd

theorem projected_ranks (P : Law) (c : Bool) (j : ℕ → ℕ) :
    layerRanks (projectLaw j P) c = (layerRanks P c).map (rankProjection j) := by
  change Measure.map _ (((P : Measure Entry).map (projectEntry j)).restrict _) = Measure.map _ (Measure.map _ _)
  have hc : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton c)
  rw [Measure.restrict_map (measurable_projectEntry j) hc,
    Measure.map_map (measurable_fst.prodMk measurable_snd.snd) (measurable_projectEntry j),
    Measure.map_map (measurable_rankProjection _) (measurable_fst.prodMk measurable_snd.snd)]
  rfl

def baseFibre (m : Model) : Kernel Base Phase := (fibre m).comap Prod.snd measurable_snd

scoped instance (m : Model) : IsMarkovKernel (baseFibre m) := by delta baseFibre; infer_instance

def mark (m : Model) (v : Base) : Base × Phase := ((v.1, project m.ordinaryCoordinate v.2), v.2)

theorem measurable_mark (m : Model) : Measurable (mark m) :=
  (measurable_fst.prodMk ((measurable_project _).comp measurable_snd)).prodMk measurable_snd

theorem comp_baseFibre {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) :
    expo.prod m.ordinaryHaar ⊗ₘ baseFibre m = (expo.prod m.haar).map (mark m) := by
  let := haarProb hm
  apply Measure.ext_of_lintegral
  intro g hg
  rw [Measure.lintegral_compProd hg, lintegral_map hg (measurable_mark m),
    lintegral_prod _ hg.lintegral_kernel_prod_right'.aemeasurable,
    lintegral_prod (fun a : Base ↦ g (mark m a)) (hg.comp (measurable_mark m)).aemeasurable]
  apply lintegral_congr
  intro x
  let G (sz : Phase × Phase) := g ((x,sz.1),sz.2)
  have hG : Measurable G := hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ s, ∫⁻ z, G (s,z) ∂fibre m s ∂m.ordinaryHaar) = _
  rw [← Measure.lintegral_compProd hG, ordinary_fibre_disintegration hm,
    lintegral_map hG (show Measurable (fun z : Phase ↦ (project m.ordinaryCoordinate z,z)) from (measurable_project _).prodMk measurable_id)]
  rfl

/-- Restricting a full-base almost-everywhere fact to typical ordinary layers. -/
theorem ae_fibre {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) {p : Base → Prop}
    (h : ∀ᵐ v ∂expo.prod m.haar, p v) :
    ∀ᵐ v ∂expo.prod m.ordinaryHaar, ∀ᵐ z ∂fibre m v.2, p (v.1,z) := by
  let := haarProb hm
  let unmark (v : Base × Phase) := (v.1.1,v.2)
  have hum : Measurable unmark := measurable_fst.fst.prodMk measurable_snd
  have he : ((expo.prod m.ordinaryHaar) ⊗ₘ baseFibre m).map unmark = expo.prod m.haar := by
    rw [comp_baseFibre hm, Measure.map_map hum (measurable_mark _)]
    exact Measure.map_id
  rw [← he] at h
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map hum.aemeasurable h)

def layer (m : Model) (κ : Kernel Base ℝ) : Kernel Base (Phase × ℝ) :=
  baseFibre m ⊗ₖ κ.comap (fun v : Base × Phase ↦ (v.1.1,v.2)) (measurable_fst.fst.prodMk measurable_snd)

scoped instance (m : Model) (κ : Kernel Base ℝ) [IsFiniteKernel κ] : IsFiniteKernel (layer m κ) := by
  delta layer; infer_instance

theorem layer_apply (m : Model) (κ : Kernel Base ℝ) [IsFiniteKernel κ] (v : Base) :
    layer m κ v = fibre m v.2 ⊗ₘ κ.sectR v.1 := by
  delta layer
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  rfl

def record (m : Model) (y : Base × ℝ) : Base × Phase × ℝ :=
  ((y.1.1,project m.ordinaryCoordinate y.1.2),y.1.2,y.2)

theorem measurable_record (m : Model) : Measurable (record m) :=
  (measurable_fst.fst.prodMk ((measurable_project _).comp measurable_fst.snd)).prodMk
    (measurable_fst.snd.prodMk measurable_snd)

theorem comp_layer {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) (κ : Kernel Base ℝ)
    [IsFiniteKernel κ] :
    (expo.prod m.ordinaryHaar) ⊗ₘ layer m κ = (expo.prod m.haar ⊗ₘ κ).map (record m) := by
  let := haarProb hm
  let K : Kernel (Base × Phase) ℝ := κ.comap (fun v : Base × Phase ↦ (v.1.1,v.2)) (measurable_fst.fst.prodMk measurable_snd)
  change _ ⊗ₘ (baseFibre m ⊗ₖ K) = _
  rw [← Measure.compProd_assoc', comp_baseFibre hm]
  apply Measure.ext_of_lintegral
  intro g hg
  have g₁ : Measurable (fun a : (Base × Phase) × ℝ ↦ g (MeasurableEquiv.prodAssoc a)) := hg.comp MeasurableEquiv.prodAssoc.measurable
  have g₂ : Measurable (fun a ↦ g (record m a)) := hg.comp (measurable_record _)
  rw [lintegral_map hg MeasurableEquiv.prodAssoc.measurable, Measure.lintegral_compProd g₁,
    lintegral_map (g₁.lintegral_kernel_prod_right' (κ := K)) (measurable_mark _),
    lintegral_map hg (measurable_record _), Measure.lintegral_compProd g₂]
  rfl

abbrev colourLayer (m : Model) (P : Law) (c : Bool) := layer m (massKernel P m.haar c)

theorem comp_colourLayer {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) {P : Law}
    (hb : (P : Measure Entry).map Prod.fst = expo.prod m.haar) (c : Bool) :
    expo.prod m.ordinaryHaar ⊗ₘ colourLayer m P c = (layerRanks P c).map (record m) := by
  let := haarProb hm
  rw [comp_layer hm, comp_massKernel hb]

end
end Submission.Obl.E197__balanced_arcs_of_stable_factor
