import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Geometry
import Submission.Obl.E197__exists_flow_detecting_residue_arcs

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__exists_flow_detecting_residue_arcs

theorem factor_residue {d m : Model} {i : ℕ → ℕ} (hi : IsFactor d m i) {p : Phase}
    (hp : p ∈ d.group) : ordinaryProjection m (project i p) = ordinaryProjection d p :=
  funext fun j ↦ (hi.2.2 p hp j).symm

theorem same_ordinary_haar {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Realizes e) (hi : IsFactor d m i) :
    d.ordinaryHaar = m.ordinaryHaar := by
  change _ = m.haar.map (ordinaryProjection m)
  rw [← (factor_haar hd hm hi).map_eq, Measure.map_map (continuous_ordinaryProjection m).measurable
    (Submission.Lib.RankInheritance.measurable_project i)]
  exact Measure.map_congr ((model_haar hd).support.mono fun p hp ↦ (factor_residue hi hp).symm)

theorem SplitHaar.residue_preserving {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (S : SplitHaar d) (hd : d.Realizes e) (hm : m.Realizes e) (hi : IsFactor d m i) :
    MeasurePreserving (ordinaryProjection d) S.shifts m.ordinaryHaar := by
  let := S.kernel_on.prob
  let := S.shifts_on.prob
  rw [← same_ordinary_haar hd hm hi]
  have hs := (measurePreserving_fst (μ := S.shifts) (ν := S.kernel)).map_eq
  change Measure.map Prod.fst (S.shifts.prod S.kernel) = S.shifts at hs
  refine ⟨(continuous_ordinaryProjection d).measurable, ?_⟩
  change _ = d.haar.map (ordinaryProjection d)
  rw [← hs, ← S.add.map_eq, Measure.map_map (continuous_ordinaryProjection d).measurable measurable_fst,
    Measure.map_map (continuous_ordinaryProjection d).measurable measurable_add]
  apply Measure.map_congr
  filter_upwards [quasiMeasurePreserving_snd.ae S.kernel_on.support] with p hp
  change ordinaryProjection d p.1 = ordinaryProjection d (p.1+p.2)
  rw [map_add, show ordinaryProjection d p.2 = 0 from hp.2, add_zero]

private noncomputable def cosetKernel {d : Model} (S : SplitHaar d) (i : ℕ → ℕ) :
    Kernel Phase Phase := by
  let := S.kernel_on.prob
  exact ⟨fun a ↦ S.kernel.map (fun z ↦ project i (a+z)),
    Measure.measurable_of_measurable_coe _ fun t ht ↦ by
      have hg (a : Phase) : Measurable (fun z ↦ project i (a+z)) :=
        (continuous_projection i).measurable.comp (measurable_const_add _)
      simp only [Measure.map_apply (hg _) ht]
      exact measurable_measure_prodMk_left (((continuous_projection i).measurable.comp measurable_add) ht)⟩

private theorem cosetKernel_apply {d : Model} (S : SplitHaar d) (i : ℕ → ℕ) (a : Phase) :
    cosetKernel S i a = S.kernel.map (fun z ↦ project i (a+z)) := rfl

private theorem cosetKernel_congr {d : Model} (S : SplitHaar d) (i : ℕ → ℕ) {a b : Phase}
    (ha : a ∈ d.group) (hb : b ∈ d.group) (he : ordinaryProjection d a = ordinaryProjection d b) :
    cosetKernel S i a = cosetKernel S i b := by
  have hdiff : a-b ∈ ordinaryKernel d :=
    ⟨d.group.sub_mem ha hb, by change ordinaryProjection d (a-b) = 0; rw [map_sub, he, sub_self]⟩
  let f (z : Phase) := project i (b+z)
  have hf : Measurable f := (continuous_projection i).measurable.comp (measurable_const_add _)
  have eqf : (fun z ↦ project i (a+z)) = f ∘ (fun z ↦ (a-b) + z) := by
    funext z
    change project i (a+z) = project i (b + (a-b+z))
    congr 1
    abel
  rw [cosetKernel_apply, cosetKernel_apply, eqf, ← Measure.map_map hf (measurable_const_add _),
    S.kernel_on.translate _ hdiff]

/-- A random variable may be lifted out of a conull set, even when the desired
predicate on its image has no specified measurability. -/
theorem ae_good_lifts {μ : Measure Phase} [IsFiniteMeasure μ] {r : Phase → Phase}
    (hr : Measurable r) {B : Phase → Prop} (hB : ∀ᵐ a ∂μ, B a) :
    ∀ᵐ s ∂μ.map r, ∀ᵐ a ∂condDistrib id r μ s, r a = s ∧ B a := by
  apply Measure.ae_ae_of_ae_compProd (p := fun p : Phase × Phase ↦ r p.2 = p.1 ∧ B p.2)
  rw [compProd_map_condDistrib hr.aemeasurable aemeasurable_id]
  have hg := hr.prodMk measurable_id
  have he : ∀ᵐ p ∂μ.map (fun a ↦ (r a, id a)), r p.2 = p.1 :=
    (ae_map_iff hg.aemeasurable (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst)).mpr
      (Eventually.of_forall fun _ ↦ rfl)
  refine he.and ?_
  have h : MeasurePreserving Prod.snd (μ.map (fun a ↦ (r a,id a))) μ :=
    ⟨measurable_snd, by rw [Measure.map_map measurable_snd hg]; exact Measure.map_id'⟩
  exact h.quasiMeasurePreserving.ae hB

set_option maxHeartbeats 250000 in
theorem SplitHaar.fibre_eq {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (S : SplitHaar d) (hd : d.Full e) (hm : m.Full e) (hi : IsFactor d m i) :
    ∀ᵐ a ∂S.shifts, fibre m (ordinaryProjection d a) =
      S.kernel.map (fun z ↦ project i (a+z)) := by
  let μ := S.shifts
  let ν := S.kernel
  let r := ordinaryProjection d
  let := S.kernel_on.prob
  let := S.shifts_on.prob
  let : IsProbabilityMeasure μ := S.shifts_on.prob
  let : IsProbabilityMeasure ν := S.kernel_on.prob
  let : IsProbabilityMeasure m.haar := (model_haar hm.1).prob
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  have hr : Measurable r := (continuous_ordinaryProjection _).measurable
  have hπ := (continuous_projection i).measurable
  have hrμ : μ.map r = m.ordinaryHaar := (S.residue_preserving hd.1 hm.1 hi).map_eq
  let L := cosetKernel S i
  let κ := condDistrib id r μ
  let : IsMarkovKernel L := ⟨fun a ↦ by
    change IsProbabilityMeasure (ν.map (fun z ↦ project i (a+z)))
    exact ⟨by rw [Measure.map_apply (show Measurable (fun z ↦ project i (a+z)) from
      hπ.comp (measurable_const_add a)) MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  have hκ : m.ordinaryHaar ⊗ₘ κ = μ.map (fun a ↦ (r a,a)) := by
    rw [← hrμ]
    exact compProd_map_condDistrib hr.aemeasurable aemeasurable_id
  have hsample : MeasurePreserving (fun p : Phase × Phase ↦ (r p.1, project i (p.1+p.2)))
      (μ.prod ν) (m.ordinaryHaar ⊗ₘ fibre m) := by
    rw [ordinary_fibre_disintegration hm]
    have h := ((continuous_ordinaryProjection m).measurable.prodMk measurable_id).measurePreserving m.haar
    apply ((h.comp (factor_haar hd.1 hm.1 hi)).comp S.add).congr
    · exact (hr.comp measurable_fst).prodMk (hπ.comp measurable_add)
    filter_upwards [quasiMeasurePreserving_snd.ae S.kernel_on.support,
      quasiMeasurePreserving_fst.ae S.shifts_on.support] with p hk ha
    refine Prod.ext ?_ rfl
    change ordinaryProjection m (project i (p.1+p.2)) = r p.1
    rw [factor_residue hi (d.group.add_mem (shiftGroup_le hd.1 ha) hk.1), map_add,
      show ordinaryProjection d p.2 = 0 from hk.2, add_zero]
  have hj : m.ordinaryHaar ⊗ₘ (L ∘ₖ κ) = m.ordinaryHaar ⊗ₘ fibre m := by
    ext t ht
    let F (sa : Phase × Phase) := L sa.2 (Prod.mk sa.1 ⁻¹' t)
    have hF : Measurable F :=
      (L.comap Prod.snd measurable_snd).measurable_kernel_prodMk_left
        (((measurable_fst.fst).prodMk measurable_snd) ht)
    calc
      _ = ∫⁻ s, ∫⁻ a, F (s,a) ∂κ s ∂m.ordinaryHaar := by
        rw [Measure.compProd_apply ht]
        simp only [Kernel.comp_apply' _ _ _ (measurable_prodMk_left ht), F]
      _ = ∫⁻ a, F (r a,a) ∂μ := by
        rw [← Measure.lintegral_compProd hF, hκ]
        exact lintegral_map hF (hr.prodMk measurable_id)
      _ = _ := by
        rw [← hsample.map_eq, Measure.map_apply hsample.measurable ht,
          Measure.prod_apply (hsample.measurable ht)]
        apply lintegral_congr
        intro a
        exact Measure.map_apply (hπ.comp (measurable_const_add a)) (measurable_prodMk_left ht)
  have hker : (L ∘ₖ κ) =ᵐ[m.ordinaryHaar] fibre m := by
    have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := m.ordinaryHaar ⊗ₘ fibre m)
      (L ∘ₖ κ) (by rw [fst_compProd]; exact hj.symm)
    rw [fst_compProd] at h₁
    filter_upwards [h₁, condKernel_compProd m.ordinaryHaar (fibre m)] with s hl hr
    exact hl.trans hr
  have hs : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ a ∂κ s, r a = s ∧ a ∈ shiftGroup d := by
    rw [← hrμ]
    exact ae_good_lifts hr S.shifts_on.support
  have hall : ∀ᵐ s ∂m.ordinaryHaar, ∀ a ∈ shiftGroup d, r a = s → fibre m s = L a := by
    filter_upwards [hs, hker] with s h hs'
    intro a ha he
    rw [← hs', Kernel.comp_apply]
    calc
      _ = (κ s).bind (fun _ ↦ L a) := Measure.bind_congr_right (h.mono fun b hb ↦
        cosetKernel_congr S i (shiftGroup_le hd.1 hb.2) (shiftGroup_le hd.1 ha) (hb.1.trans he.symm))
      _ = L a := by rw [Measure.bind_const, measure_univ, one_smul]
  filter_upwards [(S.residue_preserving hd.1 hm.1 hi).quasiMeasurePreserving.ae hall,
    S.shifts_on.support] with a h ha
  exact h a ha rfl

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
