import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Projection
import Submission.Obl.E197__affine_complement_of_mixed_layer_ranks.Comparison

namespace Submission.Obl.E197__affine_complement_of_mixed_layer_ranks

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry
open scoped ENNReal

theorem SplitHaar.complement_on_layer {d m : Model} (S : SplitHaar d) {i : ℕ → ℕ}
    {P Q : Law} {c : Bool} {a s : Phase} {x : ℝ}
    (hf : fibre m s = S.kernel.map (fun z ↦ project i (a+z)))
    (h₁ : IsHalfArc (fibre m s) (fun z ↦ sectionWeight m P (!c) (x,z)))
    (h₂ : IsHalfArc (fibre m s) (fun z ↦ sectionWeight m P (!c) (2*x,z)))
    (hn : ∀ᵐ z ∂S.kernel,
      ¬ (weight d.law d.haar c (x,a+z) = 1 ∧ weight d.law d.haar c (2*x,a+(z+z)) = 1))
    (hp : ∀ᵐ z ∂S.kernel, sectionWeight m P (!c) (x,project i (a+z)) = 0 →
      weight d.law d.haar c (x,a+z) = 1)
    (hp₂ : ∀ᵐ z ∂S.kernel, sectionWeight m P (!c) (2*x,project i (a+(z+z))) = 0 →
      weight d.law d.haar c (2*x,a+(z+z)) = 1)
    (hc : ∀ᵐ z ∂S.kernel, sectionWeight m Q (!c) (x,project i (a+z)) =
      sectionWeight m P (!c) (2*x,project i (a+z))) :
    ∃ b : Phase, MeasurePreserving (fun z ↦ z+z+b) (fibre m s) (fibre m s) ∧
      (fun z ↦ z+z+b) ⁻¹' region m Q (!c) x =ᵐ[fibre m s] (region m P (!c) x)ᶜ := by
  let F (z : Phase) := project i (a+z)
  let T (z : Phase) := z+z+(-project i a)
  let fibreLaw := fibre m s
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let : IsProbabilityMeasure fibreLaw := inferInstanceAs (IsProbabilityMeasure (fibre m s))
  have hF : MeasurePreserving F S.kernel fibreLaw :=
    ⟨(continuous_projection i).measurable.comp (measurable_const_add a),hf.symm⟩
  have hmT : Measurable T := (measurable_id.add measurable_id).add_const _
  have comm (z : Phase) : T (F z) = F (z+z) := by
    change projection i (a+z) + projection i (a+z) + -projection i a = projection i (a+(z+z))
    simp only [map_add]
    abel
  have hT : MeasurePreserving T fibreLaw fibreLaw := by
    refine ⟨hmT, ?_⟩
    calc
      _ = S.kernel.map (T ∘ F) := by rw [← Measure.map_map hmT hF.measurable, hF.map_eq]
      _ = S.kernel.map (F ∘ (fun z ↦ z+z)) := congrArg (fun g ↦ S.kernel.map g) (funext comm)
      _ = _ := (hF.comp S.double).map_eq
  let E := region m P (!c) x
  let E₂ := region m P (!c) (2*x)
  let Y := region m Q (!c) x
  have hmE : MeasurableSet E := region_measurable _ _ _ _
  have hm₂ : MeasurableSet E₂ := region_measurable _ _ _ _
  have hmY : MeasurableSet Y := region_measurable _ _ _ _
  have hQ : Y =ᵐ[fibreLaw] E₂ := by
    change ∀ᵐ z ∂fibreLaw, z ∈ Y ↔ z ∈ E₂
    rw [← hF.map_eq]
    apply (ae_map_iff (p := fun z ↦ z ∈ Y ↔ z ∈ E₂) hF.measurable.aemeasurable (hmY.iff hm₂)).mpr
    exact hc.mono fun z hz ↦ (congrArg (fun t : ℝ ↦ 1/2 < t) hz).to_iff
  obtain ⟨mass, zero⟩ := halfArc_region h₁
  obtain ⟨mass₂, zero₂⟩ := halfArc_region h₂
  have hsub : Eᶜ ≤ᵐ[fibreLaw] T ⁻¹' E₂ := by
    change ∀ᵐ z ∂fibreLaw, z ∈ Eᶜ → T z ∈ E₂
    rw [← hF.map_eq]
    apply (ae_map_iff (p := fun z ↦ z ∈ Eᶜ → T z ∈ E₂) hF.measurable.aemeasurable
      (hmE.compl.imp (hmT hm₂))).mpr
    filter_upwards [hF.quasiMeasurePreserving.ae zero,
      (hF.comp S.double).quasiMeasurePreserving.ae zero₂, hn, hp, hp₂]
      with z hz hz₂ hbad hp hp₂
    rw [comm]
    intro hzero
    by_contra hzero₂
    exact hbad ⟨hp (hz hzero), hp₂ (hz₂ hzero₂)⟩
  have heq : Eᶜ =ᵐ[fibreLaw] T ⁻¹' E₂ := by
    apply ae_eq_of_ae_subset_of_measure_ge hsub _ hmE.compl.nullMeasurableSet (measure_ne_top _ _)
    change fibreLaw E = 1/2 at mass
    change fibreLaw E₂ = 1/2 at mass₂
    rw [hT.measure_preimage hm₂.nullMeasurableSet, measure_compl hmE (measure_ne_top _ _),
      mass, mass₂, measure_univ]
    norm_num
  refine ⟨-project i a, hT, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hQ, heq] with z hq hz
  exact hq.trans hz.symm

theorem affine_complement (e : Bool → ℕ → ℕ) (d m : Model) (i : ℕ → ℕ) (P Q : Law)
    (he : AvoidingPartition e) (hd : d.Full e) (hm : m.Full e) (hi : IsFactor d m i)
    (heq : projectLaw i d.law = P) (c : Bool) (A : Set Phase) (hA : MeasurableSet A)
    (hmix : MixedAt m P c A) (hbal : BalancedArcs m P (!c))
    (hcov : ∀ᵐ u ∂axis.prod m.haar, weight Q m.haar (!c) u = weight P m.haar (!c) (2*u.1,u.2)) :
    ∀ᵐ s ∂m.ordinaryHaar.restrict A, ∀ᵐ x ∂axis, ∃ b : Phase,
      MeasurePreserving (fun z ↦ z+z+b) (fibre m s) (fibre m s) ∧
        (fun z ↦ z+z+b) ⁻¹' region m Q (!c) x =ᵐ[fibre m s] (region m P (!c) x)ᶜ := by
  subst P
  let P := projectLaw i d.law
  let S := splitHaar hd.1
  let r := ordinaryProjection d
  let := S.shifts_on.prob
  let := S.kernel_on.prob
  let : IsProbabilityMeasure axis := isProbabilityMeasure_expMeasure one_pos
  let := (model_haar hd.1).prob
  let := (model_haar hm.1).prob
  have hr := S.residue_preserving hd.1 hm.1 hi
  have hg : ∀ᵐ s ∂m.ordinaryHaar, s ∈ A → s ∈ commonDomain d c ∧
      ∀ᵐ x ∂axis, IsHalfArc (fibre m s) (fun p ↦ sectionWeight m P (!c) (x,p)) := by
    filter_upwards [(ae_restrict_iff' hA).mp hmix, hbal] with s hs hb hmem
    obtain ⟨hcommon,hx⟩ := hs hmem
    refine ⟨?_, (hx.and hb).mono fun _ h ↦ h.2 h.1⟩
    change s ∈ common (projectLaw m.ordinaryCoordinate (projectLaw i d.law)) m.ordinaryHaar c (Ioi 0) at hcommon
    rwa [ordinaryLaw_factor hd.1 hi, ← same_ordinary_haar hd.1 hm.1 hi] at hcommon
  have hπ := (MeasurePreserving.id axis).prod (factor_haar hd.1 hm.1 hi)
  have hnext := S.at_lifts (hπ.quasiMeasurePreserving.ae (section_eq_doubled hcov))
  have hgood : ∀ᵐ a ∂S.shifts, r a ∈ A → ∀ᵐ x ∂axis, ∃ b : Phase,
      MeasurePreserving (fun z ↦ z+z+b) (fibre m (r a)) (fibre m (r a)) ∧
        (fun z ↦ z+z+b) ⁻¹' region m Q (!c) x =ᵐ[fibre m (r a)] (region m P (!c) x)ᶜ := by
    filter_upwards [hr.quasiMeasurePreserving.ae hg, S.fibre_eq hd hm hi,
      S.no_overlap he hd c, S.at_lifts (unit_of_projected_zero hd.1 hm.1 hi c), hnext]
      with a hg hf hn hz hq ha
    obtain ⟨hD,harcs⟩ := hg ha
    filter_upwards [harcs, double_axis.ae harcs, hn, hz, double_axis.ae hz, hq]
      with x hx hx₂ hn hz hz₂ hq
    exact S.complement_on_layer hf hx hx₂ (hn.mono fun _ h ↦ h hD) hz
      (S.double.quasiMeasurePreserving.ae hz₂) hq
  have hlift := ae_good_lifts (continuous_ordinaryProjection d).measurable hgood
  rw [hr.map_eq] at hlift
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [hlift] with s hs ha
  obtain ⟨a, heq, h⟩ := hs.exists
  exact heq ▸ h (heq.symm ▸ ha)

end Submission.Obl.E197__affine_complement_of_mixed_layer_ranks
