import Submission.Obl.E197__exists_flow_detecting_residue_arcs
import Submission.Lib.LayerHalfArcs
import Submission.Lib.PhaseFibreGeometry
import Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres.OrientedArcs

namespace Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Function Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs Submission.Lib.PhaseFlows
open Submission.Lib.ResidueArcs Submission.Lib.PhaseFibreGeometry Submission.Lib.RankInheritance
open Submission.Obl.E197__exists_flow_detecting_residue_arcs
open scoped ENNReal
noncomputable section

private theorem measurable_graph (m : Model) :
    Measurable (fun p : Phase ↦ (project m.ordinaryCoordinate p, p)) :=
  (measurable_project _).prodMk measurable_id

/-- Disintegration over the ordinary projection preserves generic full-phase
properties, including ones with nonmeasurable presentations. -/
theorem ae_fibre_of_ae {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) {P : Phase → Prop}
    (h : ∀ᵐ p ∂m.haar, P p) : ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ p ∂fibreLaw m s, P p := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  apply Measure.ae_ae_of_ae_compProd (κ := fibre m) (p := fun z : Phase × Phase ↦ P z.2)
  rw [ordinary_fibre_disintegration hm]
  apply ae_of_ae_map measurable_snd.aemeasurable
  rw [Measure.map_map measurable_snd (measurable_graph m)]
  change ∀ᵐ p ∂m.haar.map id, P p
  rwa [Measure.map_id]

theorem ae_fibre_support {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ p ∂fibreLaw m s, p ∈ m.group ∧ project m.ordinaryCoordinate p = s := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  have hms : MeasurableSet {z : Phase × Phase | z.2 ∈ m.group ∧ project m.ordinaryCoordinate z.2 = z.1} :=
    (measurable_snd hm.1.2.2.1.measurableSet).inter
      (measurableSet_eq_fun ((measurable_project _).comp measurable_snd) measurable_fst)
  apply (Measure.ae_compProd_iff (κ := fibre m) hms).mp
  rw [ordinary_fibre_disintegration hm, ae_map_iff (measurable_graph m).aemeasurable hms]
  exact hm.1.2.2.2.2.2.1.mono fun _ hp ↦ ⟨hp,rfl⟩

/-- The density of a restriction pushed to residues is its conditional fibre mass. -/
theorem rnDeriv_project_restrict {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    {J : Set Phase} (hJ : MeasurableSet J) :
    (Measure.map (project m.ordinaryCoordinate) (m.haar.restrict J)).rnDeriv m.ordinaryHaar
      =ᵐ[m.ordinaryHaar] fun s ↦ fibreLaw m s J := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  have hρ : Measurable (fun s ↦ fibre m s J) := (fibre m).measurable_coe hJ
  have he : m.ordinaryHaar.withDensity (fun s ↦ fibre m s J) =
      Measure.map (project m.ordinaryCoordinate) (m.haar.restrict J) := by
    ext A hA
    rw [withDensity_apply _ hA, ← Measure.compProd_apply_prod hA hJ,
      ordinary_fibre_disintegration hm, Measure.map_apply (measurable_graph m) (hA.prod hJ),
      Measure.map_apply (measurable_project _) hA, Measure.restrict_apply ((measurable_project _) hA)]
    rfl
  rw [← he]
  exact m.ordinaryHaar.rnDeriv_withDensity hρ

/-- Choose coordinate velocities for the dense line in the ordinary kernel. -/
theorem exists_kernel_slopes {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∃ v : ℕ → ℝ, closure (range (slopeFlow v)) = (ordinaryKernel m : Set Phase) := by
  let K := ordinaryKernel m
  have hclosed := isClosed_ordinaryKernel hm.1
  obtain ⟨g, hg, hd⟩ := exists_dense_flow hm.1
  let : PreconnectedSpace K := hd.preconnectedSpace hg
  obtain ⟨v, hv⟩ := exists_slopes_for_subgroup K
  have hz {γ : Character} (h : velocity v γ = 0) : ∀ p : K, characterValue γ p = 0 := by
    let f (p : K) := characterValue γ p
    have hc : (range f).Countable := (countable_range (fun q : ℚ ↦ ((q : ℝ) : Angle))).mono
      (range_subset_iff.mpr (fun p ↦ (hv γ).mp h p p.2))
    have hp := isPreconnected_range ((continuous_characterValue γ).comp (continuous_subtype_val : Continuous ((↑) : K → Phase)))
    intro p
    have hconst := hc.isTotallyDisconnected _ (Subset.rfl) hp (mem_range_self p) (mem_range_self (0 : K))
    exact hconst.trans (map_zero (evalChar γ))
  refine ⟨v, le_antisymm (closure_minimal ?_ hclosed) ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine mem_of_annihilator K hclosed _ (fun γ hγ ↦ ?_)
    have hzero := (hv γ).mpr fun p hp ↦ ⟨0, by simp [hγ p hp]⟩
    rw [characterValue_slopeFlow, hzero, mul_zero, AddCircle.coe_zero]
  · intro p hp
    let L := (slopeFlow v).range.topologicalClosure
    apply mem_of_annihilator L (AddSubgroup.isClosed_topologicalClosure _) p
    intro γ hγ
    apply hz _ ⟨p,hp⟩
    by_contra h
    let t := (1/2)/velocity v γ
    have hh := hγ (slopeFlow v t) (subset_closure (mem_range_self t) : slopeFlow v t ∈ closure (range (slopeFlow v)))
    rw [characterValue_slopeFlow, show t*γ.sum _ = 1/2 from div_mul_cancel₀ _ h] at hh
    have h₀ : (0 : ℝ) ∈ Ico 0 (0+1) := by constructor <;> norm_num
    have h₁ : (1/2 : ℝ) ∈ Ico 0 (0+1) := by constructor <;> norm_num
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₀).mp hh
    norm_num at this

theorem ordinaryKernel_eq_component {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    (ordinaryKernel m : Set Phase) = connectedComponentIn (m.group : Set Phase) 0 := by
  rw [connectedComponentIn_eq_image m.group.zero_mem]
  ext z
  exact ⟨fun h ↦ ⟨⟨z,h.1⟩, mem_component_of_mem_ordinaryKernel hm.1 ⟨z,h⟩, rfl⟩,
    fun ⟨p,hp,he⟩ ↦ he ▸ mem_ordinaryKernel_of_mem_component hm.1 hp⟩

/-- Translation inside an ordinary fibre commutes with the graph of the projection.
Uniqueness of disintegration then gives invariance for almost every residue. -/
theorem ae_preserving_kernel_translation {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    {a : Phase} (ha : a ∈ ordinaryKernel m) :
    ∀ᵐ s ∂m.ordinaryHaar, MeasurePreserving (fun p ↦ p+a) (fibreLaw m s) (fibreLaw m s) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : IsMarkovKernel (fibre m) := fibre_markov m
  let F := fun p : Phase ↦ p+a
  let g := fun p : Phase ↦ (project m.ordinaryCoordinate p, p)
  have hF : Measurable F := measurable_add_const _
  have hmap : m.haar.map F = m.haar := by
    simpa only [F, add_comm a] using hm.1.2.2.2.2.2.2.1 a ha.1
  have hcomm : Prod.map id F ∘ g = g ∘ F := by
    funext p
    apply Prod.ext
    · change ordinaryProjection m p = ordinaryProjection m (p+a)
      rw [map_add, show ordinaryProjection m a = 0 from ha.2, add_zero]
    · rfl
  have hpair : Measurable (Prod.map (id : Phase → Phase) F) := measurable_id.prodMap hF
  let : IsMarkovKernel ((fibre m).map F) := Kernel.IsMarkovKernel.map _ hF
  have he : m.ordinaryHaar ⊗ₘ ((fibre m).map F) = m.ordinaryHaar ⊗ₘ fibre m := by
    rw [Measure.compProd_map hF, ordinary_fibre_disintegration hm]
    change (m.haar.map g).map (Prod.map id F) = m.haar.map g
    rw [Measure.map_map hpair (measurable_graph m), hcomm,
      ← Measure.map_map (measurable_graph m) hF, hmap]
  have h := condKernel_compProd m.ordinaryHaar ((fibre m).map F)
  simp only [he] at h
  filter_upwards [h.symm.trans (condKernel_compProd m.ordinaryHaar (fibre m))] with s hs
  exact ⟨hF, (Kernel.map_apply _ hF _).symm.trans hs⟩

/-- The exceptional set of residues is uniform in the translation inside the kernel. -/
theorem ae_preserving_all_kernel {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    {v : ℕ → ℝ} (hv : closure (range (slopeFlow v)) = (ordinaryKernel m : Set Phase)) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ a ∈ ordinaryKernel m,
      MeasurePreserving (fun p ↦ p+a) (fibreLaw m s) (fibreLaw m s) := by
  have hmem (t : ℝ) : slopeFlow v t ∈ ordinaryKernel m := by
    change slopeFlow v t ∈ (ordinaryKernel m : Set Phase)
    rw [← hv]
    exact subset_closure (mem_range_self t)
  have hrat := ae_all_iff.mpr (fun q : ℚ ↦ ae_preserving_kernel_translation hm (hmem q))
  filter_upwards [hrat] with s hs
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  have ht := preserving_flow_of_rat (fibreLaw m s) (slopeFlow v) (continuous_slopeFlow v) hs
  intro a ha
  apply preserving_of_annihilators (slopeFlow v).range
  · rintro _ ⟨t,rfl⟩
    simpa only [add_comm (slopeFlow v t)] using (ht t).map_eq
  · intro γ hγ
    apply closure_minimal (t := {z | characterValue γ z = 0}) (s := range (slopeFlow v))
      hγ (isClosed_eq (continuous_characterValue _) continuous_const)
    rwa [hv]

/-- Model-level inputs to the measurable oriented arc selection, uniform in the layer. -/
theorem exists_model_arc_flow {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    ∃ v : ℕ → ℝ, closure (range (slopeFlow v)) = connectedComponentIn (m.group : Set Phase) 0 ∧
    ∀ᵐ s ∂m.ordinaryHaar,
      (∃ b : Phase, ∀ᵐ p ∂fibreLaw m s, p-b ∈ closure (range (slopeFlow v))) ∧
      ∀ t, MeasurePreserving (fun p ↦ p+slopeFlow v t) (fibreLaw m s) (fibreLaw m s) := by
  obtain ⟨v,hv⟩ := exists_kernel_slopes hm
  refine ⟨v, hv.trans (ordinaryKernel_eq_component hm), ?_⟩
  filter_upwards [ae_fibre_support hm, ae_preserving_all_kernel hm hv] with s hs hinv
  let : IsProbabilityMeasure (fibreLaw m s) := by delta fibreLaw; infer_instance
  obtain ⟨b, hb, hb'⟩ := hs.exists
  refine ⟨⟨b, ?_⟩, fun t ↦ hinv _ ?_⟩
  · filter_upwards [hs] with p hp
    rw [hv]
    refine ⟨m.group.sub_mem hp.1 hb, ?_⟩
    change ordinaryProjection m (p-b) = 0
    rw [map_sub, show ordinaryProjection m p = s from hp.2,
      show ordinaryProjection m b = s from hb', sub_self]
  · change slopeFlow v t ∈ (ordinaryKernel m : Set Phase)
    rw [← hv]
    exact subset_closure (mem_range_self t)

/-- Select the widths and their ambient representatives on each residue admitting
half-arcs almost everywhere. The same dense line works for every such residue. -/
theorem exists_model_oriented_arcs {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) (μ : Measure ℝ) :
    ∃ v : ℕ → ℝ, closure (range (slopeFlow v)) = connectedComponentIn (m.group : Set Phase) 0 ∧
      ∀ᵐ s ∂m.ordinaryHaar,
        (∀ᵐ x ∂μ, ∃ γ a, NontrivialOnConnected m γ ∧ ArcAt m s x γ a) →
        ∃ (width : ℝ → ℝ) (cut : ℝ → Angle) (rep : ℝ → Character),
          Measurable width ∧ Measurable cut ∧ (range width).Countable ∧ ∀ᵐ x ∂μ,
            0 < width x ∧ velocity v (rep (width x)) = (2*width x)⁻¹ ∧
            NontrivialOnConnected m (rep (width x)) ∧ ArcAt m s x (rep (width x)) (cut x) := by
  obtain ⟨v,hdense,hs⟩ := exists_model_arc_flow hm
  refine ⟨v, hdense, ?_⟩
  filter_upwards [hs] with s h
  obtain ⟨⟨b,hb⟩,hinv⟩ := h
  exact exists_measurable_oriented_arcs hdense hb hinv

end
end Submission.Obl.E197__tile_reflections_at_jointly_stable_fibres
