import Submission.Lib.BR3CharacteristicTools.Geometry
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

open Submission.Lib.BR3CharacteristicTools

local instance planeVolumeHaar :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

/-- Offsets fixing the coordinate whose derivative is being traced. -/
def coordinateHyperplane {m : ℕ} (α : Fin m) : Submodule ℝ (Fin m → ℝ) where
  carrier := {η | η α = 0}
  zero_mem' := rfl
  add_mem' := by intro η θ hη hθ; simp_all
  smul_mem' := by intro t η hη; simp_all

@[simp] theorem mem_coordinateHyperplane {m : ℕ} (α : Fin m) (η : Fin m → ℝ) :
    η ∈ coordinateHyperplane α ↔ η α = 0 := Iff.rfl

@[simp] theorem coordinateHyperplane_apply {m : ℕ} {α : Fin m}
    (η : coordinateHyperplane α) : (η : Fin m → ℝ) α = 0 := η.property

/-- Plane parameters and fixed-coordinate offsets cover the ambient space. -/
def sliceLinearMap {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1)) :
    (coordinateHyperplane α × (ℝ × ℝ)) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (planeMap c).toLinearMap.comp (LinearMap.snd ℝ _ _) +
    (coordinateHyperplane α).subtype.comp (LinearMap.fst ℝ _ _)

@[simp] theorem sliceLinearMap_apply {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) (q : ℝ × ℝ) (η : coordinateHyperplane α) :
    sliceLinearMap c α (η, q) = planeMap c q + (η : Fin (n + 1) → ℝ) := rfl

theorem sliceLinearMap_surjective {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1)) :
    Function.Surjective (sliceLinearMap c α) := by
  intro z
  obtain ⟨q, η, hη, hdecomp⟩ := exists_plane_decomposition_fixing_coordinate c α z
  exact ⟨(⟨η, hη⟩, q), hdecomp.symm⟩

/-- An ambient almost-everywhere property holds on almost every
fixed-coordinate slice. -/
theorem ae_ae_slice_of_ae {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1))
    {s : Set (Fin (n + 1) → ℝ)}
    (h : ∀ᵐ z ∂volume, z ∈ s) :
    ∀ᵐ (η : coordinateHyperplane α) ∂(Measure.addHaar : Measure (coordinateHyperplane α)),
      ∀ᵐ q ∂volume, planeMap c q + (η : Fin (n + 1) → ℝ) ∈ s := by
  let μ : Measure (coordinateHyperplane α × (ℝ × ℝ)) :=
    (Measure.addHaar : Measure (coordinateHyperplane α)).prod volume
  have hqm : Measure.QuasiMeasurePreserving (sliceLinearMap c α) μ volume := by
    refine ⟨(sliceLinearMap c α).continuous_of_finiteDimensional.measurable, ?_⟩
    obtain ⟨a, ha, hmap⟩ := (sliceLinearMap c α).exists_map_addHaar_eq_smul_addHaar
      μ volume (sliceLinearMap_surjective c α)
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have hae : ∀ᵐ x ∂((Measure.addHaar : Measure (coordinateHyperplane α)).prod
      (volume : Measure (ℝ × ℝ))),
      sliceLinearMap c α x ∈ s := hqm.ae h
  exact Measure.ae_ae_of_ae_prod hae

/-- A conull plane-invariant set is conull on each fixed-coordinate
hyperplane as well. -/
theorem ae_hyperplane_mem_of_invariant {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) {G : Set (Fin (n + 1) → ℝ)}
    (hG : ∀ᵐ η ∂volume, η ∈ G)
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G) :
    ∀ᵐ (η : coordinateHyperplane α) ∂Measure.addHaar,
      (η : Fin (n + 1) → ℝ) ∈ G := by
  filter_upwards [ae_ae_slice_of_ae c α hG] with η hη
  obtain ⟨q, hq⟩ := hη.exists
  have h := hGi _ hq (-q)
  simpa only [map_neg, neg_add_cancel_left] using h

/-- Good strictly inward fixed-coordinate offsets still accumulate at zero
after any conull set of slice parameters is discarded. -/
theorem zero_mem_closure_good_hyperplane_offsets {n : ℕ}
    (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2)
    (α : Fin (n + 1)) {G : Set (Fin (n + 1) → ℝ)}
    (hG : ∀ᵐ η ∂volume, η ∈ G)
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G) :
    (0 : coordinateHyperplane α) ∈ closure
      {η : coordinateHyperplane α |
        (η : Fin (n + 1) → ℝ) ∈ interior (depthCone c E) ∧
          (η : Fin (n + 1) → ℝ) ∈ G} := by
  let U : Set (coordinateHyperplane α) :=
    {η | (η : Fin (n + 1) → ℝ) ∈ interior (depthCone c E)}
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have h0U : (0 : coordinateHyperplane α) ∈ closure U := by
    obtain ⟨w, hw, hwα⟩ := exists_strictOffset_fixing_coordinate c hc E hE α
    let v : coordinateHyperplane α := ⟨w, hwα⟩
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : coordinateHyperplane α)) := by
      have hcont : Continuous (fun t : ℝ => t • v) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact strictDepthCone_subset_interior c E (strictDepthCone_smul c E hw ht)
  have hd : Dense {η : coordinateHyperplane α |
      (η : Fin (n + 1) → ℝ) ∈ G} :=
    Measure.dense_of_ae (ae_hyperplane_mem_of_invariant c α hG hGi)
  simpa only [closure_closure, U, ofPred_and] using
    (closure_mono (hd.open_subset_closure_inter hU) h0U)

end Submission.Obl.br3_essential_gradient_offset_trace
