import Submission.Lib.BR3CharacteristicTools.Geometry
import Submission.Lib.BR3CharacteristicTools.RectangleSigns
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal

namespace Submission.Obl.br3_essential_gradient_offset_trace

open Submission.Lib.BR3CharacteristicTools

/-- Plane lineality also preserves the interior of the cone. -/
@[simp] theorem planeMap_add_mem_interior_depthCone_iff {n : ℕ}
    (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (q : ℝ × ℝ) (η : Fin (n + 1) → ℝ) :
    planeMap c q + η ∈ interior (depthCone c E) ↔ η ∈ interior (depthCone c E) := by
  have hpre : (Homeomorph.addLeft (planeMap c q)) ⁻¹' depthCone c E = depthCone c E := by
    ext z
    exact planeMap_add_mem_depthCone_iff c E q z
  have hi := (Homeomorph.addLeft (planeMap c q)).preimage_interior (depthCone c E)
  rw [hpre] at hi
  exact Set.ext_iff.mp hi η

/-- Cone faces can be discarded in an essential trace assertion. -/
theorem depthCone_ae_interior {n : ℕ} (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) :
    ∀ᵐ η ∂volume, η ∈ depthCone c E → η ∈ interior (depthCone c E) := by
  filter_upwards [interior_ae_eq_of_null_frontier
    ((convex_depthCone c E).addHaar_frontier volume)] with η hη hC
  exact hη.mpr hC

/-- The small plane translation which removes an offset's own coordinate. -/
def coordinateShift {n : ℕ} (α : Fin (n + 1)) (η : Fin (n + 1) → ℝ) : ℝ × ℝ :=
  if α = Fin.last n then (0, η α) else (η α, 0)

theorem continuous_coordinateShift {n : ℕ} (α : Fin (n + 1)) :
    Continuous (coordinateShift α) := by
  unfold coordinateShift
  split_ifs <;> fun_prop

@[simp] theorem coordinateShift_zero {n : ℕ} (α : Fin (n + 1)) :
    coordinateShift α (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [coordinateShift]

theorem norm_coordinateShift_le {n : ℕ} (α : Fin (n + 1))
    (η : Fin (n + 1) → ℝ) : ‖coordinateShift α η‖ ≤ ‖η‖ := by
  unfold coordinateShift
  split_ifs <;> simpa [Prod.norm_def] using norm_le_pi_norm η α

@[simp] theorem planeMap_coordinateShift_apply {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) (η : Fin (n + 1) → ℝ) :
    planeMap c (coordinateShift α η) α = η α := by
  refine Fin.lastCases ?_ (fun j => ?_) α
  · simp [coordinateShift]
  · simp [coordinateShift, Fin.castSucc_ne_last]

/-- An offset projected onto its fixed-coordinate hyperplane. -/
def removeCoordinate {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1))
    (η : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  η - planeMap c (coordinateShift α η)

@[simp] theorem removeCoordinate_apply {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) (η : Fin (n + 1) → ℝ) : removeCoordinate c α η α = 0 := by
  simp [removeCoordinate]

theorem continuous_removeCoordinate {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1)) :
    Continuous (removeCoordinate c α) :=
  continuous_id.sub ((planeMap c).continuous.comp (continuous_coordinateShift α))

@[simp] theorem removeCoordinate_zero {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1)) :
    removeCoordinate c α (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [removeCoordinate]

theorem norm_removeCoordinate_le {n : ℕ} (c : Fin n → ℝ) (α : Fin (n + 1))
    (η : Fin (n + 1) → ℝ) :
    ‖removeCoordinate c α η‖ ≤ (1 + ‖planeMap c‖) * ‖η‖ := by
  calc
    _ ≤ ‖η‖ + ‖planeMap c (coordinateShift α η)‖ := norm_sub_le _ _
    _ ≤ ‖η‖ + ‖planeMap c‖ * ‖η‖ := by
      gcongr
      exact ((planeMap c).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_coordinateShift_le α η) (norm_nonneg _))
    _ = _ := by ring

@[simp] theorem removeCoordinate_mem_interior_iff {n : ℕ} (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (α : Fin (n + 1)) (η : Fin (n + 1) → ℝ) :
    removeCoordinate c α η ∈ interior (depthCone c E) ↔ η ∈ interior (depthCone c E) := by
  simpa only [removeCoordinate, map_neg, sub_eq_add_neg, add_comm] using
    planeMap_add_mem_interior_depthCone_iff c E (-coordinateShift α η) η

theorem removeCoordinate_mem_of_invariant {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) {G : Set (Fin (n + 1) → ℝ)}
    (hGi : ∀ η ∈ G, ∀ τ : ℝ × ℝ, planeMap c τ + η ∈ G)
    {η : Fin (n + 1) → ℝ} (hη : η ∈ G) : removeCoordinate c α η ∈ G := by
  simpa only [removeCoordinate, map_neg, sub_eq_add_neg, add_comm] using
    hGi η hη (-coordinateShift α η)

theorem planeMap_add_removeCoordinate {n : ℕ} (c : Fin n → ℝ)
    (α : Fin (n + 1)) (q : ℝ × ℝ) (η : Fin (n + 1) → ℝ) :
    planeMap c (q + coordinateShift α η) + removeCoordinate c α η = planeMap c q + η := by
  simp only [map_add, removeCoordinate]
  abel

/-- A compact patch stays inside the label strip under all sufficiently
small ambient offsets. -/
theorem exists_label_radius {n : ℕ} {Q : Set (ℝ × ℝ)}
    (hQ : IsCompact Q) (hQW : Q ⊆ planeStrip) :
    ∃ r : ℝ, 0 < r ∧ ∀ (η : Fin (n + 1) → ℝ), ‖η‖ < r →
      ∀ q ∈ Q, q.2 + η (Fin.last n) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr, hthick⟩ := hQ.exists_thickening_subset_open isOpen_planeStrip hQW
  refine ⟨r, hr, ?_⟩
  intro η hη q hq
  have hnorm : ‖((0 : ℝ), η (Fin.last n))‖ < r := by
    have h := (norm_le_pi_norm η (Fin.last n)).trans_lt hη
    simpa [Prod.norm_def] using h
  have hmem : q + (0, η (Fin.last n)) ∈ thickening r Q := by
    apply mem_thickening_iff.mpr
    refine ⟨q, hq, ?_⟩
    simpa [dist_eq_norm] using hnorm
  simpa [planeStrip] using hthick hmem

/-- Interior cone offsets and the label clearance put every point of the
translated compact patch in the interior of the profile domain. -/
theorem planeMap_add_mem_interior_depthDomain {n : ℕ}
    (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    {q : ℝ × ℝ} {η : Fin (n + 1) → ℝ}
    (hη : η ∈ interior (depthCone c E))
    (hlabel : q.2 + η (Fin.last n) ∈ Ioo (0 : ℝ) 1) :
    planeMap c q + η ∈ interior (depthDomain c E) := by
  change planeMap c q + η ∈ interior
    (depthCone c E ∩ {z | z (Fin.last n) ∈ Ioo (0 : ℝ) 1})
  have hopen : IsOpen {z : Fin (n + 1) → ℝ | z (Fin.last n) ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_apply (Fin.last n))
  rw [interior_inter, hopen.interior_eq]
  exact ⟨(planeMap_add_mem_interior_depthCone_iff c E q η).mpr hη, by simpa using hlabel⟩

/-- The increment bounds give pointwise capacity bounds on every
sufficiently small interior-offset slice of a compact strip patch. -/
theorem exists_local_capacity_radius {n : ℕ}
    (c : Fin n → ℝ) (E : Finset (Fin n × Fin n))
    (d : Fin (n + 1) → ℝ) (hd : ∀ α, 0 ≤ d α)
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (hinc : ∀ z α t, z ∈ depthDomain c E → 0 ≤ t →
      z + t • Pi.single α 1 ∈ depthDomain c E →
      0 ≤ f (z + t • Pi.single α 1) - f z ∧
        f (z + t • Pi.single α 1) - f z ≤ d α * t)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ planeStrip) :
    ∃ r : ℝ, 0 < r ∧ ∀ η ∈ interior (depthCone c E), ‖η‖ < r →
      ∀ q ∈ Q, ∀ α : Fin (n + 1),
        0 ≤ fderiv ℝ f (planeMap c q + η) (Pi.single α 1) ∧
          fderiv ℝ f (planeMap c q + η) (Pi.single α 1) ≤ d α := by
  obtain ⟨r, hr, hlabel⟩ := exists_label_radius (n := n) hQ hQW
  refine ⟨r, hr, ?_⟩
  intro η hη hsmall q hq α
  have hDom := planeMap_add_mem_interior_depthDomain c E hη (hlabel η hsmall q hq)
  by_cases hdiff : DifferentiableAt ℝ f (planeMap c q + η)
  · exact coordinateDerivative_bounds hinc hDom hdiff α
  · simp [fderiv_zero_of_not_differentiableAt hdiff, hd α]

/-- An open strip admits one countable compact exhaustion covering every
compact patch. -/
theorem exists_strip_compact_exhaustion :
    ∃ Q : ℕ → Set (ℝ × ℝ), (∀ k, IsCompact (Q k)) ∧
      (∀ k, Q k ⊆ planeStrip) ∧ (∀ q ∈ planeStrip, ∃ k, q ∈ Q k) ∧
      ∀ T : Set (ℝ × ℝ), IsCompact T → T ⊆ planeStrip → ∃ k, T ⊆ Q k := by
  letI : LocallyCompactSpace planeStrip := isOpen_planeStrip.locallyCompactSpace
  let κ : CompactExhaustion planeStrip := CompactExhaustion.choice planeStrip
  let Q : ℕ → Set (ℝ × ℝ) := fun k => Subtype.val '' κ k
  refine ⟨Q, fun k => (κ.isCompact k).image continuous_subtype_val,
    ?_, ?_, ?_⟩
  · intro k q hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact x.property
  · intro q hq
    obtain ⟨k, hk⟩ := κ.exists_mem (⟨q, hq⟩ : planeStrip)
    exact ⟨k, ⟨⟨q, hq⟩, hk, rfl⟩⟩
  · intro T hT hTW
    have hTsub : IsCompact (Subtype.val ⁻¹' T : Set planeStrip) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hTW]
      exact hT
    obtain ⟨k, hk⟩ := κ.exists_superset_of_isCompact hTsub
    refine ⟨k, ?_⟩
    intro q hq
    exact ⟨⟨q, hTW hq⟩, hk hq, rfl⟩

end Submission.Obl.br3_essential_gradient_offset_trace
