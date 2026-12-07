import Submission.BorderedDiskUniformization.GreenMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness of the Green map

The modulus identity for the Green branch and the outer harmonic-measure
estimate imply that inverse images of compact subsets of the unit disk stay a
positive distance from the bordered surface's outer boundary.
-/

open LeanEval.Geometry Set Topology Metric Filter Complex
open scoped Manifold Topology

namespace Submission.BorderedDiskUniformization

open Submission ComplexCoordinateDisk Rado

noncomputable section

/-- The interior of the bordered carrier as an open submanifold. -/
def interiorOpen
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X) : TopologicalSpace.Opens X :=
  ⟨interior K.carrier, isOpen_interior⟩

/-- The open unit disk as an open complex submanifold. -/
def unitBallOpen : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩

/-- The global Green branch, restricted to the bordered interior and
corestricted to the unit disk. -/
def greenDiskMap
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : interiorOpen K → unitBallOpen := fun x ↦ by
  refine ⟨D.map x, ?_⟩
  change D.map x ∈ Metric.ball (0 : ℂ) 1
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hxa : (x : X) = a
  · rw [hxa, D.map_zero, norm_zero]
    exact zero_lt_one
  · rw [D.isGreenBranch.norm_eq x.property, greenRadius, if_neg hxa,
      Real.exp_lt_one_iff, neg_lt_zero]
    exact D.green_pos x ⟨x.property, by simpa only [mem_singleton_iff] using hxa⟩

@[simp] theorem greenDiskMap_coe
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) (x : interiorOpen K) :
    ((greenDiskMap D x : unitBallOpen) : ℂ) = D.map x := rfl

/-- The Green map restricted to the bordered interior is continuous. -/
theorem continuous_greenDiskMap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : Continuous (greenDiskMap D) := by
  apply Continuous.subtype_mk
  exact D.isGreenBranch.holomorphicOn.continuousOn.domRestrict

/-- The Green map is proper on the bordered interior. -/
theorem isProperMap_greenDiskMap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {K : AmbientC1CompactSurface X} {a : X}
    (D : GreenMapData K a) : IsProperMap (greenDiskMap D) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_greenDiskMap D, ?_⟩
  intro C hC
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  obtain ⟨z, hzC, hzmax⟩ := hC.exists_isMaxOn hCne
    (continuous_norm.comp continuous_subtype_val).continuousOn
  let r : ℝ := ‖(z : ℂ)‖
  let R : ℝ := (r + 1) / 2
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    have hzball : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := z.property
    simpa only [r, Metric.mem_ball, dist_zero_right] using hzball
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrR : r ≤ R := by dsimp [R]; linarith
  have hnormR : ∀ w ∈ C, ‖(w : ℂ)‖ ≤ R := by
    intro w hw
    exact (hzmax hw).trans hrR
  let δ : ℝ := -Real.log R / D.outerConstant
  have hδ : 0 < δ := div_pos (neg_pos.mpr (Real.log_neg hR0 hR1))
    D.outerConstant_pos
  let s : Set X := coordinateAnnulus K (halfCoordinateDisk D.disk)
  let Q : Set X := closure s ∩ D.harmonicMeasure ⁻¹' Ici δ
  let P : Set X := D.disk.carrier ∪ Q
  have hQclosed : IsClosed Q := by
    dsimp [Q, s]
    exact D.harmonicMeasure_continuous.preimage_isClosed_of_isClosed
      isClosed_closure isClosed_Ici
  have hQcompact : IsCompact Q := by
    exact (isCompact_closure_coordinateAnnulus K (halfCoordinateDisk D.disk)).of_isClosed_subset
      hQclosed inter_subset_left
  have hPcompact : IsCompact P := D.disk.isCompact_carrier.union hQcompact
  have hPsub : P ⊆ interior K.carrier := by
    intro x hx
    rcases hx with hxD | hxQ
    · exact D.disk_subset hxD
    · have hxK : x ∈ K.carrier :=
        closure_coordinateAnnulus_subset_carrier K (halfCoordinateDisk D.disk) hxQ.1
      rw [mem_interior_iff_notMem_frontier hxK]
      intro hxfront
      have hvzero := D.harmonicMeasure_frontier x hxfront
      have hδle : δ ≤ D.harmonicMeasure x := hxQ.2
      rw [hvzero] at hδle
      exact (not_lt_of_ge hδle) hδ
  have hpre_sub : ∀ x : interiorOpen K, greenDiskMap D x ∈ C → (x : X) ∈ P := by
    intro x hxC
    by_cases hxD : (x : X) ∈ D.disk.carrier
    · exact Or.inl hxD
    · right
      have hxa : (x : X) ≠ a := by
        intro hxa
        apply hxD
        have hxcenter : (x : X) = D.disk.center := hxa.trans D.disk_center.symm
        exact hxcenter ▸
          D.disk.openCarrier_subset_carrier D.disk.center_mem_openCarrier
      have hxs : (x : X) ∈ s := by
        refine ⟨x.property, ?_⟩
        intro hxhalf
        exact hxD (interior_subset (halfCoordinateDisk_carrier_subset_interior D.disk hxhalf))
      refine ⟨subset_closure hxs, ?_⟩
      change δ ≤ D.harmonicMeasure x
      have hnorm : ‖D.map x‖ ≤ R := hnormR (greenDiskMap D x) hxC
      have hexp : Real.exp (-D.green x) ≤ R := by
        have hnormEq : ‖D.map x‖ = Real.exp (-D.green x) :=
          D.isGreenBranch.norm_eq x.property |>.trans (by
            rw [greenRadius, if_neg hxa])
        exact hnormEq.symm.trans_le hnorm
      have hgreenLower : -Real.log R ≤ D.green x := by
        have := (Real.le_log_iff_exp_le hR0).2 hexp
        linarith
      have houter := D.green_outer x
        ⟨x.property, by simpa only [mem_singleton_iff] using hxa⟩
        (fun hxopen ↦ hxD (D.disk.openCarrier_subset_carrier hxopen))
      apply (div_le_iff₀ D.outerConstant_pos).2
      simpa only [δ, mul_comm] using hgreenLower.trans houter
  let Cval : Set ℂ := ((↑) : unitBallOpen → ℂ) '' C
  have hCvalCompact : IsCompact Cval := hC.image continuous_subtype_val
  have hAclosed : IsClosed (P ∩ D.map ⁻¹' Cval) :=
    (D.isGreenBranch.holomorphicOn.continuousOn.mono hPsub).preimage_isClosed_of_isClosed
      hPcompact.isClosed hCvalCompact.isClosed
  have hAcompact : IsCompact (P ∩ D.map ⁻¹' Cval) :=
    hPcompact.of_isClosed_subset hAclosed inter_subset_left
  rw [Subtype.isCompact_iff]
  convert hAcompact using 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hpre_sub u hu, ?_⟩
    exact ⟨greenDiskMap D u, hu, rfl⟩
  · rintro ⟨hxP, w, hwC, hw⟩
    have hxU : x ∈ interior K.carrier := hPsub hxP
    let u : interiorOpen K := ⟨x, hxU⟩
    have hwu : w = greenDiskMap D u := by
      apply Subtype.ext
      exact hw
    refine ⟨u, ?_, rfl⟩
    change greenDiskMap D u ∈ C
    simpa only [hwu] using hwC

end

end Submission.BorderedDiskUniformization
