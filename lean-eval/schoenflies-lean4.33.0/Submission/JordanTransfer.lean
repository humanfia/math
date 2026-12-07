import Submission.PolygonalJordan

namespace Submission

noncomputable section

def CompactConnectedPolygonEnclosure (region : Set Plane) : Prop :=
  ∀ compactSet : Set Plane, IsCompact compactSet → IsConnected compactSet →
    compactSet ⊆ region →
      ∃ (vertexCount : ℕ) (polygon : Polygon Plane vertexCount),
        SimplePolygonData polygon ∧
          compactSet ⊆ polygonInside polygon ∧ polygonInside polygon ⊆ region

theorem isSimplyConnected_of_compactConnectedPolygonEnclosure {region : Set Plane}
    (region_isOpen : IsOpen region) (region_isConnected : IsConnected region)
    (polygon_enclosure : CompactConnectedPolygonEnclosure region) :
    IsSimplyConnected region := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨region_isOpen.isConnected_iff_isPathConnected.mp region_isConnected, ?_⟩
  intro base path path_mem
  have path_range_compact : IsCompact (Set.range path) :=
    isCompact_range path.continuous
  have path_range_connected : IsConnected (Set.range path) :=
    isConnected_range path.continuous
  have path_range_subset : Set.range path ⊆ region := by
    rintro _ ⟨parameter, rfl⟩
    exact path_mem parameter
  obtain ⟨vertexCount, polygon, polygon_simple, path_subset_inside,
      polygon_inside_subset⟩ :=
    polygon_enclosure (Set.range path) path_range_compact path_range_connected
      path_range_subset
  have path_mem_polygonInside (parameter : Set.Icc (0 : ℝ) 1) :
      path parameter ∈ polygonInside polygon :=
    path_subset_inside (Set.mem_range_self parameter)
  obtain ⟨homotopy, homotopy_mem⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
      polygon_simple.polygonInside_isSimplyConnected).2 base path path_mem_polygonInside
  exact ⟨homotopy, fun parameter ↦ polygon_inside_subset (homotopy_mem parameter)⟩

end

end Submission
