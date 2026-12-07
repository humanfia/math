import Submission.Helpers

open LeanEval.ConvexGeometry
open scoped Topology

namespace Submission

noncomputable def polytopeBody {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) : ConvexBody (E n) where
  carrier := convexHull ℝ (vertices : Set (E n))
  convex' := convex_convexHull ℝ _
  isCompact' := vertices.finite_toSet.isCompact_convexHull ℝ
  nonempty' := Set.Nonempty.convexHull (Finset.coe_nonempty.mpr hvertices)

@[simp]
theorem coe_polytopeBody {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) :
    (polytopeBody vertices hvertices : Set (E n)) =
      convexHull ℝ (vertices : Set (E n)) :=
  rfl

theorem vertex_mem_polytopeBody {n : ℕ} {vertices : Finset (E n)}
    (hvertices : vertices.Nonempty) {x : E n} (hx : x ∈ vertices) :
    x ∈ polytopeBody vertices hvertices :=
  subset_convexHull ℝ _ hx

theorem exists_polytopeBody_hausdorffDist_lt {n : ℕ} (K : ConvexBody (E n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (vertices : Finset (E n)) (hvertices : vertices.Nonempty),
      (polytopeBody vertices hvertices : Set (E n)) ⊆ K ∧
      dist (polytopeBody vertices hvertices) K < ε := by
  obtain ⟨t, htK, htfinite, hcover⟩ :=
    finite_cover_balls_of_compact K.isCompact (half_pos hε)
  let vertices := htfinite.toFinset
  have hvertices_set : (vertices : Set (E n)) = t := htfinite.coe_toFinset
  obtain ⟨x, hxK⟩ := K.nonempty
  obtain ⟨y, hy_t, _⟩ := Set.mem_iUnion₂.mp (hcover hxK)
  have hvertices : vertices.Nonempty := by
    refine ⟨y, ?_⟩
    change y ∈ (vertices : Set (E n))
    rw [hvertices_set]
    exact hy_t
  refine ⟨vertices, hvertices, ?_, ?_⟩
  · rw [coe_polytopeBody]
    apply convexHull_min
    · simpa only [hvertices_set] using htK
    · exact K.convex
  · change Metric.hausdorffDist
      (polytopeBody vertices hvertices : Set (E n)) (K : Set (E n)) < ε
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_)
      (half_lt_self hε)
    · intro z hz
      refine ⟨z, convexHull_min (by simpa only [hvertices_set] using htK) K.convex hz, ?_⟩
      rw [dist_self]
      exact (half_pos hε).le
    · intro z hz
      obtain ⟨w, hw_t, hzw⟩ := Set.mem_iUnion₂.mp (hcover hz)
      refine ⟨w, vertex_mem_polytopeBody hvertices ?_, Metric.mem_ball.mp hzw |>.le⟩
      change w ∈ (vertices : Set (E n))
      rw [hvertices_set]
      exact hw_t

def IsPolytopeBody {n : ℕ} (K : ConvexBody (E n)) : Prop :=
  ∃ (vertices : Finset (E n)) (hvertices : vertices.Nonempty),
    K = polytopeBody vertices hvertices

theorem exists_isPolytopeBody_dist_lt {n : ℕ} (K : ConvexBody (E n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ConvexBody (E n), IsPolytopeBody P ∧ P ≤ K ∧ dist P K < ε := by
  obtain ⟨vertices, hvertices, hsub, hdist⟩ :=
    exists_polytopeBody_hausdorffDist_lt K hε
  exact ⟨polytopeBody vertices hvertices, ⟨vertices, hvertices, rfl⟩, hsub, hdist⟩

theorem exists_polytopeBody_tendsto {n : ℕ} (K : ConvexBody (E n)) :
    ∃ P : ℕ → ConvexBody (E n),
      (∀ m, IsPolytopeBody (P m)) ∧ Filter.Tendsto P Filter.atTop (𝓝 K) := by
  have hexists : ∀ m : ℕ, ∃ P : ConvexBody (E n),
      IsPolytopeBody P ∧ dist P K < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨P, hP, _, hdist⟩ := exists_isPolytopeBody_dist_lt K (by positivity :
      0 < 1 / ((m : ℝ) + 1))
    exact ⟨P, hP, hdist⟩
  choose P hpoly hdist using hexists
  refine ⟨P, hpoly, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have heventually : ∀ᶠ m : ℕ in Filter.atTop, 1 / ((m : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp heventually
  exact ⟨N, fun m hm ↦ (hdist m).trans (hN m hm)⟩

end Submission
