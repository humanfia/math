import Mathlib

namespace Submission.Obl.hs304_polyhedral_sphere_approx
open Set
variable {ι E : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonempty proper subsets are the abstract faces of a simplex boundary. -/
def abstractBoundary (ι : Type*) [Fintype ι] : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    intro h
    exact hs.2 (Finset.Subset.antisymm (Finset.subset_univ _) (h ▸ hts))

noncomputable def boundaryComplex (b : AffineBasis ι ℝ E) :
    Geometry.SimplicialComplex ℝ E := by
  classical
  refine Geometry.SimplicialComplex.ofAffineIndependent
    ((abstractBoundary ι).map b) (b.ind.range.mono ?_)
  rintro x hx
  obtain ⟨s, ⟨t, ht, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact Set.mem_range_self i

lemma boundaryComplex_faces_finite (b : AffineBasis ι ℝ E) :
    Set.Finite (boundaryComplex b).faces := by
  classical
  exact (Set.toFinite (abstractBoundary ι).faces).image (fun s => s.image b)


lemma boundaryComplex_space (b : AffineBasis ι ℝ E) :
    (boundaryComplex b).space = frontier (convexHull ℝ (Set.range b)) := by
  classical
  have hclosed : IsClosed (convexHull ℝ (Set.range b)) :=
    ((Set.finite_range b).isCompact_convexHull ℝ).isClosed
  rw [hclosed.frontier_eq]
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨t, ht, rfl⟩, hx⟩
    have hi : ∃ i, i ∉ t := by
      by_contra! h
      exact ht.2 (Finset.eq_univ_of_forall h)
    obtain ⟨i, hi⟩ := hi
    have hc : b.coord i x = 0 := by
      have hsub : convexHull ℝ (↑(t.image b) : Set E) ⊆ (b.coord i) ⁻¹' {0} := by
        refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage _)
        rintro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        simpa using b.coord_apply_ne hij
      exact hsub hx
    refine ⟨convexHull_mono ?_ hx, ?_⟩
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact Set.mem_range_self j
    · rw [b.interior_convexHull]
      intro h
      have := h i
      simp [hc] at this
  · rintro ⟨hx, hxi⟩
    rw [b.convexHull_eq_nonneg_coord] at hx
    rw [b.interior_convexHull] at hxi
    have hi : ∃ i, b.coord i x = 0 := by
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hxi
      obtain ⟨i, hi⟩ := hxi
      exact ⟨i, le_antisymm hi (hx i)⟩
    obtain ⟨i, hi⟩ := hi
    let t : Finset ι := Finset.univ.erase i
    have hw1 : ∑ j ∈ t, b.coord j x = 1 := by
      calc
        _ = ∑ j, b.coord j x := Finset.sum_erase Finset.univ (f := fun j => b.coord j x) hi
        _ = 1 := b.sum_coord_apply_eq_one x
    have ht : t.Nonempty := by
      by_contra! h
      simp [h] at hw1
    have ht' : t ≠ Finset.univ := by
      exact Finset.erase_ne_self.mpr (Finset.mem_univ i)
    refine ⟨t.image b, ⟨t, ⟨ht, ht'⟩, rfl⟩, ?_⟩
    have hsum : t.centerMass (fun j => b.coord j x) b = x := by
      rw [Finset.centerMass_eq_of_sum_1 t b hw1]
      rw [Finset.sum_erase Finset.univ (f := fun j => b.coord j x • b j) (by rw [hi, zero_smul])]
      exact b.linear_combination_coord_eq_self x
    rw [← hsum]
    exact t.centerMass_mem_convexHull (fun j hj => hx j) (by rw [hw1]; norm_num)
      (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)

/-- The boundary complex of a finite affine basis is homeomorphic to the unit
sphere, including when the ambient norm is changed by a linear homeomorphism. -/
lemma boundaryComplex_homeomorph_sphere {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : AffineBasis ι ℝ E) (e : E ≃L[ℝ] F) :
    Nonempty (↥(boundaryComplex b).space ≃ₜ ↥(Metric.sphere (0 : F) 1)) := by
  classical
  let s : Set F := e '' convexHull ℝ (Set.range b)
  have hsc : Convex ℝ s := (convex_convexHull ℝ _).linear_image e.toLinearMap
  have hsk : IsCompact s :=
    ((Set.finite_range b).isCompact_convexHull ℝ).image e.continuous
  have hsi : (interior s).Nonempty := by
    rw [show s = e.toHomeomorph '' convexHull ℝ (Set.range b) from rfl,
      ← e.toHomeomorph.image_interior]
    exact ⟨_, ⟨_, b.centroid_mem_interior_convexHull, rfl⟩⟩
  obtain ⟨h, _, _, hh⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hsc hsi hsk.isBounded
  let q : E ≃ₜ F := e.toHomeomorph.trans h
  have hq : q '' (boundaryComplex b).space = Metric.sphere (0 : F) 1 := by
    rw [boundaryComplex_space]
    change (h ∘ e.toHomeomorph) '' frontier (convexHull ℝ (Set.range b)) = _
    rw [Set.image_comp, e.toHomeomorph.image_frontier]
    exact hh
  exact ⟨(q.image _).trans (Homeomorph.setCongr hq)⟩

end Submission.Obl.hs304_polyhedral_sphere_approx
