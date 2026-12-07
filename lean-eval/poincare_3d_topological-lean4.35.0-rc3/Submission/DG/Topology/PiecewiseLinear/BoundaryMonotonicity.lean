-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SphereBallInclusion.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryMonotonicity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SphereInclusion
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.BoundaryInvariance
import Submission.DG.Topology.PiecewiseLinear.DualCells

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereBallInclusion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.not_subset_of_isPLBall {n : ℕ} {S B : Set E}
    (hS : IsPLSphere n S) (hB : IsPLBall n B) : ¬S ⊆ B := by
  classical
  intro hSB
  cases n with
  | zero =>
    obtain ⟨a, b, hab, rfl⟩ := isPLSphere_zero_iff.mp hS
    obtain ⟨p, rfl⟩ := isPLBall_zero_iff.mp hB
    have hap : a = p := hSB (mem_insert _ _)
    have hbp : b = p := hSB (mem_insert_of_mem _ (mem_singleton _))
    exact hab (hap.trans hbp.symm)
  | succ n =>
    obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
      (n := n) (by simp) (0 : EuclideanSpace ℝ (Fin (n + 1))) Filter.univ_mem
    obtain ⟨p, hp⟩ := isPLBall_convexHull_of_affineIndependent T hT hcard
    obtain ⟨q, hq⟩ := hB
    let f := p ∘ Function.invFunOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
    have hf : IsPLHomeomorphOn f B (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      hq.symm.trans hp
    obtain ⟨K, hfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
    let _ : Finite K.faces := hfin.to_subtype
    have hK : IsPLSphere (n + 1) K.space := hKS.symm ▸ hS
    let _ := combinatorialChartedSpace K hK.isCombinatorialManifold
    let _ : CompactSpace K.space := isCompact_iff_compactSpace.mp (isPolyhedron_space K).isCompact
    let _ : Nonempty K.space := hK.nonempty.to_subtype
    let g : K.space → EuclideanSpace ℝ (Fin (n + 1)) := fun x => f x
    have hg : Continuous g :=
      (hf.isPiecewiseAffineOn.continuousOn.mono (hKS.subset.trans hSB)).domRestrict
    have hinj : Function.Injective g := fun x y hxy =>
      Subtype.ext (hf.bijOn.injOn (hSB (hKS.subset x.2)) (hSB (hKS.subset y.2)) hxy)
    have hsurj := surjective_of_continuous_injective (E := EuclideanSpace ℝ (Fin (n + 1))) hg hinj
    exact (isCompact_range hg).ne_univ (Set.range_eq_univ.mpr hsurj)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereBallInclusion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryMonotonicity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem inter_boundaryComplex_faces_subset {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.faces ⊆ K.faces) :
    A.faces ∩ (boundaryComplex (n + 1) K).faces ⊆ (boundaryComplex (n + 1) A).faces := by
  classical
  rintro s ⟨hsA, hsK⟩
  have hbd := (hK.mem_boundaryComplex_faces_iff K).mp hsK
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 :=
    ⟨s.card - 1, by have := Finset.card_pos.mpr (A.nonempty_of_mem_faces hsA); omega⟩
  have hkn : k ≤ n := by omega
  have hdim : n + 1 - s.card = n - k := by omega
  have hlinkK : IsPLBall (n - k) (SimplicialComplex.geometricLink K s).space := by
    simpa only [hdim] using hbd.2.2
  have hlinkSub : (SimplicialComplex.geometricLink A s).space ⊆
      (SimplicialComplex.geometricLink K s).space := by
    apply space_mono_of_faces_subset
    intro t ht
    exact ⟨ht.1, ht.2.1, hAK ht.2.2⟩
  rcases hA.isPLSphere_or_isPLBall_geometricLink A hsA hk hkn with hS | hB
  · exact (hS.not_subset_of_isPLBall hlinkK hlinkSub).elim
  · apply (hA.mem_boundaryComplex_faces_iff A).mpr
    exact ⟨hsA, hbd.2.1, hdim ▸ hB⟩

open Classical in
theorem inter_boundaryComplex_space_subset {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.faces ⊆ K.faces) :
    A.space ∩ (boundaryComplex (n + 1) K).space ⊆ (boundaryComplex (n + 1) A).space := by
  classical
  rintro x ⟨hxA, hxK⟩
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex A hxA
  have hsK := mem_faces_of_mem_openSimplex_of_mem_space
    (boundaryComplex_faces_subset (n + 1) K) (hAK hs) hxs hxK
  exact (boundaryComplex (n + 1) A).convexHull_subset_space
    (inter_boundaryComplex_faces_subset K A hK hA hAK ⟨hs, hsK⟩)
    (openSimplex_subset_convexHull _ hxs)

open Classical in
theorem inter_boundaryComplex_space_subset_of_subset {n : ℕ}
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A) (hAK : A.space ⊆ K.space) :
    A.space ∩ (boundaryComplex (n + 1) K).space ⊆ (boundaryComplex (n + 1) A).space := by
  classical
  obtain ⟨R, hR, hfin, hA'⟩ := exists_isSubdivision_restrict_isSubdivision K A hAK
  let _ : Finite R.faces := hfin.to_subtype
  let _ : Finite (restrict R A.space).faces := (restrict_faces_finite R A.space).to_subtype
  have hi := inter_boundaryComplex_space_subset R (restrict R A.space)
    (hK.of_isSubdivision hR) (hA.of_isSubdivision hA') (restrict_faces_subset R A.space)
  rw [hA'.space_eq, boundaryComplex_space_of_isSubdivision K R hK hR,
    boundaryComplex_space_of_isSubdivision A (restrict R A.space) hA hA'] at hi
  exact hi

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryMonotonicity.lean ======
