-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInteriorOpen.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLDiskPseudoCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedSphereAnnulus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SphereDiskNeighborhood.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PseudoCell
import Submission.DG.Topology.PiecewiseLinear.CellGluingSphere
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.BallInterior
import Submission.DG.Topology.PiecewiseLinear.Section34EssentialCircleAdjacency
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandComponents
import Submission.DG.Topology.PiecewiseLinear.Section34InnermostDisk
import Submission.DG.Topology.PiecewiseLinear.PseudoCellDiskNeighborhood

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInteriorOpen.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsTopologicalCellWithInterior.isOpenTopologicalCell
    {n : ℕ} {X : Type*} [TopologicalSpace X] {C I : Set X}
    (h : IsTopologicalCellWithInterior n C I) : IsOpenTopologicalCell n I := by
  obtain ⟨φ, hI⟩ := h
  let B : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {q | ‖(q : EuclideanSpace ℝ (Fin n))‖ < 1}
  have hBI : Subtype.val '' (φ '' B) = I := by
    simpa only [B] using hI.symm
  have hBB : Subtype.val '' B = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp only [mem_image, mem_ball, dist_zero_right, B, mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx.le⟩,
        hx, rfl⟩
  let eI : B ≃ₜ I :=
    (φ.image B).trans ((Topology.IsEmbedding.subtypeVal.homeomorphImage (φ '' B)).trans
      (Homeomorph.setCongr hBI))
  let eB : B ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage B).trans (Homeomorph.setCongr hBB)
  exact ⟨eI.symm.trans eB⟩

theorem IsTopologicalCellWithInterior.isTopologicalSphere_boundary
    {X : Type*} [TopologicalSpace X] {C I : Set X}
    (h : IsTopologicalCellWithInterior 2 C I) : IsTopologicalSphere 1 (C \ I) := by
  obtain ⟨φ, hI⟩ := h
  let S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}
  have hSC : Subtype.val '' (φ '' S) = C \ I := by
    ext x
    constructor
    · rintro ⟨z, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨(φ q).property, ?_⟩
      rw [hI]
      rintro ⟨z, ⟨p, hp, rfl⟩, heq⟩
      have hpq : p = q := φ.injective (Subtype.ext heq)
      exact (ne_of_lt hp) (hpq ▸ hq)
    · rintro ⟨hxC, hxI⟩
      let q := φ.symm ⟨x, hxC⟩
      have hqnot : ¬ ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1 := by
        intro hq
        apply hxI
        rw [hI]
        exact ⟨φ q, ⟨q, hq, rfl⟩, by simp [q]⟩
      have hqle : ‖(q : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
        simpa only [dist_zero_right] using (Metric.mem_closedBall.mp q.property)
      have hqeq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        le_antisymm hqle (le_of_not_gt hqnot)
      exact ⟨φ q, ⟨q, hqeq, rfl⟩, by simp [q]⟩
  have hSS : Subtype.val '' S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      change ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 at hq
      simpa [Metric.mem_sphere, dist_zero_right] using hq
    · intro hx
      have hxnorm : ‖x‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hx
      exact ⟨⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hxnorm.le⟩,
        hxnorm, rfl⟩
  let eR : S ≃ₜ ↥(C \ I) :=
    (φ.image S).trans ((Topology.IsEmbedding.subtypeVal.homeomorphImage (φ '' S)).trans
      (Homeomorph.setCongr hSC))
  let eS : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage S).trans (Homeomorph.setCongr hSS)
  exact ⟨eR.symm.trans eS⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TopologicalCellInteriorOpen.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLDiskPseudoCell.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.isPseudoCell_of_mem_interior
    {Δ : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    {P : EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hP : P ∈ Δ \ r '' stdSimplexBoundary 2) :
    IsPseudoCell Δ (Δ \ r '' stdSimplexBoundary 2)
      (r '' stdSimplexBoundary 2) P := by
  let R : Set (EuclideanSpace ℝ (Fin 3)) := r '' stdSimplexBoundary 2
  have hRΔ : R ⊆ Δ := by
    rintro y ⟨q, hq, rfl⟩
    exact hr.bijOn.mapsTo hq.1
  have hcarrier : Δ = (Δ \ R) ∪ R := by
    ext x
    constructor
    · intro hx
      by_cases hxr : x ∈ R
      · exact Or.inr hxr
      · exact Or.inl ⟨hx, hxr⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hRΔ hx
  have hboundary : Δ \ (Δ \ R) = R := by
    ext x
    constructor
    · rintro ⟨hxΔ, hnot⟩
      by_contra hxR
      exact hnot ⟨hxΔ, hxR⟩
    · intro hxR
      exact ⟨hRΔ hxR, fun hx => hx.2 hxR⟩
  have hcell : IsTopologicalCellWithInterior 2 Δ (Δ \ R) :=
    hr.isTopologicalCellWithInterior
  have hRclosed : IsClosed R :=
    hr.isPLSphere_image_stdSimplexBoundary.isPolyhedron.isCompact.isClosed
  have hΔ : IsPLBall 2 Δ := ⟨r, hr⟩
  refine ⟨hcarrier, hcell.isOpenTopologicalCell, ?_, ?_, ?_, hP, ?_⟩
  · change IsTopologicalSphere 1 R
    rw [← hboundary]
    exact hcell.isTopologicalSphere_boundary
  · exact disjoint_sdiff_self_left
  · calc
      closure (Δ \ R) = Δ := hr.closure_sdiff_image_stdSimplexBoundary
      _ = (Δ \ R) ∪ R := hcarrier
  · exact (hΔ.isPolyhedron.isLocallyPolyhedral.sdiff_isClosed
      hRclosed).sdiff_isClosed isClosed_singleton

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLDiskPseudoCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedSphereAnnulus.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_disk_neighborhood_avoiding_closed {S F : Set E}
    (hS : IsPLSphere 2 S) (hF : IsClosed F) {p : E} (hp : p ∈ S) (hpF : p ∉ F) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ S ∧ Disjoint D F ∧
      p ∈ D ∧ p ∉ q '' stdSimplexBoundary 2 := by
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := (hKS.symm ▸ hS).isCombinatorialManifold (K := K)
  obtain ⟨D, hD, hsub, hnhds⟩ := hK.exists_isPLBall_subset_of_mem_nhds
    (hKS.symm ▸ hp) (hF.isOpen_compl.mem_nhds hpF)
  rw [hKS] at hsub hnhds
  obtain ⟨q, hq⟩ := hD
  refine ⟨D, q, hq, hsub.trans inter_subset_left,
    disjoint_left.mpr (fun x hx => (hsub hx).2), mem_of_mem_nhdsWithin hp hnhds, ?_⟩
  intro hpBd
  have hpcl : p ∈ closure (S \ D) := by
    have hmeet := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq
      (hsub.trans inter_subset_left)
    exact (hmeet.symm ▸ hpBd).2
  obtain ⟨V, hV, hVD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
  obtain ⟨x, hxV, hxS, hxD⟩ := mem_closure_iff_nhds.mp hpcl V hV
  exact hxD (hVD ⟨hxV, hxS⟩)

theorem IsPLSphere.exists_annulus_avoiding_pair {S C : Set E}
    (hS : IsPLSphere 2 S) (hC : IsClosed C) (hCS : C ⊆ S)
    {x y : E} (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (hxC : x ∉ C) (hyC : y ∉ C) :
    ∃ A A₀ A₁ : Set E, IsAnnulusOn A A₀ A₁ ∧ A ⊆ S ∧ C ⊆ A ∧
      Disjoint C (A₀ ∪ A₁) ∧ x ∉ A ∧ y ∉ A := by
  obtain ⟨D₀, q₀, hq₀, hD₀S, hD₀C, hxD₀, hxBd₀⟩ :=
    hS.exists_disk_neighborhood_avoiding_closed (hC.union isClosed_singleton) hxS
      (fun h => h.elim hxC hxy)
  have hyD₀ : y ∉ D₀ := fun hy => disjoint_left.mp hD₀C hy (Or.inr rfl)
  obtain ⟨D₁, q₁, hq₁, hD₁S, hD₁C, hyD₁, hyBd₁⟩ :=
    hS.exists_disk_neighborhood_avoiding_closed
      (hC.union (IsPLBall.isPolyhedron ⟨q₀, hq₀⟩).isClosed) hyS
      (fun h => h.elim hyC hyD₀)
  obtain ⟨φ, hφ, hφS, hφ₀, hφ₁, hB₀, hB₁, hcover⟩ :=
    exists_isPLHomeomorphOn_lateral_annulus_cover_of_disjoint_disks hS hq₀ hq₁ rfl rfl
      hD₀S hD₁S (hD₁C.mono_right subset_union_right).symm
  have hann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    hφ.isPiecewiseAffineOn.continuousOn hφ.bijOn.injOn
  rw [hφ₀, hφ₁] at hann
  refine ⟨_, _, _, hann, hφS, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hcover (hCS hz) with (hz₀ | hz₁) | hzA
    · exact (disjoint_left.mp hD₀C hz₀ (Or.inl hz)).elim
    · exact (disjoint_left.mp hD₁C hz₁ (Or.inl hz)).elim
    · exact hzA
  · refine disjoint_left.mpr ?_
    rintro z hz (hz₀ | hz₁)
    · have hzD : z ∈ D₀ := hq₀.image_eq ▸ image_mono (s := stdSimplexBoundary 2)
        (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ h => h.1) hz₀
      exact disjoint_left.mp hD₀C hzD (Or.inl hz)
    · have hzD : z ∈ D₁ := hq₁.image_eq ▸ image_mono (s := stdSimplexBoundary 2)
        (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ h => h.1) hz₁
      exact disjoint_left.mp hD₁C hzD (Or.inl hz)
  · exact fun hxA => hxBd₀ (hB₀ ▸ ⟨hxA, hxD₀⟩)
  · exact fun hyA => hyBd₁ (hB₁ ▸ ⟨hyA, hyD₁⟩)


theorem IsPLSphere.exists_innermost_disk_or_band_avoiding_pair {S : Set E}
    (hS : IsPLSphere 2 S) (C : Set (Set E)) (hC : C.Finite) (hcard : 1 < C.ncard)
    (hCsph : ∀ J ∈ C, IsPLSphere 1 J) (hCS : ∀ J ∈ C, J ⊆ S)
    (hCdisj : C.PairwiseDisjoint id) {x y : E} (hxS : x ∈ S) (hyS : y ∈ S)
    (hxy : x ≠ y) (hxC : x ∉ ⋃₀ C) (hyC : y ∉ ⋃₀ C) :
    (∃ J ∈ C, ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ S ∧
        q '' stdSimplexBoundary 2 = J ∧ x ∉ D ∧ y ∉ D ∧
          ∀ L ∈ C, L ≠ J → Disjoint D L) ∨
    ∃ J ∈ C, ∃ L ∈ C, J ≠ L ∧ ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ S ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      φ '' (stdSimplexBoundary 2 ×ˢ {1}) = L ∧
      x ∉ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      y ∉ φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      Disjoint (φ '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (⋃₀ C) := by
  classical
  have hclosed : IsClosed (⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    exact hC.isClosed_biUnion fun J hJ => (hCsph J hJ).isPolyhedron.isClosed
  obtain ⟨A, A₀, A₁, hA, hAS, hCA, hends, hxA, hyA⟩ :=
    hS.exists_annulus_avoiding_pair hclosed (sUnion_subset hCS) hxS hyS hxy hxC hyC
  have hJA : ∀ J ∈ C, J ⊆ A := fun J hJ => (subset_sUnion_of_mem hJ).trans hCA
  have hJend : ∀ J ∈ C, Disjoint J (A₀ ∪ A₁) := fun J hJ =>
    hends.mono_left (subset_sUnion_of_mem hJ)
  by_cases hex : ∃ J ∈ C, ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ A ∧
        q '' stdSimplexBoundary 2 = J
  · let _ : Finite C := hC.to_subtype
    obtain ⟨i, D, q, hq, hDA, hqJ, hdis⟩ :=
      hS.exists_innermost_disk_subset hAS (J := fun J : C => J.val)
        (fun J => hCsph J J.property) (fun J => hCS J J.property)
        (fun J L hne => hCdisj J.property L.property (fun h => hne (Subtype.ext h)))
        (by
          obtain ⟨J, hJ, D, q, hq, hDA, hqJ⟩ := hex
          exact ⟨⟨J, hJ⟩, D, q, hq, hDA, hqJ⟩)
    exact Or.inl ⟨i.val, i.property, D, q, hq, hDA.trans hAS, hqJ,
      fun hx => hxA (hDA hx), fun hy => hyA (hDA hy),
      fun L hL hne => hdis ⟨L, hL⟩ (fun h => hne (congrArg Subtype.val h))⟩
  · obtain ⟨J, hJ, L, hL, hJL, φ, hφ, hφA, hzero, hone, hdis⟩ :=
      hS.exists_empty_annular_band_of_essential_family hA hAS C hC hcard hCsph hJA hJend
        hCdisj (fun J hJ h => hex ⟨J, hJ, h⟩)
    exact Or.inr ⟨J, hJ, L, hL, hJL, φ, hφ, hφA.trans hAS, hzero, hone,
      fun hx => hxA (hφA hx), fun hy => hyA (hφA hy), hdis⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedSphereAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SphereDiskNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_interior_point_outside_closed_disk_subset
    {Γ D : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ) (hD : IsClosed D)
    (hDΓ : D ⊆ r '' openSimplex (stdVertices 1)) :
    ∃ p ∈ Γ \ r '' stdSimplexBoundary 2, p ∉ D := by
  obtain ⟨z, hz⟩ := hr.isPLSphere_image_stdSimplexBoundary.nonempty
  have hzΓ : z ∈ Γ := hr.image_eq ▸ image_mono (s := stdSimplexBoundary 2)
    (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1) hz
  have hzD : z ∉ D := by
    intro hx
    have h := hDΓ hx
    rw [hr.image_openSimplex_stdVertices] at h
    exact h.2 hz
  have hzcl : z ∈ closure (Γ \ r '' stdSimplexBoundary 2) := by
    rwa [hr.closure_sdiff_image_stdSimplexBoundary]
  obtain ⟨p, hpD, hpΓ⟩ := mem_closure_iff_nhds.mp hzcl _ (hD.isOpen_compl.mem_nhds hzD)
  exact ⟨p, hpΓ, hpD⟩

theorem IsPLSphere.exists_disk_chart_around_disk
    {S D : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S)
    (hD : IsPLBall 2 D) (hDS : D ⊆ S) :
    ∃ (Γ : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Γ ∧ Γ ⊆ S ∧
      D ⊆ r '' openSimplex (stdVertices 1) ∧
      p ∈ Γ \ r '' stdSimplexBoundary 2 ∧ p ∉ D ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ Γ ↔ y ∈ S := by
  obtain ⟨q, hqS, hqD⟩ := (hS.isConnected_sdiff_of_isPLBall_two hD hDS).nonempty
  obtain ⟨Q, v, hv, hQS, hQD, -, -⟩ :=
    hS.exists_disk_neighborhood_avoiding_closed hD.isPolyhedron.isClosed hqS hqD
  have hQ : IsPLBall 2 Q := ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hS.isPLBall_closure_sdiff hQ hQS
  have hΓS : closure (S \ Q) ⊆ S := closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  have hbdQ : r '' stdSimplexBoundary 2 ⊆ Q :=
    (hS.image_stdSimplexBoundary_complement hQ hQS hr).subset.trans inter_subset_right
  have hDΓ : D ⊆ closure (S \ Q) \ r '' stdSimplexBoundary 2 := by
    intro x hx
    exact ⟨subset_closure ⟨hDS hx, fun hxQ => disjoint_left.mp hQD hxQ hx⟩,
      fun hxBd => disjoint_left.mp hQD (hbdQ hxBd) hx⟩
  obtain ⟨z, hz⟩ := hr.isPLSphere_image_stdSimplexBoundary.nonempty
  have hzD : z ∉ D := fun hzD => (hDΓ hzD).2 hz
  have hzΓ : z ∈ closure (S \ Q) := hr.image_eq ▸ image_mono (s := stdSimplexBoundary 2)
    (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1) hz
  have hzcl : z ∈ closure (closure (S \ Q) \ r '' stdSimplexBoundary 2) := by
    rwa [hr.closure_sdiff_image_stdSimplexBoundary]
  obtain ⟨p, hpD, hpΓ⟩ := mem_closure_iff_nhds.mp hzcl _
    (hD.isPolyhedron.isClosed.isOpen_compl.mem_nhds hzD)
  refine ⟨closure (S \ Q), r, p, hr, hΓS, ?_, hpΓ, hpD, ?_⟩
  · rwa [hr.image_openSimplex_stdVertices]
  · intro x hx
    filter_upwards [hQ.isPolyhedron.isClosed.isOpen_compl.mem_nhds
      (fun hxQ => disjoint_left.mp hQD hxQ hx)] with y hyQ
    exact ⟨fun hy => hΓS hy, fun hy => subset_closure ⟨hy, hyQ⟩⟩

theorem IsPLSphere.exists_disk_neighborhood_of_disk_subset
    {S D Ω : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S)
    (hD : IsPLBall 2 D) (hDS : D ⊆ S) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin 3)))
      (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) M ∧ M ⊆ S ∩ Ω ∧
      D ⊆ r '' openSimplex (stdVertices 1) ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ M ↔ y ∈ S := by
  obtain ⟨Γ, q, p, hq, hΓS, hDΓ, hpΓ, hpD, hag⟩ := hS.exists_disk_chart_around_disk hD hDS
  have hpc := hq.isPseudoCell_of_mem_interior hpΓ
  have hDE : D ⊆ (Γ \ q '' stdSimplexBoundary 2) \ {p} := by
    intro x hx
    refine ⟨?_, fun hxp => hpD (hxp ▸ hx)⟩
    exact hq.image_openSimplex_stdVertices ▸ hDΓ hx
  obtain ⟨M, r, hr, hMΓ, hMΩ, hDM, hMgerm⟩ := hpc.exists_disk_neighborhood hD hDE hΩ hDΩ
  refine ⟨M, r, hr, fun x hx => ⟨hΓS (hMΓ hx).1.1, hMΩ hx⟩, hDM, ?_⟩
  intro x hx
  filter_upwards [hMgerm x hx, hag x hx] with y h₁ h₂
  exact h₁.trans h₂

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SphereDiskNeighborhood.lean ======
