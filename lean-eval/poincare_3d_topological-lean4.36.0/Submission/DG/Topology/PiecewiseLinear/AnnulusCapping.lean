-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/DiskCapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitEuler.lean, DifferentialGeometry/Topology/PiecewiseLinear/EulerUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusEuler.lean, DifferentialGeometry/Topology/PiecewiseLinear/ManifoldCapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceBoundaryCapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCapping.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskComplement
import Submission.DG.Topology.PiecewiseLinear.BallHomotopy
import Submission.DG.Topology.PiecewiseLinear.ComponentComplex
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorph
import Submission.DG.Topology.Connected.BicollarComplement
import Submission.DG.Topology.Homotopy.ConvexProduct
import Submission.DG.Topology.PiecewiseLinear.EulerCellOperations
import Submission.DG.Topology.PiecewiseLinear.ComplexUnion
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.CylinderEndMap
import Submission.DG.Topology.PiecewiseLinear.BoundaryGluing
import Submission.DG.Topology.PiecewiseLinear.ManifoldDisjointUnion
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.EuclideanSurfaceOrientation
import Submission.DG.Topology.PiecewiseLinear.SurfaceHomology
import Submission.DG.Topology.PiecewiseLinear.BoundaryHomology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DiskCapping.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLSphere.exists_isPLHomeomorphOn_of_union_disk
    {A D : Set E} (hS : IsPLSphere 2 (A ∪ D)) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : A ∩ D = r '' stdSimplexBoundary 2) :
    ∃ q : (Fin 3 → ℝ) → E, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
      q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 := by
  have hcl : closure ((A ∪ D) \ D) = A := by
    rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hr subset_union_right, ← hmeet]
    ext x
    constructor
    · rintro ⟨hxA | hxD, hx⟩
      · exact hxA
      · by_contra hxA
        exact hx ⟨hxD, fun h => hxA h.1⟩
    · exact fun hxA => ⟨Or.inl hxA, fun h => h.2 ⟨hxA, h.1⟩⟩
  obtain ⟨q, hq⟩ := hS.isPLBall_closure_sdiff ⟨r, hr⟩ subset_union_right
  have hqB := hS.image_stdSimplexBoundary_complement ⟨r, hr⟩ subset_union_right hq
  rw [hcl] at hq hqB
  exact ⟨q, hq, hqB.trans hmeet⟩

theorem IsPLSphere.nullhomotopic_inclusion_of_union_disk
    {A D S : Set E} (hSphere : IsPLSphere 2 (A ∪ D)) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : A ∩ D = r '' stdSimplexBoundary 2) (hAS : A ⊆ S) :
    (⟨Set.inclusion ((hmeet.symm.subset.trans inter_subset_left).trans hAS),
      continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S)).Nullhomotopic := by
  obtain ⟨q, hq, _⟩ := hSphere.exists_isPLHomeomorphOn_of_union_disk hr hmeet
  exact (show IsPLBall 2 A from ⟨q, hq⟩).nullhomotopic_inclusion
    (hmeet.symm.subset.trans inter_subset_left) hAS

theorem IsPLSphere.nullhomotopic_inclusion_of_cylinder_into_complement
    {A D : Set E} (hSphere : IsPLSphere 2 (A ∪ D)) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : A ∩ D = r '' stdSimplexBoundary 2)
    {C J S : Set F} {g : E → F} (hg : IsPLHomeomorphOn g A C)
    (hCS : C ⊆ S) (hJS : J ⊆ S) {ρ : F × ℝ → F}
    (hρ : ContinuousOn ρ (J ×ˢ Icc (0 : ℝ) 1))
    (hρS : MapsTo ρ (J ×ˢ Icc (0 : ℝ) 1) S)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hone : ∀ x ∈ J, ρ (x, 1) ∈ C) :
    (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic := by
  obtain ⟨q, hq, _⟩ := hSphere.exists_isPLHomeomorphOn_of_union_disk hr hmeet
  have hC : IsPLBall 2 C := ⟨g ∘ q, hq.trans hg⟩
  exact hC.nullhomotopic_inclusion_of_cylinder hCS hJS hρ hρS hzero hone

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DiskCapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_component_pair_of_separating_annulus
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hKc : IsPreconnected K.space)
    {J W : Set E} (hJ : IsPLSphere 1 J) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hsep : ¬ IsPreconnected (K.space \ J)) :
    ∃ A B : Geometry.SimplicialComplex ℝ E, A.faces.Finite ∧ B.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsCombinatorialManifoldWithBoundary 2 B ∧
      IsConnected A.space ∧ IsConnected B.space ∧ Disjoint A.space B.space ∧
      A.space ∪ B.space = R.space ∧
      (boundaryComplex 2 A).space = ρ '' (J ×ˢ {(-1 : ℝ)}) ∧
      (boundaryComplex 2 B).space = ρ '' (J ×ˢ {(1 : ℝ)}) := by
  let _ : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  have hρc := hρ.isPiecewiseAffineOn.continuousOn
  obtain ⟨a, ha, b, hb, hpair⟩ := Topology.exists_connectedComponentIn_pair_complement_of_bicollar
    hKc hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm]) hWnhds hρc hρ.bijOn hzero
  have hRnot : ¬ IsPreconnected R.space := fun hc => hsep
    ((Topology.isConnected_complement_iff_of_bicollar hJ.isConnected hJ.isPolyhedron.isCompact
      (isPolyhedron_space R).isClosed (by rwa [union_comm]) (by rwa [inter_comm])
      hρc hρ.bijOn hzero).mp ⟨⟨a, ha⟩, hc⟩)
  let A := restrict R (connectedComponentIn R.space a)
  let B := restrict R (connectedComponentIn R.space b)
  have hAfin : A.faces.Finite := restrict_faces_finite R _
  have hBfin : B.faces.Finite := restrict_faces_finite R _
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hA := hR.restrict_connectedComponentIn a
  have hB := hR.restrict_connectedComponentIn b
  have hAspace : A.space = connectedComponentIn R.space a := restrict_connectedComponentIn_space R a
  have hBspace : B.space = connectedComponentIn R.space b := restrict_connectedComponentIn_space R b
  have hAc : IsConnected A.space := hAspace.symm ▸ isConnected_connectedComponentIn_iff.mpr ha
  have hBc : IsConnected B.space := hBspace.symm ▸ isConnected_connectedComponentIn_iff.mpr hb
  have hAB : A.space ∪ B.space = R.space := by
    rw [hAspace, hBspace]
    apply Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _))
    intro x hx
    rcases hpair x hx with hxa | hxb
    · exact Or.inl (hxa ▸ mem_connectedComponentIn hx)
    · exact Or.inr (hxb ▸ mem_connectedComponentIn hx)
  have hne : connectedComponentIn R.space a ≠ connectedComponentIn R.space b := by
    intro heq
    apply hRnot
    rw [← hAB, hAspace, hBspace, heq, union_self]
    exact isPreconnected_connectedComponentIn
  have hdis : Disjoint A.space B.space := by
    rw [hAspace, hBspace]
    exact disjoint_left.mpr fun _ hx hy =>
      hne ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have hAR : A.space ⊆ R.space := subset_union_left.trans hAB.subset
  have hBR : B.space ⊆ R.space := subset_union_right.trans hAB.subset
  have hAbd : (boundaryComplex 2 A).space = (boundaryComplex 2 R).space ∩ A.space :=
    (boundaryComplex_space_restrict_connectedComponentIn 2 R a).trans
      (congrArg ((boundaryComplex 2 R).space ∩ ·) hAspace.symm)
  have hBbd : (boundaryComplex 2 B).space = (boundaryComplex 2 R).space ∩ B.space :=
    (boundaryComplex_space_restrict_connectedComponentIn 2 R b).trans
      (congrArg ((boundaryComplex 2 R).space ∩ ·) hBspace.symm)
  have hRsub : R.space ⊆ K.space := subset_union_right.trans hcover.subset
  have hWclosed : IsClosed W := hρ.image_eq ▸
    ((hJ.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn hρc).isClosed
  have hcontact (M N : Set E) (hM : IsClosed M) (hN : IsClosed N)
      (hMne : M.Nonempty) (hNne : N.Nonempty) (hMN : Disjoint M N)
      (hMNcover : M ∪ N = R.space) : (M ∩ W).Nonempty := by
    have hMK : M ⊆ K.space := subset_union_left.trans (hMNcover.subset.trans hRsub)
    have hNK : N ⊆ K.space := subset_union_right.trans (hMNcover.subset.trans hRsub)
    obtain ⟨m, hm⟩ := hMne
    obtain ⟨n, hn⟩ := hNne
    have hcoverK : K.space ⊆ M ∪ (N ∪ W) := by
      rw [← union_assoc, hMNcover, union_comm, hcover]
    obtain ⟨z, -, hzM, hzNW⟩ := isPreconnected_closed_iff.mp hKc M (N ∪ W)
      hM (hN.union hWclosed) hcoverK ⟨m, hMK hm, hm⟩ ⟨n, hNK hn, Or.inl hn⟩
    exact ⟨z, hzM, hzNW.resolve_left (fun hzN => disjoint_left.mp hMN hzM hzN)⟩
  have hAW := hcontact A.space B.space (isPolyhedron_space A).isClosed
    (isPolyhedron_space B).isClosed hAc.nonempty hBc.nonempty hdis hAB
  have hBW := hcontact B.space A.space (isPolyhedron_space B).isClosed
    (isPolyhedron_space A).isClosed hBc.nonempty hAc.nonempty hdis.symm (by rwa [union_comm])
  let J₀ := ρ '' (J ×ˢ {(-1 : ℝ)})
  let J₁ := ρ '' (J ×ˢ {(1 : ℝ)})
  have hends : J₀ ∪ J₁ = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by
    rw [show J₀ = ρ '' (J ×ˢ {(-1 : ℝ)}) from rfl,
      show J₁ = ρ '' (J ×ˢ {(1 : ℝ)}) from rfl, ← image_union, ← prod_union, singleton_union]
  have hJ₀c : IsPreconnected J₀ := (hJ.isConnected.prod isConnected_singleton).image ρ
    (hρc.mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩)) |>.isPreconnected
  have hJ₁c : IsPreconnected J₁ := (hJ.isConnected.prod isConnected_singleton).image ρ
    (hρc.mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩)) |>.isPreconnected
  have hendsR : J₀ ∪ J₁ ⊆ R.space := hends.subset.trans
    (htrace.symm.subset.trans inter_subset_right)
  have hside {T : Set E} (hTc : IsPreconnected T) (hTR : T ⊆ R.space) :
      T ⊆ A.space ∨ T ⊆ B.space :=
    isPreconnected_iff_subset_of_disjoint_closed.mp hTc A.space B.space
      (isPolyhedron_space A).isClosed (isPolyhedron_space B).isClosed
      (hTR.trans hAB.symm.subset) (by rw [hdis.inter_eq, inter_empty])
  have hside₀ := hside hJ₀c (subset_union_left.trans hendsR)
  have hside₁ := hside hJ₁c (subset_union_right.trans hendsR)
  have hnotBoth {M N : Set E} (hMN : Disjoint M N) (hNR : N ⊆ R.space)
      (hNW : (N ∩ W).Nonempty) (h₀ : J₀ ⊆ M) (h₁ : J₁ ⊆ M) : False := by
    obtain ⟨z, hzN, hzW⟩ := hNW
    have hz := hends.symm.subset (htrace.subset ⟨hzW, hNR hzN⟩)
    exact disjoint_left.mp hMN (hz.elim (fun h => h₀ h) (fun h => h₁ h)) hzN
  rcases hside₀ with h₀A | h₀B
  · have h₁B := hside₁.resolve_left (hnotBoth hdis hBR hBW h₀A)
    refine ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hdis, hAB, ?_, ?_⟩
    · rw [hAbd, hboundary, ← hends, union_inter_distrib_right, inter_eq_left.mpr h₀A,
        (hdis.symm.mono_left h₁B).inter_eq, union_empty]
    · rw [hBbd, hboundary, ← hends, union_inter_distrib_right,
        (hdis.mono_left h₀A).inter_eq, empty_union, inter_eq_left.mpr h₁B]
  · have h₁A := hside₁.resolve_right (fun h₁B => hnotBoth hdis.symm hAR hAW h₀B h₁B)
    refine ⟨B, A, hBfin, hAfin, hB, hA, hBc, hAc, hdis.symm, ?_, ?_, ?_⟩
    · rwa [union_comm]
    · rw [hBbd, hboundary, ← hends, union_inter_distrib_right, inter_eq_left.mpr h₀B,
        (hdis.mono_left h₁A).inter_eq, union_empty]
    · rw [hAbd, hboundary, ← hends, union_inter_distrib_right,
        (hdis.symm.mono_left h₀B).inter_eq, empty_union, inter_eq_left.mpr h₁A]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitEuler.lean ======
section


noncomputable section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (J : Geometry.SimplicialComplex ℝ E) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hJ : IsPLSphere 1 J.space) {a b : ℝ} (hab : a ≤ b) {f : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (J.space ×ˢ Icc a b) A.space) :
    eulerChar A = 0 := by
  let c : Icc a b := ⟨a, le_rfl, hab⟩
  let e : ContinuousMap.HomotopyEquiv (J.space ×ˢ Icc a b) J.space :=
    (Homeomorph.Set.prod J.space (Icc a b)).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex J.space (convex_Icc a b) c)
  calc
    eulerChar A = Homology.eulerChar ℚ (TopCat.of A.space) := eulerChar_eq_singular A ℚ
    _ = Homology.eulerChar ℚ (TopCat.of (J.space ×ˢ Icc a b)) :=
      (Homology.eulerChar_eq_of_homeomorph ℚ hf.homeomorph).symm
    _ = Homology.eulerChar ℚ (TopCat.of J.space) :=
      Homology.eulerChar_eq_of_homotopyEquiv ℚ e
    _ = eulerChar J := (eulerChar_eq_singular J ℚ).symm
    _ = 0 := eulerChar_of_isPLSphere_one J hJ

structure SurfaceSplitAlongPolygon
    (source split : Geometry.SimplicialComplex ℝ E) where
  core : Geometry.SimplicialComplex ℝ E
  collar : Geometry.SimplicialComplex ℝ E
  boundary₀ : Geometry.SimplicialComplex ℝ E
  boundary₁ : Geometry.SimplicialComplex ℝ E
  core_faces_finite : core.faces.Finite
  collar_faces_finite : collar.faces.Finite
  boundary₀_faces_finite : boundary₀.faces.Finite
  boundary₁_faces_finite : boundary₁.faces.Finite
  source_faces : source.faces = core.faces ∪ collar.faces
  core_inter_collar_faces :
    (intersectionComplex core collar).faces = boundary₀.faces ∪ boundary₁.faces
  boundary_faces_disjoint : Disjoint boundary₀.faces boundary₁.faces
  boundary₀_isPLSphere : IsPLSphere 1 boundary₀.space
  boundary₁_isPLSphere : IsPLSphere 1 boundary₁.space
  collarHomeomorph :
    ∃ f : E × ℝ → E,
      IsPLHomeomorphOn f (boundary₀.space ×ˢ Icc (0 : ℝ) 1) collar.space
  splitHomeomorph : ∃ f : E → E, IsPLHomeomorphOn f core.space split.space

namespace SurfaceSplitAlongPolygon

open Classical in
theorem eulerChar_eq [FiniteDimensional ℝ E]
    {source split : Geometry.SimplicialComplex ℝ E}
    [Finite source.faces] [Finite split.faces]
    (h : SurfaceSplitAlongPolygon source split) :
    eulerChar split = eulerChar source := by
  let _ : Finite h.core.faces := h.core_faces_finite.to_subtype
  let _ : Finite h.collar.faces := h.collar_faces_finite.to_subtype
  let _ : Finite h.boundary₀.faces := h.boundary₀_faces_finite.to_subtype
  let _ : Finite h.boundary₁.faces := h.boundary₁_faces_finite.to_subtype
  have hboundary : eulerChar (intersectionComplex h.core h.collar) = 0 := by
    rw [eulerChar_eq_add_of_faces_disjoint_union
      (intersectionComplex h.core h.collar) h.boundary₀ h.boundary₁
      h.core_inter_collar_faces h.boundary_faces_disjoint,
      eulerChar_of_isPLSphere_one h.boundary₀ h.boundary₀_isPLSphere,
      eulerChar_of_isPLSphere_one h.boundary₁ h.boundary₁_isPLSphere, add_zero]
  obtain ⟨f, hf⟩ := h.collarHomeomorph
  have hcollar : eulerChar h.collar = 0 :=
    eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc h.boundary₀ h.collar
      h.boundary₀_isPLSphere zero_le_one hf
  obtain ⟨g, hg⟩ := h.splitHomeomorph
  have hsplit : eulerChar h.core = eulerChar split :=
    eulerChar_eq_of_isPLHomeomorphOn h.core split hg
  have hsource := eulerChar_eq_add_sub_of_faces_union source h.core h.collar h.source_faces
  rw [hcollar, hboundary, add_zero, sub_zero, hsplit] at hsource
  exact hsource.symm

end SurfaceSplitAlongPolygon

structure SurfaceSplitAndCap
    (source split result : Geometry.SimplicialComplex ℝ E)
    extends SurfaceSplitAlongPolygon source split where
  cap₀ : Geometry.SimplicialComplex ℝ E
  cap₁ : Geometry.SimplicialComplex ℝ E
  capBoundary₀ : Geometry.SimplicialComplex ℝ E
  capBoundary₁ : Geometry.SimplicialComplex ℝ E
  cap₀_faces_finite : cap₀.faces.Finite
  cap₁_faces_finite : cap₁.faces.Finite
  capBoundary₀_faces_finite : capBoundary₀.faces.Finite
  capBoundary₁_faces_finite : capBoundary₁.faces.Finite
  result_faces : result.faces = (split.faces ∪ cap₀.faces) ∪ cap₁.faces
  split_inter_cap₀_faces :
    (intersectionComplex split cap₀).faces = capBoundary₀.faces
  split_inter_cap₁_faces :
    (intersectionComplex split cap₁).faces = capBoundary₁.faces
  cap_faces_disjoint : Disjoint cap₀.faces cap₁.faces
  cap₀_isPLBall : IsPLBall 2 cap₀.space
  cap₁_isPLBall : IsPLBall 2 cap₁.space
  capBoundary₀_isPLSphere : IsPLSphere 1 capBoundary₀.space
  capBoundary₁_isPLSphere : IsPLSphere 1 capBoundary₁.space

namespace SurfaceSplitAndCap

open Classical in
theorem eulerChar_eq_add_two [FiniteDimensional ℝ E]
    {source split result : Geometry.SimplicialComplex ℝ E}
    [Finite source.faces] [Finite split.faces] [Finite result.faces]
    (h : SurfaceSplitAndCap source split result) :
    eulerChar result = eulerChar source + 2 := by
  let _ : Finite h.cap₀.faces := h.cap₀_faces_finite.to_subtype
  let _ : Finite h.cap₁.faces := h.cap₁_faces_finite.to_subtype
  let _ : Finite h.capBoundary₀.faces := h.capBoundary₀_faces_finite.to_subtype
  let _ : Finite h.capBoundary₁.faces := h.capBoundary₁_faces_finite.to_subtype
  have hsplitResult : eulerChar split = eulerChar source :=
      h.toSurfaceSplitAlongPolygon.eulerChar_eq
  have hsplit₀ : split.faces ⊆ result.faces := by
    rw [h.result_faces]
    exact fun s hs => Or.inl (Or.inl hs)
  have hcap₀Result : h.cap₀.faces ⊆ result.faces := by
    rw [h.result_faces]
    exact fun s hs => Or.inl (Or.inr hs)
  have hcompat : ∀ s ∈ split.faces, ∀ t ∈ h.cap₀.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact result.inter_subset_convexHull (hsplit₀ hs) (hcap₀Result ht)
  let U := unionComplex split h.cap₀ hcompat
  let _ : Finite U.faces := finite_unionComplex_faces split h.cap₀ hcompat
  have hinter₀ : eulerChar (intersectionComplex split h.cap₀) = 0 := by
    rw [eulerChar_eq_of_faces_eq (intersectionComplex split h.cap₀) h.capBoundary₀
      h.split_inter_cap₀_faces,
      eulerChar_of_isPLSphere_one h.capBoundary₀ h.capBoundary₀_isPLSphere]
  have hcap₀ : eulerChar h.cap₀ = 1 := eulerChar_of_isPLBall h.cap₀ h.cap₀_isPLBall
  have hU : eulerChar U = eulerChar split + 1 := by
    have hU' := eulerChar_eq_add_sub_of_faces_union U split h.cap₀ rfl
    rw [hinter₀, hcap₀, sub_zero] at hU'
    exact hU'
  have hUfaces : U.faces = split.faces ∪ h.cap₀.faces := rfl
  have hinter₁faces :
      (intersectionComplex U h.cap₁).faces = h.capBoundary₁.faces := by
    ext s
    constructor
    · rintro ⟨hs, hs₁⟩
      rw [hUfaces] at hs
      rcases hs with hs | hs
      · have hs' : s ∈ (intersectionComplex split h.cap₁).faces := ⟨hs, hs₁⟩
        rw [h.split_inter_cap₁_faces] at hs'
        exact hs'
      · exact (Set.disjoint_left.mp h.cap_faces_disjoint hs hs₁).elim
    · intro hs
      have hs' : s ∈ (intersectionComplex split h.cap₁).faces := by
        rw [h.split_inter_cap₁_faces]
        exact hs
      exact ⟨by rw [hUfaces]; exact Or.inl hs'.1, hs'.2⟩
  have hinter₁ : eulerChar (intersectionComplex U h.cap₁) = 0 := by
    rw [eulerChar_eq_of_faces_eq (intersectionComplex U h.cap₁) h.capBoundary₁
      hinter₁faces,
      eulerChar_of_isPLSphere_one h.capBoundary₁ h.capBoundary₁_isPLSphere]
  have hcap₁ : eulerChar h.cap₁ = 1 := eulerChar_of_isPLBall h.cap₁ h.cap₁_isPLBall
  have hresultFaces : result.faces = U.faces ∪ h.cap₁.faces := by
    rw [h.result_faces, hUfaces]
  have hresult := eulerChar_eq_add_sub_of_faces_union result U h.cap₁ hresultFaces
  rw [hinter₁, hcap₁, hU, hsplitResult, sub_zero] at hresult
  omega

end SurfaceSplitAndCap

end DifferentialGeometry.Topology.PiecewiseLinear
end
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EulerUnion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPolyhedron.eulerChar_union_add_inter {P Q : Set E}
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (k : Type) [Field k] :
    Homology.eulerChar k (TopCat.of ↥(P ∪ Q)) + Homology.eulerChar k (TopCat.of ↥(P ∩ Q)) =
      Homology.eulerChar k (TopCat.of P) + Homology.eulerChar k (TopCat.of Q) := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hQ.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hTfin, -, hA, hB⟩ := exists_simplicialComplex_space_union K L
  let _ : Finite T.faces := hTfin.to_subtype
  let A := restrict T K.space
  let B := restrict T L.space
  let _ : Finite A.faces := (restrict_faces_finite T K.space).to_subtype
  let _ : Finite B.faces := (restrict_faces_finite T L.space).to_subtype
  have hcompat : ∀ s ∈ A.faces, ∀ t ∈ B.faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
    intro s hs t ht
    exact T.inter_subset_convexHull hs.1 ht.1
  have h := DifferentialGeometry.Topology.PiecewiseLinear.eulerChar_union_add_inter A B hcompat
  rwa [eulerChar_eq_singular (unionComplex A B hcompat) k,
    eulerChar_eq_singular (intersectionComplex A B) k,
    eulerChar_eq_singular A k, eulerChar_eq_singular B k,
    unionComplex_space, intersectionComplex_space A B hcompat,
    hA.space_eq, hB.space_eq, hKspace, hLspace] at h

theorem eulerChar_eq_add_sub_of_space_union (R A B I : Geometry.SimplicialComplex ℝ E)
    [Finite R.faces] [Finite A.faces] [Finite B.faces] [Finite I.faces]
    (hR : R.space = A.space ∪ B.space) (hI : I.space = A.space ∩ B.space) :
    eulerChar R = eulerChar A + eulerChar B - eulerChar I := by
  have h := (isPolyhedron_space A).eulerChar_union_add_inter (isPolyhedron_space B) ℚ
  rw [← hR, ← hI, ← eulerChar_eq_singular R ℚ, ← eulerChar_eq_singular I ℚ,
    ← eulerChar_eq_singular A ℚ, ← eulerChar_eq_singular B ℚ] at h
  omega

theorem IsPolyhedron.eulerChar_union_of_disjoint {P Q : Set E}
    (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) (hdis : Disjoint P Q)
    (k : Type) [Field k] :
    Homology.eulerChar k (TopCat.of ↥(P ∪ Q)) =
      Homology.eulerChar k (TopCat.of P) + Homology.eulerChar k (TopCat.of Q) := by
  let _ : IsEmpty ↥(P ∩ Q) := ⟨fun x => disjoint_left.mp hdis x.property.1 x.property.2⟩
  have h := hP.eulerChar_union_add_inter hQ k
  simpa only [Homology.eulerChar_of_isEmpty, add_zero] using h

theorem eulerChar_eq_add_of_space_disjoint_union
    (R A B : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite A.faces] [Finite B.faces]
    (hR : R.space = A.space ∪ B.space) (hdis : Disjoint A.space B.space) :
    eulerChar R = eulerChar A + eulerChar B := by
  rw [eulerChar_eq_singular R ℚ, eulerChar_eq_singular A ℚ, eulerChar_eq_singular B ℚ, hR]
  exact (isPolyhedron_space A).eulerChar_union_of_disjoint (isPolyhedron_space B) hdis ℚ

theorem eulerChar_eq_add_of_space_union_of_isPLSphere_one
    (R A B : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite A.faces] [Finite B.faces]
    (hR : R.space = A.space ∪ B.space) (hI : IsPLSphere 1 (A.space ∩ B.space)) :
    eulerChar R = eulerChar A + eulerChar B := by
  obtain ⟨I, hIfin, hIspace⟩ := hI.isPolyhedron.exists_simplicialComplex
  let _ : Finite I.faces := hIfin.to_subtype
  have h := eulerChar_eq_add_sub_of_space_union R A B I hR hIspace
  rwa [eulerChar_of_isPLSphere_one I (hIspace.symm ▸ hI), sub_zero] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EulerUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusEuler.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem eulerChar_eq_of_annulus_complement
    (K A R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces] [Finite R.faces]
    {J : Set F} (hJ : IsPLSphere 1 J) {a b : ℝ} (hab : a < b) {ρ : F × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc a b) A.space)
    (hcover : A.space ∪ R.space = K.space)
    (htrace : A.space ∩ R.space = ρ '' (J ×ˢ {a, b})) : eulerChar R = eulerChar K := by
  obtain ⟨L, hLfin, hLspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLSphere 1 L.space := hLspace.symm ▸ hJ
  have hmap : IsPLHomeomorphOn ρ (L.space ×ˢ Icc a b) A.space := hLspace.symm ▸ hρ
  have hAχ := eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc L A hL hab.le hmap
  have hleft : J ×ˢ {a} ⊆ J ×ˢ Icc a b := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, hab.le⟩⟩
  have hright : J ×ˢ {b} ⊆ J ×ˢ Icc a b := fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨hab.le, le_rfl⟩⟩
  have hJ₀ : IsPLSphere 1 (ρ '' (J ×ˢ {a})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const a).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron a) hleft))
  have hJ₁ : IsPLSphere 1 (ρ '' (J ×ˢ {b})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const b).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron b) hright))
  have hdis : Disjoint (ρ '' (J ×ˢ {a})) (ρ '' (J ×ˢ {b})) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    have heq := hρ.bijOn.injOn (hleft hu) (hright hv) (hux.trans hvx.symm)
    exact hab.ne (hu.2.symm.trans ((congrArg Prod.snd heq).trans hv.2))
  obtain ⟨B, hBfin, hBspace⟩ := hJ₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨C, hCfin, hCspace⟩ := hJ₁.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  let _ : Finite C.faces := hCfin.to_subtype
  have hBχ := eulerChar_of_isPLSphere_one B (hBspace.symm ▸ hJ₀)
  have hCχ := eulerChar_of_isPLSphere_one C (hCspace.symm ▸ hJ₁)
  have hends : B.space ∪ C.space = ρ '' (J ×ˢ {a, b}) := by
    rw [hBspace, hCspace, ← image_union, ← prod_union, singleton_union]
  have hχends : Homology.eulerChar ℚ (TopCat.of ↥(ρ '' (J ×ˢ {a, b}))) = 0 := by
    rw [← hends, (isPolyhedron_space B).eulerChar_union_of_disjoint (isPolyhedron_space C)
      (by rwa [hBspace, hCspace]) ℚ, ← eulerChar_eq_singular B ℚ, ← eulerChar_eq_singular C ℚ,
      hBχ, hCχ, add_zero]
  have hχ := (isPolyhedron_space A).eulerChar_union_add_inter (isPolyhedron_space R) ℚ
  rw [hcover, htrace, hχends, ← eulerChar_eq_singular K ℚ,
    ← eulerChar_eq_singular A ℚ, ← eulerChar_eq_singular R ℚ, hAχ] at hχ
  omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ManifoldCapping.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isCombinatorialManifold_union_ball
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {D : Set E} {r : (Fin (n + 2) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D)
    (hmeet : K.space ∩ D = r '' stdSimplexBoundary (n + 1))
    (hboundary : (boundaryComplex (n + 1) K).space = r '' stdSimplexBoundary (n + 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifold (n + 1) R ∧ R.space = K.space ∪ D := by
  have hD : IsPLBall (n + 1) D := ⟨r, hr⟩
  obtain ⟨L, hLfin, hLspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall (n + 1) L.space := hLspace.symm ▸ hD
  have hrL : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) L.space := hLspace.symm ▸ hr
  have hLboundary : (boundaryComplex (n + 1) L).space = r '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L hrL,
      simplexBoundary_stdVertices_space]
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_isCombinatorialManifold_space_union K L hK
    hL.isCombinatorialManifoldWithBoundary
    (by rw [hLspace, hmeet, hboundary]) (by rw [hLspace, hmeet, hLboundary])
  exact ⟨R, hRfin, hR, hRspace.trans (congrArg (K.space ∪ ·) hLspace)⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_isCombinatorialManifold_union_ball_pair
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin (n + 2) → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : K.space ∩ D₀ = r₀ '' stdSimplexBoundary (n + 1))
    (hmeet₁ : K.space ∩ D₁ = r₁ '' stdSimplexBoundary (n + 1))
    (hboundary : (boundaryComplex (n + 1) K).space =
      r₀ '' stdSimplexBoundary (n + 1) ∪ r₁ '' stdSimplexBoundary (n + 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifold (n + 1) R ∧ R.space = K.space ∪ D₀ ∪ D₁ := by
  have hball₀ : IsPLBall (n + 1) D₀ := ⟨r₀, hr₀⟩
  have hball₁ : IsPLBall (n + 1) D₁ := ⟨r₁, hr₁⟩
  obtain ⟨A, hAfin, hAspace⟩ := hball₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := hball₁.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hA : IsPLBall (n + 1) A.space := hAspace.symm ▸ hball₀
  have hB : IsPLBall (n + 1) B.space := hBspace.symm ▸ hball₁
  have hAbd : (boundaryComplex (n + 1) A).space = r₀ '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A (hAspace.symm ▸ hr₀),
      simplexBoundary_stdVertices_space]
  have hBbd : (boundaryComplex (n + 1) B).space = r₁ '' stdSimplexBoundary (n + 1) := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex B (hBspace.symm ▸ hr₁),
      simplexBoundary_stdVertices_space]
  obtain ⟨L, hLfin, hL, hLspace, hLbd⟩ :=
    hA.isCombinatorialManifoldWithBoundary.exists_space_disjoint_union A B
      hB.isCombinatorialManifoldWithBoundary (by rwa [hAspace, hBspace])
  let _ : Finite L.faces := hLfin.to_subtype
  have hmeet : K.space ∩ L.space =
      r₀ '' stdSimplexBoundary (n + 1) ∪ r₁ '' stdSimplexBoundary (n + 1) := by
    rw [hLspace, hAspace, hBspace, inter_union_distrib_left, hmeet₀, hmeet₁]
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_isCombinatorialManifold_space_union K L hK hL
    (hmeet.trans hboundary.symm) (by rw [hmeet, hLbd, hAbd, hBbd])
  exact ⟨R, hRfin, hR, by rw [hRspace, hLspace, hAspace, hBspace, union_assoc]⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ManifoldCapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceBoundaryCapping.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_of_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : K.space ∩ D = r '' stdSimplexBoundary 2)
    (hboundary : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifold 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K + 1 ∧ R.space = K.space ∪ D := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hJ : IsPLSphere 1 (r '' stdSimplexBoundary 2) := hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifold_union_ball K hr hmeet hboundary
  let _ : Finite R.faces := hRfin.to_subtype
  have hRc : IsConnected R.space := by
    rw [hRspace]
    exact IsConnected.union (hmeet.symm ▸ hJ.nonempty) hconn hD.isConnected
  obtain ⟨A, hAfin, hAspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hAχ := eulerChar_of_isPLBall A (hAspace.symm ▸ hD)
  have hRχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one R K A
    (by rw [hRspace, hAspace]) (by rw [hAspace, hmeet]; exact hJ)
  exact ⟨R, hRfin, hR, hRc, by omega, hRspace⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_of_disk_pair
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsConnected K.space)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : K.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : K.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hboundary : (boundaryComplex 2 K).space =
      r₀ '' stdSimplexBoundary 2 ∪ r₁ '' stdSimplexBoundary 2) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifold 2 R ∧ IsConnected R.space ∧
      eulerChar R = eulerChar K + 2 ∧ R.space = K.space ∪ D₀ ∪ D₁ := by
  have hD₀ : IsPLBall 2 D₀ := ⟨r₀, hr₀⟩
  have hD₁ : IsPLBall 2 D₁ := ⟨r₁, hr₁⟩
  have hJ₀ : IsPLSphere 1 (r₀ '' stdSimplexBoundary 2) := hr₀.isPLSphere_image_stdSimplexBoundary
  have hJ₁ : IsPLSphere 1 (r₁ '' stdSimplexBoundary 2) := hr₁.isPLSphere_image_stdSimplexBoundary
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifold_union_ball_pair K hr₀ hr₁ hdis hmeet₀ hmeet₁ hboundary
  let _ : Finite R.faces := hRfin.to_subtype
  have hinter : (K.space ∪ D₀) ∩ D₁ = r₁ '' stdSimplexBoundary 2 := by
    rw [union_inter_distrib_right, hmeet₁, hdis.inter_eq, union_empty]
  have hRc : IsConnected R.space := by
    rw [hRspace]
    exact IsConnected.union (hinter.symm ▸ hJ₁.nonempty)
      (IsConnected.union (hmeet₀.symm ▸ hJ₀.nonempty) hconn hD₀.isConnected) hD₁.isConnected
  obtain ⟨A, hAfin, hAspace⟩ := hD₀.isPolyhedron.exists_simplicialComplex
  obtain ⟨B, hBfin, hBspace⟩ := hD₁.isPolyhedron.exists_simplicialComplex
  obtain ⟨P, hPfin, hPspace⟩ :=
    ((isPolyhedron_space K).union hD₀.isPolyhedron).exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  let _ : Finite P.faces := hPfin.to_subtype
  have hAχ := eulerChar_of_isPLBall A (hAspace.symm ▸ hD₀)
  have hBχ := eulerChar_of_isPLBall B (hBspace.symm ▸ hD₁)
  have hPχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one P K A
    (by rw [hPspace, hAspace]) (by rw [hAspace, hmeet₀]; exact hJ₀)
  have hRχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one R P B
    (by rw [hRspace, hPspace, hBspace]) (by rw [hPspace, hBspace, hinter]; exact hJ₁)
  exact ⟨R, hRfin, hR, hRc, by omega, hRspace⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_closed_pair_of_disks
    (A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hAc : IsConnected A.space) (hBc : IsConnected B.space) (hAB : Disjoint A.space B.space)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : (A.space ∪ B.space) ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : (A.space ∪ B.space) ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hboundary₀ : (boundaryComplex 2 A).space = r₀ '' stdSimplexBoundary 2)
    (hboundary₁ : (boundaryComplex 2 B).space = r₁ '' stdSimplexBoundary 2) :
    ∃ (P Q : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite) (hQfin : Q.faces.Finite),
      letI := hPfin.to_subtype
      letI := hQfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsCombinatorialManifold 2 Q ∧
      IsConnected P.space ∧ IsConnected Q.space ∧ Disjoint P.space Q.space ∧
      eulerChar P + eulerChar Q = eulerChar A + eulerChar B + 2 ∧
      P.space = A.space ∪ D₀ ∧ Q.space = B.space ∪ D₁ := by
  have hJ₀A : r₀ '' stdSimplexBoundary 2 ⊆ A.space :=
    hboundary₀.symm.subset.trans (boundaryComplex_space_subset 2 A)
  have hJ₁B : r₁ '' stdSimplexBoundary 2 ⊆ B.space :=
    hboundary₁.symm.subset.trans (boundaryComplex_space_subset 2 B)
  have hAD : A.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₀.subset ⟨Or.inl hx.1, hx.2⟩)
      (fun _ hx => ⟨hJ₀A hx, (hmeet₀.symm.subset hx).2⟩)
  have hBD : B.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₁.subset ⟨Or.inr hx.1, hx.2⟩)
      (fun _ hx => ⟨hJ₁B hx, (hmeet₁.symm.subset hx).2⟩)
  obtain ⟨P, hPfin, hP, hPc, hPχ, hPspace⟩ :=
    hA.exists_closed_of_disk A hAc hr₀ hAD hboundary₀
  obtain ⟨Q, hQfin, hQ, hQc, hQχ, hQspace⟩ :=
    hB.exists_closed_of_disk B hBc hr₁ hBD hboundary₁
  let _ : Finite P.faces := hPfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  refine ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, ?_, by omega, hPspace, hQspace⟩
  rw [hPspace, hQspace]
  apply disjoint_left.mpr
  rintro x (hxA | hxD₀) (hxB | hxD₁)
  · exact disjoint_left.mp hAB hxA hxB
  · exact disjoint_left.mp hAB hxA (hJ₁B (hmeet₁.subset ⟨Or.inl hxA, hxD₁⟩))
  · exact disjoint_left.mp hAB (hJ₀A (hmeet₀.subset ⟨Or.inr hxB, hxD₀⟩)) hxB
  · exact disjoint_left.mp hdis hxD₀ hxD₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceBoundaryCapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCapping.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCombinatorialManifold.exists_capped_annulus_complement
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3)
    (hR : IsCombinatorialManifoldWithBoundary 2 R) (hRc : IsConnected R.space)
    {J : Set F} (hJ : IsPLSphere 1 J) {a b : ℝ} (hab : a < b)
    {W : Set E} {ρ : F × ℝ → E} (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc a b) W)
    (hcover : W ∪ R.space = K.space) (htrace : W ∩ R.space = ρ '' (J ×ˢ {a, b}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {a, b}))
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {a}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {b})) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      eulerChar P = eulerChar K + 2 ∧
      Homology.bettiOne P.space + 2 = Homology.bettiOne K.space ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      P.space = R.space ∪ D₀ ∪ D₁ := by
  have hW : IsPolyhedron W := hρ.image_eq ▸
    (hJ.isPolyhedron.prod (isPLBall_Icc hab).isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨A, hAfin, hAspace⟩ := hW.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hRχ : eulerChar R = eulerChar K :=
    eulerChar_eq_of_annulus_complement K A R hJ hab (hAspace.symm ▸ hρ)
      (by rwa [hAspace]) (by rwa [hAspace])
  have hRbd : (boundaryComplex 2 R).space =
      r₀ '' stdSimplexBoundary 2 ∪ r₁ '' stdSimplexBoundary 2 := by
    rw [hboundary, hbd₀, hbd₁, ← image_union, ← prod_union, singleton_union]
  obtain ⟨P, hPfin, hP, hPc, hPχ, hPspace⟩ :=
    hR.exists_closed_of_disk_pair R hRc hr₀ hr₁ hdis hmeet₀ hmeet₁ hRbd
  let _ : Finite P.faces := hPfin.to_subtype
  have hPo := hP.isOrientable_of_finrank_eq_three P hdim hPc
  have hKo := hK.isOrientable_of_finrank_eq_three K hdim hKc
  have hχK := hK.eulerChar_eq_two_sub_bettiOne_of_isOrientable K hKc hKo
  have hχP := hP.eulerChar_eq_two_sub_bettiOne_of_isOrientable P hPc hPo
  exact ⟨P, hPfin, hP, hPc, hPo, by omega, by omega, by omega, hPspace⟩

open Classical in
theorem IsCombinatorialManifold.exists_capped_pair_of_separating_essential_annulus
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    {J W : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hsep : ¬ IsPreconnected (K.space \ J))
    (hnon : ¬ (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)).Nullhomotopic)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(1 : ℝ)})) :
    ∃ (P Q : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite) (hQfin : Q.faces.Finite),
      letI := hPfin.to_subtype
      letI := hQfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsCombinatorialManifold 2 Q ∧
      IsConnected P.space ∧ IsConnected Q.space ∧ IsOrientable 2 P ∧ IsOrientable 2 Q ∧
      ¬ IsPLSphere 2 P.space ∧ ¬ IsPLSphere 2 Q.space ∧ Disjoint P.space Q.space ∧
      eulerChar P + eulerChar Q = eulerChar K + 2 ∧
      Homology.bettiOne P.space + Homology.bettiOne Q.space = Homology.bettiOne K.space ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      Homology.bettiOne Q.space < Homology.bettiOne K.space ∧
      P.space ∪ Q.space = R.space ∪ D₀ ∪ D₁ := by
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAc, hBc, hAB, hABcover, hAbd, hBbd⟩ :=
    hR.exists_component_pair_of_separating_annulus K R hKc.isPreconnected hJ hρ hzero
      hWnhds hcover htrace hboundary hsep
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hAboundary : (boundaryComplex 2 A).space = r₀ '' stdSimplexBoundary 2 :=
    hAbd.trans hbd₀.symm
  have hBboundary : (boundaryComplex 2 B).space = r₁ '' stdSimplexBoundary 2 :=
    hBbd.trans hbd₁.symm
  obtain ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPQ, hχ, hPspace, hQspace⟩ :=
    hA.exists_closed_pair_of_disks A B hB hAc hBc hAB hr₀ hr₁ hdis
      (by rwa [hABcover]) (by rwa [hABcover]) hAboundary hBboundary
  let _ : Finite P.faces := hPfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hAR : A.space ⊆ R.space := subset_union_left.trans hABcover.subset
  have hBR : B.space ⊆ R.space := subset_union_right.trans hABcover.subset
  have hRK : R.space ⊆ K.space := subset_union_right.trans hcover.subset
  have hAD : A.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₀.subset ⟨hAR hx.1, hx.2⟩)
      (fun _ hx => ⟨boundaryComplex_space_subset 2 A (hAboundary.symm.subset hx),
        (hmeet₀.symm.subset hx).2⟩)
  have hBD : B.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 :=
    Subset.antisymm (fun _ hx => hmeet₁.subset ⟨hBR hx.1, hx.2⟩)
      (fun _ hx => ⟨boundaryComplex_space_subset 2 B (hBboundary.symm.subset hx),
        (hmeet₁.symm.subset hx).2⟩)
  have hnonsphere (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
      {D : Set E} {r : (Fin 3 → ℝ) → E}
      (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
      (hMD : M.space ∩ D = r '' stdSimplexBoundary 2) (hMK : M.space ⊆ K.space)
      {t : ℝ} (ht : t = -1 ∨ t = 1)
      (hbd : r '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {t})) :
      ¬ IsPLSphere 2 (M.space ∪ D) := by
    intro hSphere
    let σ : E × ℝ → E := fun z => ρ (z.1, t * z.2)
    have hdom : MapsTo (fun z : E × ℝ => (z.1, t * z.2))
        (J ×ˢ Icc (0 : ℝ) 1) (J ×ˢ Icc (-1 : ℝ) 1) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      rcases ht with rfl | rfl <;> constructor <;> nlinarith [hz.2.1, hz.2.2]
    have hσ : ContinuousOn σ (J ×ˢ Icc (0 : ℝ) 1) :=
      hρ.isPiecewiseAffineOn.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn hdom
    have hσK : MapsTo σ (J ×ˢ Icc (0 : ℝ) 1) K.space :=
      fun _ hz => hcover.subset (Or.inl (hρ.bijOn.mapsTo (hdom hz)))
    have hσzero : ∀ x ∈ J, σ (x, 0) = x := by
      intro x hx
      simpa only [σ, mul_zero] using hzero x hx
    have hσone : ∀ x ∈ J, σ (x, 1) ∈ M.space := by
      intro x hx
      exact (hMD.symm.subset (hbd.symm.subset
        ⟨(x, t), ⟨hx, rfl⟩, by simp only [σ, mul_one]⟩)).1
    exact hnon (hSphere.nullhomotopic_inclusion_of_cylinder_into_complement hr hMD
      (isPolyhedron_space M).isPLHomeomorphOn_id hMK hJK hσ hσK hσzero hσone)
  have hPsphere : ¬ IsPLSphere 2 P.space := by
    rw [hPspace]
    exact hnonsphere A hr₀ hAD (hAR.trans hRK) (Or.inl rfl) hbd₀
  have hQsphere : ¬ IsPLSphere 2 Q.space := by
    rw [hQspace]
    exact hnonsphere B hr₁ hBD (hBR.trans hRK) (Or.inr rfl) hbd₁
  have hW : IsPolyhedron W := hρ.image_eq ▸
    (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  obtain ⟨L, hLfin, hLspace⟩ := hW.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hRχ := eulerChar_eq_of_annulus_complement K L R hJ
    (by norm_num : (-1 : ℝ) < 1) (hLspace.symm ▸ hρ)
    (by rwa [hLspace]) (by rwa [hLspace])
  have hABχ := eulerChar_eq_add_of_space_disjoint_union R A B hABcover.symm hAB
  have hsumχ : eulerChar P + eulerChar Q = eulerChar K + 2 := by omega
  have hKo := hK.isOrientable_of_finrank_eq_three K hdim hKc
  have hPo := hP.isOrientable_of_finrank_eq_three P hdim hPc
  have hQo := hQ.isOrientable_of_finrank_eq_three Q hdim hQc
  have hχK := hK.eulerChar_eq_two_sub_bettiOne_of_isOrientable K hKc hKo
  have hχP := hP.eulerChar_eq_two_sub_bettiOne_of_isOrientable P hPc hPo
  have hχQ := hQ.eulerChar_eq_two_sub_bettiOne_of_isOrientable Q hQc hQo
  have hsum : Homology.bettiOne P.space + Homology.bettiOne Q.space =
      Homology.bettiOne K.space := by omega
  have hPpos := hP.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two P hPc hPo
    (fun h => hPsphere (hP.isPLSphere_two_of_faceEulerChar_eq_two P hPc h))
  have hQpos := hQ.bettiOne_pos_of_isOrientable_of_eulerChar_ne_two Q hQc hQo
    (fun h => hQsphere (hQ.isPLSphere_two_of_faceEulerChar_eq_two Q hQc h))
  refine ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPo, hQo, hPsphere, hQsphere,
    hPQ, hsumχ, hsum, by omega, by omega, ?_⟩
  rw [hPspace, hQspace, ← hABcover]
  ext x
  simp only [mem_union]
  tauto

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCapping.lean ======
