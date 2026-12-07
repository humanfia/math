-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/FreeLoopFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/NullhomotopyNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompression.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompressionSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.PiecewiseLinear.DiskFilling
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Submission.DG.Topology.PiecewiseLinear.SeparatingSurface
import Submission.DG.Topology.PiecewiseLinear.TwoSidedNeighborhood
import Submission.DG.Topology.FundamentalGroup.SimplyConnected
import Submission.DG.Topology.Connected.SeparatingComponent
import Submission.DG.Topology.Connected.ClosedCover
import Submission.DG.Topology.PiecewiseLinear.SurfaceSimplyConnected
import Submission.DG.Topology.PiecewiseLinear.AnnulusCapping
import Submission.DG.Topology.Homotopy.FreeLoopNullhomotopy
import Submission.DG.Topology.PiecewiseLinear.SurfaceCappingSeparation
import Submission.DG.Topology.PiecewiseLinear.AnnulusComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FreeLoopFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.exists_isPiecewiseAffineOn_filling_freeLoop_homotopic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U) [SimplyConnectedSpace U]
    (γ : freeLoop L.space) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPiecewiseAffineOn g P ∧ MapsTo g P U ∧
      ∃ (b : C(frontier P, L.space)) (e : loopCircle ≃ₜ frontier P),
        (∀ z : frontier P, g z = (b z : E)) ∧
        γ.Homotopic (b.comp (e : C(loopCircle, frontier P))) := by
  obtain ⟨J, hJfin, hJspace⟩ := hP.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  let _ : Finite J.faces := hJfin.to_subtype
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hP.isPLSphere_frontier
  let eJ : loopCircle ≃ₜ J.space := e.trans (Homeomorph.setCongr hJspace.symm)
  obtain ⟨f, hf, hfmap, hhom⟩ :=
    exists_isPiecewiseAffineOn_freeLoop_homotopic J L eJ γ zero_lt_one
  have hfbd : IsPiecewiseAffineOn f (frontier P) := hJspace ▸ hf
  have hfbdmap : MapsTo f (frontier P) L.space := hJspace ▸ hfmap
  let b : C(frontier P, L.space) :=
    ⟨fun z => ⟨f z, hfbdmap z.property⟩, hfbd.continuousOn.domRestrict.subtype_mk _⟩
  obtain ⟨g, hg, hgf, hgmap⟩ := hP.exists_isPiecewiseAffineOn_extension hU hfbd
    (fun z hz => hLU (hfbdmap hz))
  refine ⟨g, hg, hgmap, b, e, fun z => hgf z.property, ?_⟩
  exact hhom

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FreeLoopFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/NullhomotopyNeighborhood.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_neighborhood_fundamentalGroup_map_eq_one {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (x : S) (g : FundamentalGroup S x)
    (hg : FundamentalGroup.map (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ :
      C(S, U)) x g = 1) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 := by
  obtain ⟨g⟩ := g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  replace hg := congrArg FundamentalGroup.toPath hg
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSU)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSU x)) at hg
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hg
  let C : Set E := S ∪ range (fun t : unitInterval × unitInterval => (H t : E))
  have hC : IsCompact C := hS.union
    (isCompact_range (continuous_subtype_val.comp H.continuous))
  have hCU : C ⊆ U := by
    rintro y (hy | ⟨t, rfl⟩)
    · exact hSU hy
    · exact (H t).property
  obtain ⟨N, hNfin, hN, hCN, hNU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  refine ⟨N, hNfin, hN, (subset_union_left : S ⊆ C).trans hCN, hNU, ?_⟩
  intro hSN
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSN)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSN x))
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun t => ⟨(H t : E), interior_subset (hCN (Or.inr ⟨t, rfl⟩))⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun t => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.apply_zero t))
    map_one_left := fun t => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.apply_one t))
    prop' := fun t y hy => Subtype.ext
      (congrArg (fun z : U => (z : E)) (H.eq_fst t hy))
  }⟩

theorem exists_connected_neighborhood_fundamentalGroup_map_eq_one {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hconn : IsConnected S) (hU : IsOpen U) (hSU : S ⊆ U)
    (x : S) (g : FundamentalGroup S x)
    (hg : FundamentalGroup.map (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ :
      C(S, U)) x g = 1) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧ IsConnected N.space ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 := by
  obtain ⟨g⟩ := g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  replace hg := congrArg FundamentalGroup.toPath hg
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSU)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSU x)) at hg
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact hg
  let f : unitInterval × unitInterval → E := fun t => (H t : E)
  have hf : Continuous f := continuous_subtype_val.comp H.continuous
  let C := S ∪ range f
  have hC : IsCompact C := hS.union (isCompact_range hf)
  have hCc : IsConnected C := hconn.union (by
    refine ⟨(p 0).val, (p 0).property, (0, 0), ?_⟩
    exact congrArg (fun z : U => z.val) (H.apply_zero 0)) (isConnected_range hf)
  have hCU : C ⊆ U := by
    rintro y (hy | ⟨t, rfl⟩)
    · exact hSU hy
    · exact (H t).property
  obtain ⟨M, hMfin, hM, hCM, _⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  let _ : Finite M.faces := hMfin.to_subtype
  obtain ⟨N, hNfin, hN, hNc, _, hNU, hCN⟩ :=
    hM.exists_connected_neighborhood hC hCc (hCM.trans interior_subset)
      (mem_nhdsSetWithin.mpr ⟨U, hU, hCU, inter_subset_left⟩)
  have hCNint : C ⊆ interior N.space := by
    intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    have h := hCN y hy
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hCM hy))] at h
  refine ⟨N, hNfin, hN, hNc, subset_union_left.trans hCNint, hNU, ?_⟩
  intro hSN
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk (p.map (continuous_inclusion hSN)) =
    Path.Homotopic.Quotient.mk (Path.refl (Set.inclusion hSN x))
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun t => ⟨f t, interior_subset (hCNint (Or.inr ⟨t, rfl⟩))⟩
    continuous_toFun := hf.subtype_mk _
    map_zero_left := fun t => Subtype.ext
      (congrArg (fun z : U => z.val) (H.apply_zero t))
    map_one_left := fun t => Subtype.ext
      (congrArg (fun z : U => z.val) (H.apply_one t))
    prop' := fun t y hy => Subtype.ext
      (congrArg (fun z : U => z.val) (H.eq_fst t hy)) }⟩

theorem exists_neighborhood_fundamentalGroup_map_eq_one_of_simplyConnectedSpace {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {S U : Set E}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) [SimplyConnectedSpace U]
    (x : S) (g : FundamentalGroup S x) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      S ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∀ hSN : S ⊆ N.space,
        FundamentalGroup.map (⟨Set.inclusion hSN, continuous_inclusion hSN⟩ :
          C(S, N.space)) x g = 1 :=
  exists_neighborhood_fundamentalGroup_map_eq_one hdim hS hU hSU x g
    (Subsingleton.elim _ _)

theorem exists_neighborhood_isPiecewiseAffineOn_filling {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    {U : Set E} (hU : IsOpen U) (hLU : L.space ⊆ U) [SimplyConnectedSpace U]
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsPLBall 2 P) (γ : freeLoop L.space) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      L.space ⊆ interior N.space ∧ N.space ⊆ U ∧
      ∃ f : EuclideanSpace ℝ (Fin 2) → E,
        IsPiecewiseAffineOn f P ∧ MapsTo f P (interior N.space) ∧
        ∃ (b : C(frontier P, L.space)) (e : loopCircle ≃ₜ frontier P),
          (∀ z : frontier P, f z = (b z : E)) ∧
          γ.Homotopic (b.comp (e : C(loopCircle, frontier P))) := by
  obtain ⟨f, hf, hfU, b, e, htrace, hhom⟩ :=
    hP.exists_isPiecewiseAffineOn_filling_freeLoop_homotopic L hU hLU γ
  have hC : IsCompact (L.space ∪ f '' P) :=
    (isPolyhedron_space L).isCompact.union (hP.isPolyhedron.isCompact.image_of_continuousOn
      hf.continuousOn)
  have hCU : L.space ∪ f '' P ⊆ U := union_subset hLU hfU.image_subset
  obtain ⟨N, hNfin, hN, hCN, hNU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hC hU hCU
  exact ⟨N, hNfin, hN, subset_union_left.trans hCN, hNU, f, hf,
    fun z hz => hCN (Or.inr (mem_image_of_mem f hz)), b, e, htrace, hhom⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/NullhomotopyNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompression.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_connected_neighborhood_nontrivial_fundamentalGroup_kernel
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space)
    (hnot : ¬ IsPLSphere 2 L.space) {U : Set E} (hU : IsOpen U)
    (hLU : L.space ⊆ U) [SimplyConnectedSpace U] (x : L.space) :
    ∃ g : FundamentalGroup L.space x, g ≠ 1 ∧
      ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
        IsCombinatorialManifoldWithBoundary (n + 1) N ∧ IsConnected N.space ∧ N.space ⊆ U ∧
        L.space ⊆ N.space \ (boundaryComplex (n + 1) N).space ∧
        ∀ hLN : L.space ⊆ N.space,
          FundamentalGroup.map (⟨Set.inclusion hLN, continuous_inclusion hLN⟩ :
            C(L.space, N.space)) x g = 1 := by
  let _ : PathConnectedSpace L.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace L hconn)
  have hnot' : ¬ SimplyConnectedSpace L.space := by
    intro h
    let _ := h
    exact hnot (hL.isPLSphere_two_of_simplyConnectedSpace L)
  obtain ⟨g, hg⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace hnot' x
  obtain ⟨N, hNfin, hN, hNc, hLN, hNU, hmap⟩ :=
    exists_connected_neighborhood_fundamentalGroup_map_eq_one
      hdim (isPolyhedron_space L).isCompact hconn hU hLU x g (Subsingleton.elim _ _)
  let _ := hNfin.to_subtype
  refine ⟨g, hg, N, hNfin, hN, hNc, hNU, ?_, hmap⟩
  intro y hy
  refine ⟨interior_subset (hLN hy), ?_⟩
  rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
  exact fun hfront => hfront.2 (hLN hy)

open Classical in
theorem IsCombinatorialManifold.exists_neighborhood_nontrivial_fundamentalGroup_kernel
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space)
    (hnot : ¬ IsPLSphere 2 L.space) {U : Set E} (hU : IsOpen U)
    (hLU : L.space ⊆ U) [SimplyConnectedSpace U] (x : L.space) :
    ∃ g : FundamentalGroup L.space x, g ≠ 1 ∧
      ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
        IsCombinatorialManifoldWithBoundary (n + 1) N ∧ N.space ⊆ U ∧
        L.space ⊆ N.space \ (boundaryComplex (n + 1) N).space ∧
        ∀ hLN : L.space ⊆ N.space,
          FundamentalGroup.map (⟨Set.inclusion hLN, continuous_inclusion hLN⟩ :
            C(L.space, N.space)) x g = 1 := by
  obtain ⟨g, hg, N, hNfin, hN, _, hNU, hLN, hmap⟩ :=
    hL.exists_connected_neighborhood_nontrivial_fundamentalGroup_kernel
      hdim L hconn hnot hU hLU x
  exact ⟨g, hg, N, hNfin, hN, hNU, hLN, hmap⟩

theorem IsCombinatorialManifold.exists_essential_singular_disk_in_neighborhood
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 2 L) (hconn : IsConnected L.space)
    (hnot : ¬ IsPLSphere 2 L.space) {U : Set E} (hU : IsOpen U)
    (hLU : L.space ⊆ U) [SimplyConnectedSpace U] (x : L.space) :
    ∃ p : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ≠ 1 ∧
      ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
        IsCombinatorialManifoldWithBoundary (n + 1) N ∧
        L.space ⊆ interior N.space ∧ N.space ⊆ U ∧
        (∀ hLN : L.space ⊆ N.space,
          FundamentalGroup.map (⟨Set.inclusion hLN, continuous_inclusion hLN⟩ :
            C(L.space, N.space)) x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1) ∧
        ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → E),
          IsPLBall 2 P ∧ IsPiecewiseAffineOn f P ∧ MapsTo f P (interior N.space) ∧
          ∃ (b : C(frontier P, L.space)) (e : loopCircle ≃ₜ frontier P),
            (∀ z : frontier P, f z = (b z : E)) ∧
            (pathToCircle p).Homotopic (b.comp (e : C(loopCircle, frontier P))) ∧
            ¬ b.Nullhomotopic := by
  obtain ⟨g, hg, -⟩ := hL.exists_neighborhood_nontrivial_fundamentalGroup_kernel
    hdim L hconn hnot hU hLU x
  obtain ⟨g⟩ := g
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let a : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let C := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have ha : IsPLHomeomorphOn a C (a '' C) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isPLBall_unit_square.isPolyhedron
      ((isPiecewiseAffineOn_of_affine a.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        isPLBall_unit_square.isPolyhedron (subset_univ _)) a.injective.injOn.bijOn_image
  have hP : IsPLBall 2 (a '' C) := isPLBall_unit_square.of_isPLHomeomorphOn ha
  obtain ⟨N, hNfin, hN, hLN, hNU, f, hf, hfN, b, e, htrace, hhom⟩ :=
    exists_neighborhood_isPiecewiseAffineOn_filling hdim L hU hLU hP (pathToCircle p)
  have hnon : ¬ b.Nullhomotopic := by
    intro hb
    have hnull := FreeLoop.nullhomotopic_of_homotopic hhom.symm (hb.comp_left
      (e : C(loopCircle, frontier (a '' C))))
    exact hg (CategoryTheory.End.ext
      (Path.Homotopic.Quotient.eq.mpr ((pathToCircle_nullhomotopic_iff p).mp hnull)))
  refine ⟨p, hg, N, hNfin, hN, hLN, hNU, ?_, a '' C, f, hP, hf, hfN,
    b, e, htrace, hhom, hnon⟩
  intro hLN'
  let i : C(L.space, N.space) := ⟨Set.inclusion hLN', continuous_inclusion hLN'⟩
  let F : C(a '' C, N.space) :=
    ⟨fun z => ⟨f z, interior_subset (hfN z.property)⟩, hf.continuousOn.domRestrict.subtype_mk _⟩
  let j : C(frontier (a '' C), a '' C) :=
    ⟨Set.inclusion hP.isPolyhedron.isClosed.frontier_subset, continuous_inclusion _⟩
  have hboundary : i.comp b = F.comp j := by
    ext z
    exact (htrace z).symm
  let _ := hP.contractibleSpace
  have hb : (i.comp b).Nullhomotopic := by
    rw [hboundary]
    exact ((id_nullhomotopic (a '' C)).comp_right F).comp_left j
  have hnull := FreeLoop.nullhomotopic_of_homotopic
    ((ContinuousMap.Homotopic.refl i).comp hhom).symm
    (by simpa only [ContinuousMap.comp_assoc] using
      (hb.comp_left (e : C(loopCircle, frontier (a '' C)))))
  rw [← pathToCircle_natural i x p] at hnull
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.eq.mpr
    ((pathToCircle_nullhomotopic_iff (p.map i.continuous)).mp hnull)

open Classical in
theorem IsCombinatorialManifold.exists_separating_component_bettiOne_lt_of_annulus_capping
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    {J W : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hnon : ¬ (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)).Nullhomotopic)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(1 : ℝ)}))
    {H T : Set E} (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : Separates (R.space ∪ D₀ ∪ D₁) H T) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ R.space ∪ D₀ ∪ D₁ ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space ∧
      ∀ x ∈ P.space, connectedComponentIn (R.space ∪ D₀ ∪ D₁) x = P.space := by
  by_cases hcircle : IsPreconnected (K.space \ J)
  · have hRc := Topology.isConnected_complement_of_bicollar hJ.isConnected
      hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
      (by rwa [union_comm]) (by rwa [inter_comm])
      hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hcircle
    obtain ⟨P, hPfin, hP, hPc, hPo, -, -, hβ, hPspace⟩ :=
      hK.exists_capped_annulus_complement K R hKc hdim hR hRc hJ
        (by norm_num : (-1 : ℝ) < 1) hρ hcover htrace hboundary
        hr₀ hr₁ hdis hmeet₀ hmeet₁ hbd₀ hbd₁
    let _ : Finite P.faces := hPfin.to_subtype
    refine ⟨P, hPfin, hP, hPc, hPo, hP.isTwoSided P hdim hPc,
      hPspace.subset, hPspace.symm ▸ hsep, hβ, ?_⟩
    intro x hx
    rw [← hPspace]
    exact hPc.isPreconnected.connectedComponentIn hx
  · obtain ⟨P, Q, hPfin, hQfin, hP, hQ, hPc, hQc, hPo, hQo, -, -, hPQ, -, -, hPβ, hQβ,
        hPQspace⟩ := hK.exists_capped_pair_of_separating_essential_annulus K R hKc hdim hR
      hJ hJK hρ hzero hWnhds hcover htrace hboundary hcircle hnon
      hr₀ hr₁ hdis hmeet₀ hmeet₁ hbd₀ hbd₁
    let _ : Finite P.faces := hPfin.to_subtype
    let _ : Finite Q.faces := hQfin.to_subtype
    have hcomponent {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
        (hc : IsPreconnected A) (hd : Disjoint A B) {x : E} (hx : x ∈ A) :
        connectedComponentIn (A ∪ B) x = A := by
      have hsdiff : A \ B = A := sdiff_eq_left.mpr hd
      have h := connectedComponentIn_sdiff_inter_eq_sdiff hA hB
        (hsdiff.symm ▸ hc) ⟨hx, disjoint_left.mp hd hx⟩
      simpa only [hd.inter_eq, sdiff_empty, hsdiff] using h
    rcases phragmen_brouwer (isPolyhedron_space P).isClosed (isPolyhedron_space Q).isClosed
      hPQ hH hT (hPQspace.symm ▸ hsep) with hPsep | hQsep
    · refine ⟨P, hPfin, hP, hPc, hPo, hP.isTwoSided P hdim hPc,
        subset_union_left.trans hPQspace.subset, hPsep, hPβ, ?_⟩
      intro x hx
      rw [← hPQspace]
      exact hcomponent (isPolyhedron_space P).isClosed (isPolyhedron_space Q).isClosed
        hPc.isPreconnected hPQ hx
    · refine ⟨Q, hQfin, hQ, hQc, hQo, hQ.isTwoSided Q hdim hQc,
        subset_union_right.trans hPQspace.subset, hQsep, hQβ, ?_⟩
      intro x hx
      rw [← hPQspace, union_comm]
      exact hcomponent (isPolyhedron_space Q).isClosed (isPolyhedron_space P).isClosed
        hQc.isPreconnected hPQ.symm hx

open Classical in
theorem IsCombinatorialManifold.exists_separating_surface_bettiOne_lt_of_annulus_capping
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hdim : Module.finrank ℝ E = 3) (hR : IsCombinatorialManifoldWithBoundary 2 R)
    {J W : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWnhds : W ∈ 𝓝ˢ[K.space] J)
    (hcover : W ∪ R.space = K.space)
    (htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hboundary : (boundaryComplex 2 R).space = ρ '' (J ×ˢ {(-1 : ℝ), 1}))
    (hnon : ¬ (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)).Nullhomotopic)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(1 : ℝ)}))
    {H T : Set E} (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : Separates (R.space ∪ D₀ ∪ D₁) H T) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ R.space ∪ D₀ ∪ D₁ ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne K.space := by
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, _⟩ :=
    hK.exists_separating_component_bettiOne_lt_of_annulus_capping K R hKc hdim hR
      hJ hJK hρ hzero hWnhds hcover htrace hboundary hnon hr₀ hr₁ hdis
      hmeet₀ hmeet₁ hbd₀ hbd₁ hH hT hsep
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompression.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompressionSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_separating_component_bettiOne_lt_of_annulus_replacement
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hdim : Module.finrank ℝ E = 3) {J W N : Set E}
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ S.space) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    (hnon : ¬ (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S.space)).Nullhomotopic)
    (hN : IsPLBall 3 N) (hwall : S.space ∩ N = W)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hfront : frontier N = W ∪ D₀ ∪ D₁)
    (hmeet₀ : W ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : W ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' (J ×ˢ {(1 : ℝ)}))
    {H T : Set E} (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : Separates S.space H T) (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      let C := closure (S.space \ W) ∪ D₀ ∪ D₁
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ C ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space ∧
      ∀ x ∈ P.space, connectedComponentIn C x = P.space := by
  have hWS : W ⊆ S.space := hwall.symm.subset.trans inter_subset_left
  obtain ⟨A, R, _, hRfin, _, hR, hAspace, hRspace, _, hRbd, hAR, hAS⟩ :=
    hS.exists_annulus_complement S hJ (by norm_num : (-1 : ℝ) < 1) hρ hWS
  let _ : Finite R.faces := hRfin.to_subtype
  have htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by rwa [hAspace] at hAR
  have hcover : W ∪ R.space = S.space := by rwa [hAspace] at hAS
  have hends : J ×ˢ {(-1 : ℝ), 1} ⊆ J ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hx, ?_⟩
    rcases ht with rfl | rfl <;> norm_num
  have hJavoid : J ⊆ R.spaceᶜ := by
    intro x hx hxR
    have hxW : x ∈ W := by
      rw [← hzero x hx]
      exact hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
    obtain ⟨y, hy, hyx⟩ := htrace.subset ⟨hxW, hxR⟩
    have heq := hρ.bijOn.injOn (hends hy) ⟨hx, by norm_num⟩
      (hyx.trans (hzero x hx).symm)
    have ht : y.2 = 0 := congrArg Prod.snd heq
    have hbad : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := ht ▸ hy.2
    norm_num at hbad
  have hWnhds : W ∈ 𝓝ˢ[S.space] J := by
    refine mem_nhdsSetWithin.mpr ⟨R.spaceᶜ, (isPolyhedron_space R).isClosed.isOpen_compl,
      hJavoid, ?_⟩
    intro x hx
    exact (hcover.symm.subset hx.2).resolve_right hx.1
  have hcaps : D₀ ∪ D₁ ⊆ N := by
    apply Subset.trans _ hN.isPolyhedron.isClosed.frontier_subset
    rw [hfront]
    rintro x (hx | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hRmeet {D C : Set E} (hDN : D ⊆ N) (hWD : W ∩ D = C)
      (hCR : C ⊆ R.space) : R.space ∩ D = C := by
    apply Subset.antisymm
    · intro x hx
      exact hWD.subset ⟨hwall.subset ⟨hcover.subset (Or.inr hx.1), hDN hx.2⟩, hx.2⟩
    · exact fun x hx => ⟨hCR hx, (hWD.symm.subset hx).2⟩
  have hRmeet₀ : R.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 := by
    apply hRmeet (subset_union_left.trans hcaps) hmeet₀
    rw [hbd₀]
    have hsub : J ×ˢ {(-1 : ℝ)} ⊆ J ×ˢ {(-1 : ℝ), 1} :=
      fun _ hx => ⟨hx.1, Or.inl hx.2⟩
    exact (image_mono hsub).trans
      (hRbd.symm.subset.trans (boundaryComplex_space_subset 2 R))
  have hRmeet₁ : R.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 := by
    apply hRmeet (subset_union_right.trans hcaps) hmeet₁
    rw [hbd₁]
    have hsub : J ×ˢ {(1 : ℝ)} ⊆ J ×ˢ {(-1 : ℝ), 1} :=
      fun _ hx => ⟨hx.1, Or.inr hx.2⟩
    exact (image_mono hsub).trans
      (hRbd.symm.subset.trans (boundaryComplex_space_subset 2 R))
  have hcapSep := hS.separates_capped_surface S R hdim hconn hsep hN
    ⟨r₀, hr₀⟩ ⟨r₁, hr₁⟩ hwall hcover hfront hHN hTN
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, hcomponent⟩ :=
    hS.exists_separating_component_bettiOne_lt_of_annulus_capping S R hconn hdim hR
      hJ hJS hρ hzero hWnhds hcover htrace hRbd hnon hr₀ hr₁ hdis
      hRmeet₀ hRmeet₁ hbd₀ hbd₁ hH hT hcapSep
  rw [hRspace] at hPsub hcomponent
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, hcomponent⟩

open Classical in
theorem IsCombinatorialManifold.exists_separating_component_bettiOne_lt_of_spanning_disk
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hdim : Module.finrank ℝ E = 3) {D W N : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : D ∩ S.space = r '' stdSimplexBoundary 2)
    (hnon : ¬ (⟨Set.inclusion (hmeet.symm.subset.trans inter_subset_right),
      continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S.space)).Nullhomotopic)
    {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x)
    (hN : IsPLBall 3 N) (hwall : S.space ∩ N = W)
    {D₀ D₁ : Set E} {r₀ r₁ : (Fin 3 → ℝ) → E}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hfront : frontier N = W ∪ D₀ ∪ D₁)
    (hmeet₀ : W ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : W ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}))
    {H T : Set E} (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hsep : Separates S.space H T) (hHN : H ⊆ Nᶜ) (hTN : T ⊆ Nᶜ) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      let C := closure (S.space \ W) ∪ D₀ ∪ D₁
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ C ∧ Separates P.space H T ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space ∧
      ∀ x ∈ P.space, connectedComponentIn C x = P.space :=
  hS.exists_separating_component_bettiOne_lt_of_annulus_replacement S hconn hdim
    hr.isPLSphere_image_stdSimplexBoundary (hmeet.symm.subset.trans inter_subset_right)
    hρ hzero hnon hN hwall hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁ hH hT hsep hHN hTN

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
open Classical in
theorem IsSphericalShell.exists_separating_component_bettiOne_lt_of_spanning_disk
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hsep : Separates S.space B₀ B₁)
    {D W N : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : D ∩ S.space = r '' stdSimplexBoundary 2)
    (hnon : ¬ (⟨Set.inclusion (hmeet.symm.subset.trans inter_subset_right),
      continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S.space)).Nullhomotopic)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x)
    (hN : IsPLBall 3 N) (hwall : S.space ∩ N = W) (hNX : N ⊆ interior X)
    {D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁) (hdis : Disjoint D₀ D₁)
    (hfront : frontier N = W ∪ D₀ ∪ D₁)
    (hmeet₀ : W ∩ D₀ = r₀ '' stdSimplexBoundary 2)
    (hmeet₁ : W ∩ D₁ = r₁ '' stdSimplexBoundary 2)
    (hbd₀ : r₀ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 : ℝ)}))
    (hbd₁ : r₁ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)})) :
    ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      let C := closure (S.space \ W) ∪ D₀ ∪ D₁
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ C ∧ P.space ⊆ interior X ∧ Separates P.space B₀ B₁ ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space ∧
      ∀ x ∈ P.space, connectedComponentIn C x = P.space := by
  have havoid : B₀ ∪ B₁ ⊆ Nᶜ :=
    fun _ hx hxN => (hX.frontier_eq.symm.subset hx).2 (hNX hxN)
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub, hPsep, hβ, hcomponent⟩ :=
    hS.exists_separating_component_bettiOne_lt_of_spanning_disk S hconn (by simp)
      hr hmeet hnon hρ hzero hN hwall hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁
      hX.isConnected_left.isPreconnected hX.isConnected_right.isPreconnected hsep
      (subset_union_left.trans havoid) (subset_union_right.trans havoid)
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPsub,
    hX.subset_interior_of_separates hPc.isPreconnected hPsep, hPsep, hβ, hcomponent⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCompressionSeparation.lean ======
