-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressedFillingCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeFillingCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SimultaneousEmptyBands.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedPiercingConfiguration.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FilledPiercingConfiguration.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingGenerators
import Submission.DG.Topology.PiecewiseLinear.ExistsBallPairOfInteriorEssentialDisk
import Submission.DG.Topology.PiecewiseLinear.SolidTorusProduct
import Submission.DG.Topology.PiecewiseLinear.CylindricalFrontier
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34TubeSurfaceDisk
import Submission.DG.Topology.PiecewiseLinear.Section34ModelRegionTransport
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingInTubeModel
import Submission.DG.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.Homogeneity
import Submission.DG.Topology.PiecewiseLinear.Section34AdjacentBandFamily
import Submission.DG.Topology.PiecewiseLinear.Section34CircleOrderAdjacency
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedBandNoncrossing
import Submission.DG.Topology.PiecewiseLinear.Section34InteriorInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.Section34InwardPreparation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressedFillingCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_cylindrical_model_of_interior_essential_disk
    {P : Set E} (hP : IsPLBall 2 P) (hdim : Module.finrank ℝ E = 2)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hT : IsPLTorus (frontier R.space))
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDR : D ⊆ R.space)
    (hmeet : D ∩ frontier R.space = r '' stdSimplexBoundary 2)
    (hess : ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ frontier R.space,
      ¬ (⟨inclusion hboundary, continuous_inclusion hboundary⟩ :
        C(r '' stdSimplexBoundary 2, frontier R.space)).Nullhomotopic) :
    IsTopologicalSolidTorus R.space ∧
      ∃ f : E × ℝ → EuclideanSpace ℝ (Fin 3), IsCylindricalDiagram f P R.space ∧
        (∀ x ∈ P, f (x, 0) = f (x, 1)) ∧
        frontier R.space = f '' (frontier P ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hunion, D₀, D₁, hD₀, hD₁, hdis,
    hD₀A, hD₁A, hD₀B, hD₁B, hinter⟩ :=
    exists_ball_pair_of_interior_essential_disk R hR hT hr hDR hmeet hess
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  have hfrontA := frontier_space_eq_boundaryComplex_space_of_finrank
    (d := Classical.decEq _) (by simp) A hA.isCombinatorialManifoldWithBoundary
  have hfrontB := frontier_space_eq_boundaryComplex_space_of_finrank
    (d := Classical.decEq _) (by simp) B hB.isCombinatorialManifoldWithBoundary
  rw [hfrontA] at hD₀A hD₁A
  rw [hfrontB] at hD₀B hD₁B
  obtain ⟨g₀, hg₀⟩ := hD₀
  obtain ⟨p, hp⟩ := hP
  obtain ⟨f₀, hf₀, -⟩ := exists_cylindricalDiagram_of_ball_pair (show IsPLBall 2 P from ⟨p, hp⟩)
    A B hA hB hD₁ hdis hD₀A hD₁A hD₀B hD₁B hinter (hp.symm.trans hg₀)
  rw [hunion] at hf₀
  obtain ⟨T, -, hTcard, hRT⟩ := exists_affineIndependent_openSimplex_superset 3 (by simp)
    (isPolyhedron_space R).isCompact.isBounded
  have hor : IsOrientable 3 R := isOrientable_of_space_subset_convexHull R hR T hTcard
    (hRT.trans (openSimplex_subset_convexHull T))
  have hP : IsPLBall 2 P := ⟨p, hp⟩
  obtain ⟨f, hf, hends⟩ := hf₀.exists_endMap_id_of_isOrientable hP R hR hor
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hP
  have hfK : IsCylindricalDiagram f K.space R.space := hKspace.symm ▸ hf
  have hfront := hfK.frontier_eq_image_side K R hK hR (by simp)
  have hKfront := frontier_space_eq_boundaryComplex_space_of_finrank
    (d := Classical.decEq _) hdim K
    hK.isCombinatorialManifoldWithBoundary
  rw [← hKfront, hKspace] at hfront
  exact ⟨hf.isTopologicalSolidTorus_of_eq_ends hP hends, f, hf, hends, hfront⟩

theorem exists_cylindrical_model_of_essential_disk_and_carrier
    {P : Set E} (hP : IsPLBall 2 P) (hdim : Module.finrank ℝ E = 2)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S J : Set M}
    (hS : IsTopologicalSolidTorus S) (hJ : CarriesFundamentalGroupOnto J S)
    (hne : J.Nonempty)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hT : IsPLTorus (frontier R.space))
    {V D : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hV : IsOpen V) (hu : IsPLHomeomorphInto 3 u V) (hRV : R.space ⊆ V)
    (hVS : u '' V ⊆ S) (hJR : J ⊆ u '' R.space)
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDV : D ⊆ V)
    (hmeet : D ∩ frontier R.space = r '' stdSimplexBoundary 2)
    (hess : ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ frontier R.space,
      ¬ (⟨inclusion hboundary, continuous_inclusion hboundary⟩ :
        C(r '' stdSimplexBoundary 2, frontier R.space)).Nullhomotopic) :
    D ⊆ R.space ∧ IsTopologicalSolidTorus R.space ∧ IsTopologicalSolidTorus (u '' R.space) ∧
      ∃ f : E × ℝ → EuclideanSpace ℝ (Fin 3), IsCylindricalDiagram f P R.space ∧
        (∀ x ∈ P, f (x, 0) = f (x, 1)) ∧
        frontier R.space = f '' (frontier P ×ˢ Icc (0 : ℝ) 1) := by
  have hclosed : IsClosed R.space := (isPolyhedron_space R).isClosed
  have hside : D \ r '' stdSimplexBoundary 2 ⊆ interior R.space ∨
      D \ r '' stdSimplexBoundary 2 ⊆ R.spaceᶜ := by
    apply hr.isConnected_sdiff_image_stdSimplexBoundary.isPreconnected.subset_or_subset
      isOpen_interior hclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxR : x ∈ R.space
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxR).mpr
        (fun hxfront => hx.2 (hmeet.subset ⟨hx.1, hxfront⟩)))
    · exact Or.inr hxR
  have hinside := hside.resolve_right (hS.not_exterior_compression_of_carrier hJ hne
    R hR hT hV hu hRV hVS hJR hr hDV hmeet hess)
  have hDR : D ⊆ R.space := by
    intro x hx
    by_cases hxend : x ∈ r '' stdSimplexBoundary 2
    · exact hclosed.frontier_subset (hmeet.symm.subset hxend).2
    · exact interior_subset (hinside ⟨hx, hxend⟩)
  obtain ⟨hsolid, f, hf, hends, hfront⟩ :=
    exists_cylindrical_model_of_interior_essential_disk hP hdim R hR hT hr hDR hmeet hess
  exact ⟨hDR, hsolid, hsolid.image_of_continuousOn_injOn (hu.continuousOn.mono hRV)
    (hu.injOn.mono hRV), f, hf, hends, hfront⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompressedFillingCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeFillingCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_cylindrical_model_of_interior_torus_carrier
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Geometry.SimplicialComplex ℝ E)
    (S R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite D.faces] [Finite S.faces] [Finite R.faces] (hD : IsPLBall 2 D.space)
    (hS : IsCombinatorialManifoldWithBoundary 3 S)
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hf : IsCylindricalDiagram f D.space S.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    (hR : IsCombinatorialManifoldWithBoundary 3 R) (hRS : R.space ⊆ interior S.space)
    (hT : IsPLTorus (frontier R.space))
    (hgen : CarriesFundamentalGroupOnto (frontier R.space) S.space)
    {P : Set F} (hP : IsPLBall 2 P) (hdim : Module.finrank ℝ F = 2) :
    IsTopologicalSolidTorus R.space ∧
      ∃ g : F × ℝ → EuclideanSpace ℝ (Fin 3), IsCylindricalDiagram g P R.space ∧
        (∀ x ∈ P, g (x, 0) = g (x, 1)) ∧
        frontier R.space = g '' (frontier P ×ˢ Icc (0 : ℝ) 1) := by
  have hfront : frontier R.space ⊆ R.space := (isPolyhedron_space R).isClosed.frontier_subset
  obtain ⟨Q, q, hq, hQS, hmeet, hb, hess⟩ :=
    hf.exists_essential_disk_of_interior_torus_carrier D S hD hS hends hT
      (hfront.trans hRS) hgen
  have hne : (frontier R.space).Nonempty :=
    hq.isPLSphere_image_stdSimplexBoundary.nonempty.mono hb
  have hu : IsPLHomeomorphInto 3
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (interior S.space) :=
    (isPLHomeomorphInto_id_of_isPolyhedron (isPolyhedron_space S)).mono_of_isOpen
      isOpen_interior interior_subset
  obtain ⟨-, hsolid, -, g, hg, hgend, hgfront⟩ :=
    exists_cylindrical_model_of_essential_disk_and_carrier hP hdim
      (hf.isTopologicalSolidTorus_of_eq_ends hD hends) hgen hne R hR hT isOpen_interior
      hu hRS (by simpa only [image_id] using interior_subset (s := S.space))
      (by simpa only [image_id] using hfront) hq hQS hmeet ⟨hb, hess⟩
  exact ⟨hsolid, g, hg, hgend, hgfront⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TubeFillingCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}


theorem exists_section34_empty_annular_filling_cylinder
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {PD : Set (EuclideanSpace ℝ (Fin 3))} {uD : EuclideanSpace ℝ (Fin 3) → M₂}
    (huD : IsPLHomeomorphInto 3 uD PD)
    {φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)))
    (hφP : φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ PD)
    (hDT : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
      G (ends e).2 '' Bb e ∩ interior (Tp e))
    (hzero : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hempty : Disjoint ((uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    {F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hFA : F ⊆ G (ends e).1 '' Aa e)
    (hFempty : Disjoint (F \ (Pg e i ∪ Pg e j))
      (G (ends e).2 '' CpBd (ends e).2)) :
    let D := (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧ R.space ⊆ P ∧
      IsCombinatorialSolidTorus R.space ∧
      IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (x, 0) = g (x, 1)) ∧
      frontier R.space = g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' frontier R.space = D ∪ F ∧ u '' R.space ⊆ Tp e ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F ∧
      G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D ∧
      u '' R.space ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      (u '' R.space ⊆ G (ends e).1 '' Cp (ends e).1 ∨
        u '' R.space ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  obtain ⟨P, u, S, R, f, hP, hu, hcell, hSfin, hS, hSP, -, hf, hends,
    hRfin, hR, hRS, hT, hgen, hfront, hRT, hfirst, hsecond, hcontact, hside⟩ :=
    exists_section34_empty_annular_filling_in_tube_model hprep hpack e hi hj hij hiess hjess
      huD hφ hφP hDT hzero hone hempty hF hFA hFempty
  let _ : Finite S.faces := hSfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨B, hBfin, hBspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ isPLBall_stdSimplex 2
  have hfB : IsCylindricalDiagram f B.space S.space := hBspace.symm ▸ hf
  have hendsB : ∀ x ∈ B.space, f (x, 0) = f (x, 1) := hBspace.symm ▸ hends
  obtain ⟨-, g, hg, hgend, hgfront⟩ :=
    hfB.exists_cylindrical_model_of_interior_torus_carrier B S R hB hS hendsB hR hRS hT hgen
      isPLBall_unit_square (by simp [Module.finrank_prod])
  exact ⟨P, u, R, g, hP, hu, hcell, hRfin, hR, hRS.trans (interior_subset.trans hSP),
    hg.isCombinatorialSolidTorus isPLBall_unit_square (by simp), hg, hgend, hgfront,
    hfront, hRT, hfirst, hsecond, hcontact, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SimultaneousEmptyBands.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_simultaneous_empty_bands
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (hlt : 1 < cnt e)
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    (hess : ∀ i < cnt e, ¬ ∃ D : Set M₂,
      IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) :
    ∃ i < cnt e, ∃ j < cnt e, i ≠ j ∧
      (¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) ∧
      (¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e) ∧
      ∃ (F : Set M₂) (P : Set (EuclideanSpace ℝ (Fin 3)))
        (u : EuclideanSpace ℝ (Fin 3) → M₂)
        (g : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
        IsAnnulusOn F (Pg e i) (Pg e j) ∧ F ⊆ G (ends e).1 '' Aa e ∧
        Disjoint (F \ (Pg e i ∪ Pg e j)) (G (ends e).2 '' CpBd (ends e).2) ∧
        IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).2 '' Cp (ends e).2 ∧
        IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
          (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
        g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
          G (ends e).2 '' Bb e ∩ interior (Tp e) ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j ∧
        Disjoint ((u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
          (G (ends e).1 '' CpBd (ends e).1) := by
  obtain ⟨σA, A₀, A₁, hcapA, -, -, hdisA, hleftA, hrightA, hbandsA⟩ :=
    exists_section34_piercing_first_ordered_bands hprep hpack e hess
  obtain ⟨σB, B₀, B₁, -, -, -, -, -, -, P, u, g, hchosen, hside⟩ :=
    exists_section34_adjacent_band_family_interior hprep hpack e hlt hanchors hess
  have hbandA (i j : Fin (cnt e)) (hij : i < j) :
      A₁ i ∩ A₀ j ⊆ G (ends e).1 '' Aa e := by
    obtain ⟨P', u', f', -, -, -, -, -, himage, hsub, -⟩ := hbandsA i j hij
    exact himage ▸ hsub
  have hnc (i j k l : Fin (cnt e)) (hij : i.val + 1 = j.val)
      (hkl : k.val + 1 = l.val) (hpar : i.val % 2 = k.val % 2) :
      ¬ (min (σA.symm (σB i)) (σA.symm (σB j)) <
          min (σA.symm (σB k)) (σA.symm (σB l)) ∧
        min (σA.symm (σB k)) (σA.symm (σB l)) <
          max (σA.symm (σB i)) (σA.symm (σB j)) ∧
        max (σA.symm (σB i)) (σA.symm (σB j)) <
          max (σA.symm (σB k)) (σA.symm (σB l))) := by
    have hi : i.val + 1 < cnt e := hij ▸ j.isLt
    have hk : k.val + 1 < cnt e := hkl ▸ l.isLt
    obtain ⟨-, hui, -, hgi, hgiP, -, -, hgi₀, hgi₁, -, hemptyi, hTi⟩ := hchosen i.val hi
    obtain ⟨-, huk, -, hgk, hgkP, -, hBk, hgk₀, hgk₁, -, hemptyk, -⟩ := hchosen k.val hk
    have hmaps : MapsTo (g k.val) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (P k.val) :=
      fun x hx => hgkP ⟨x, hx, rfl⟩
    apply section34_sorted_matching_bands_not_interleaved hprep hpack e σA.injective
      (i := σA.symm (σB i)) (j := σA.symm (σB j))
      (k := σA.symm (σB k)) (l := σA.symm (σB l))
      (fun r => hess (σA r).val (σA r).isLt) hui hgi hgiP hTi ?_ ?_ hemptyi
      (huk.continuousOn.comp hgk.isPiecewiseAffineOn.continuousOn hmaps)
      (huk.injOn.comp hgk.bijOn.injOn hmaps) hBk ?_ ?_ hemptyk
      (fun r => ⟨(hcapA r).1, (hcapA r).2.1, (hcapA r).2.2.1, (hcapA r).2.2.2.1⟩)
      hdisA hleftA hrightA hbandA (hside i.val k.val hi hk hpar)
    · simpa only [σA.apply_symm_apply] using hgi₀
    · simpa only [σA.apply_symm_apply, hij] using hgi₁
    · simpa only [σA.apply_symm_apply] using hgk₀
    · simpa only [σA.apply_symm_apply, hkl] using hgk₁
  obtain ⟨a₀, a₁, b₀, b₁, ha, hb, hlabels⟩ :=
    Equiv.exists_common_adjacent_labels_of_same_parity_noninterleaving hlt σA σB hnc
  have hAlt : a₀ < a₁ := by change a₀.val < a₁.val; omega
  obtain ⟨Q, v, f, -, hv, -, hf, hfQ, -, hfA, hf₀, hf₁, -, hfempty⟩ :=
    hbandsA a₀ a₁ hAlt
  have hfmaps : MapsTo f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) Q :=
    fun x hx => hfQ ⟨x, hx, rfl⟩
  have hfc := hv.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hfmaps
  have hfi := hv.injOn.comp hf.bijOn.injOn hfmaps
  have hF := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hfc hfi
  rw [hf₀, hf₁] at hF
  have hFempty := hfempty ha.symm
  rw [image_lateral_open_eq_sdiff_ends hfi, hf₀, hf₁] at hFempty
  have hmatch :
      IsAnnulusOn ((v ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
        (Pg e (σB b₀).val) (Pg e (σB b₁).val) ∧
      Disjoint (((v ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) \
        (Pg e (σB b₀).val ∪ Pg e (σB b₁).val)) (G (ends e).2 '' CpBd (ends e).2) := by
    rcases hlabels with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · simpa only [h₀, h₁] using And.intro hF hFempty
    · constructor
      · simpa only [h₀, h₁] using hF.symm
      · simpa only [h₀, h₁, union_comm] using hFempty
  have hbvalid : b₀.val + 1 < cnt e := hb ▸ b₁.isLt
  obtain ⟨hP, hu, huP, hg, hgP, -, -, hg₀, hg₁, -, hempty, hT⟩ := hchosen b₀.val hbvalid
  have hne : (σB b₀).val ≠ (σB b₁).val := by
    intro h
    have heq := congrArg Fin.val (σB.injective (Fin.ext h))
    omega
  refine ⟨(σB b₀).val, (σB b₀).isLt, (σB b₁).val, (σB b₁).isLt, hne,
    hess _ (σB b₀).isLt, hess _ (σB b₁).isLt,
    (v ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1), P b₀.val, u b₀.val, g b₀.val,
    hmatch.1, hfA, hmatch.2, hP, hu, huP, hg, hgP, hT, hg₀, ?_, hempty⟩
  simpa only [hb] using hg₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SimultaneousEmptyBands.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedPiercingConfiguration.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def Section34PairedCancellationConfiguration {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (A As B Bs T : Set M) (k : ℕ) (J : ℕ → Set M) : Prop :=
    (∃ i < k, ∃ D : Set M, IsPLCellOn 2 D (J i) ∧
      D ⊆ B ∩ interior T ∧ D ∩ As = J i ∧ IsConnected (D \ J i)) ∨
    ∃ i < k, ∃ j < k, i ≠ j ∧
      (¬ ∃ D : Set M, IsPLCellOn 2 D (J i) ∧ D ⊆ B) ∧
      (¬ ∃ D : Set M, IsPLCellOn 2 D (J j) ∧ D ⊆ B) ∧
      ∃ (F : Set M) (P : Set (EuclideanSpace ℝ (Fin 3)))
        (u : EuclideanSpace ℝ (Fin 3) → M)
        (g : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
        IsAnnulusOn F (J i) (J j) ∧ F ⊆ A ∧ Disjoint (F \ (J i ∪ J j)) Bs ∧
        IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
        IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
          (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
        g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B ∩ interior T ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {0}) = J i ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {1}) = J j ∧
        Disjoint ((u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_paired_interior_cancellation_configuration
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (hlt : 1 < cnt e)
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) :
    Section34PairedCancellationConfiguration (G (ends e).1 '' Aa e)
      (G (ends e).1 '' CpBd (ends e).1) (G (ends e).2 '' Bb e)
      (G (ends e).2 '' CpBd (ends e).2) (Tp e) (cnt e) (Pg e) := by
  classical
  by_cases hexists : ∃ i < cnt e, ∃ D : Set M₂,
      IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e
  · obtain ⟨i, D, hi, hD, hDT, htrace, hconn⟩ :=
      exists_section34_interior_innermost_disk hprep hpack e hanchors hexists
    exact Or.inl ⟨i, hi, D, hD, hDT, htrace, hconn⟩
  · have hess : ∀ i < cnt e, ¬ ∃ D : Set M₂,
        IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e := by
      exact fun i hi hD => hexists ⟨i, hi, hD⟩
    obtain ⟨i, hi, j, hj, hij, hiess, hjess, F, P, u, g, hF, hFA, hFempty, hP, hu, -, hg,
      hgP, hDT, hzero, hone, hempty⟩ :=
      exists_section34_simultaneous_empty_bands hprep hpack e hlt hanchors hess
    exact Or.inr ⟨i, hi, j, hj, hij, hiess, hjess, F, P, u, g, hF, hFA, hFempty, hP, hu,
      hg, hgP, hDT, hzero, hone, hempty⟩

theorem exists_section34_inward_paired_cancellation_configuration
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (hlt : 1 < cnt e) :
    ∃ G' : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁
        Sp Tp cnt Pg G' ∧
      (∀ w, EqOn (G' w) (G w) {x ∈ Cc w | G w x ∉ interior (Sp e)}) ∧
      (∀ d, d ≠ e → G' (ends d).1 '' Aa d = G (ends d).1 '' Aa d ∧
        G' (ends d).2 '' Bb d = G (ends d).2 '' Bb d) ∧
      Section34PairedCancellationConfiguration (G' (ends e).1 '' Aa e)
        (G' (ends e).1 '' CpBd (ends e).1) (G' (ends e).2 '' Bb e)
        (G' (ends e).2 '' CpBd (ends e).2) (Tp e) (cnt e) (Pg e) := by
  obtain ⟨G', hpack', hoff, hann, hanchors⟩ := exists_section34_inward_preparation hprep hpack e
  exact ⟨G', hpack', hoff, hann,
    exists_section34_paired_interior_cancellation_configuration hprep hpack' e hlt hanchors⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PairedPiercingConfiguration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FilledPiercingConfiguration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

def Section34SolidBandFilling {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (Cc Cp As Bs T D F : Set M) : Prop :=
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (g : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = Cc ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧ R.space ⊆ P ∧
      IsCombinatorialSolidTorus R.space ∧
      IsCylindricalDiagram g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R.space ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (x, 0) = g (x, 1)) ∧
      frontier R.space = g '' (frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∧
      u '' frontier R.space = D ∪ F ∧ u '' R.space ⊆ T ∧
      As ∩ u '' R.space = F ∧ Bs ∩ u '' R.space = D ∧
      u '' R.space ∩ frontier T = F ∩ frontier T ∧
      (u '' R.space ⊆ Cp ∨ u '' R.space ∩ Cp = F)

def Section34FilledCancellationConfiguration {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (A As B Bs T Cc Cp : Set M) (k : ℕ) (J : ℕ → Set M) : Prop :=
    (∃ i < k, ∃ D : Set M, IsPLCellOn 2 D (J i) ∧
      D ⊆ B ∩ interior T ∧ D ∩ As = J i ∧ IsConnected (D \ J i)) ∨
    ∃ i < k, ∃ j < k, i ≠ j ∧
      (¬ ∃ D : Set M, IsPLCellOn 2 D (J i) ∧ D ⊆ B) ∧
      (¬ ∃ D : Set M, IsPLCellOn 2 D (J j) ∧ D ⊆ B) ∧
      ∃ (F : Set M) (P : Set (EuclideanSpace ℝ (Fin 3)))
        (u : EuclideanSpace ℝ (Fin 3) → M)
        (g : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
        IsAnnulusOn F (J i) (J j) ∧ F ⊆ A ∧ Disjoint (F \ (J i ∪ J j)) Bs ∧
        IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
        IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
          (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
        g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B ∩ interior T ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {0}) = J i ∧
        (u ∘ g) '' (stdSimplexBoundary 2 ×ˢ {1}) = J j ∧
        Disjoint ((u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As ∧
        Section34SolidBandFilling Cc Cp As Bs T
          ((u ∘ g) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) F

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_filled_cancellation_configuration_of_paired
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hconfiguration : Section34PairedCancellationConfiguration
      (G (ends e).1 '' Aa e) (G (ends e).1 '' CpBd (ends e).1)
      (G (ends e).2 '' Bb e) (G (ends e).2 '' CpBd (ends e).2) (Tp e) (cnt e) (Pg e)) :
    Section34FilledCancellationConfiguration
      (G (ends e).1 '' Aa e) (G (ends e).1 '' CpBd (ends e).1)
      (G (ends e).2 '' Bb e) (G (ends e).2 '' CpBd (ends e).2) (Tp e)
      (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1) (cnt e) (Pg e) := by
  rcases hconfiguration with hD | ⟨i, hi, j, hj, hij, hiess, hjess, F, P, u, g,
    hF, hFA, hFempty, hP, hu, hg, hgP, hDT, hzero, hone, hempty⟩
  · exact Or.inl hD
  · have hfill := exists_section34_empty_annular_filling_cylinder hprep hpack e hi hj hij
      hiess hjess hu hg hgP hDT hzero hone hempty hF hFA hFempty
    exact Or.inr ⟨i, hi, j, hj, hij, hiess, hjess, F, P, u, g, hF, hFA, hFempty, hP,
      hu, hg, hgP, hDT, hzero, hone, hempty, hfill⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FilledPiercingConfiguration.lean ======
