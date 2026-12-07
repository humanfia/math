-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundaryLoop.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalShellCompression.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalBasepoint.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskTower.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoEndpoint.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ComplexityInduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoSpine.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoBuffered.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble
import Submission.DG.Topology.PiecewiseLinear.SpanningDiskCompression
import Submission.DG.Topology.PiecewiseLinear.SurfaceEssentialDisk
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaThree
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDisk
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.CoverReduction
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SphereCase
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.MoiseChainPL
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchDescent
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskOfDoubleCell

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundaryLoop.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem EmbeddedDisk.exists_boundaryLoop_lift {S : NormalSystem E} (D : EmbeddedDisk S) :
    ∃ β : ContinuousMap loopCircle (frontier D.domain), Function.Surjective β ∧
      ∀ θ, D.map (β θ) = (D.boundaryLoop θ : E) := by
  have hfront : frontier D.domain ⊆ D.domain :=
    D.isPLBall_domain.isPolyhedron.isClosed.frontier_subset
  let _ : CompactSpace (frontier D.domain) :=
    isCompact_iff_compactSpace.mp
      (D.isPLBall_domain.isPolyhedron.isCompact.of_isClosed_subset isClosed_frontier hfront)
  let b : frontier D.domain → E := fun x => D.map x
  have hb : Continuous b :=
    (D.isPLHomeomorphOn.isPiecewiseAffineOn.continuousOn.mono hfront).domRestrict
  have hbinj : Function.Injective b := fun x y hxy =>
    Subtype.ext (D.isPLHomeomorphOn.bijOn.injOn (hfront x.property) (hfront y.property) hxy)
  let e : (frontier D.domain) ≃ₜ range b := (hb.isClosedEmbedding hbinj).isEmbedding.toHomeomorph
  have hγ (θ : loopCircle) : (D.boundaryLoop θ : E) ∈ range b := by
    obtain ⟨x, hx, hxeq⟩ := D.boundary_range.subset ⟨θ, rfl⟩
    exact ⟨⟨x, hx⟩, hxeq⟩
  let γ : ContinuousMap loopCircle (range b) :=
    ⟨fun θ => ⟨D.boundaryLoop θ, hγ θ⟩,
      (continuous_subtype_val.comp D.boundaryLoop.continuous).subtype_mk _⟩
  let β : ContinuousMap loopCircle (frontier D.domain) :=
    (e.symm : ContinuousMap (range b) (frontier D.domain)).comp γ
  have hβ (θ : loopCircle) : D.map (β θ) = (D.boundaryLoop θ : E) :=
    congrArg Subtype.val (e.apply_symm_apply (γ θ))
  refine ⟨β, ?_, hβ⟩
  intro x
  obtain ⟨θ, hθ⟩ := D.boundary_range.superset ⟨x, x.property, rfl⟩
  refine ⟨θ, Subtype.ext ?_⟩
  exact D.isPLHomeomorphOn.bijOn.injOn (hfront (β θ).property) (hfront x.property)
    ((hβ θ).trans hθ)

variable [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (D : EmbeddedDisk T) :
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∃ (G : SingularTwoCell (double 3 K).space) (γ : freeLoop S.boundaryNeighborhoodSpace)
      (q : Path S.basepoint (γ 0)) (β : ContinuousMap loopCircle (frontier G.domain)),
      G.domain = D.domain ∧ γ = R.boundaryMap.comp D.boundaryLoop ∧
      EqOn (fun x => (G x : E × E × ℝ)) (ι ∘ R.projection ∘ D.map) D.domain ∧
      MapsTo G G.domain C ∧ G.domain ∩ G ⁻¹' frontier C = frontier G.domain ∧
      IsLocallyInjective (G.domain.domRestrict G) ∧
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ q) S.normalSubgroup ∧
      Function.Surjective β ∧ ∀ θ, (G (β θ) : E × E × ℝ) = ι (γ θ : E) := by
  classical
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  obtain ⟨G, γ, q, hdom, hγ, hGeq, hmap, hfront, hpre, -, -, havoid,
    -, hloc, hcard, -⟩ := R.exists_projected_singular_two_cell_in_double D
  obtain ⟨α, hαsurj, hα⟩ := D.exists_boundaryLoop_lift
  let e : (frontier D.domain) ≃ₜ frontier G.domain :=
    Homeomorph.setCongr (congrArg frontier hdom.symm)
  let β : ContinuousMap loopCircle (frontier G.domain) :=
    (e : ContinuousMap (frontier D.domain) (frontier G.domain)).comp α
  have hproper : G.domain ∩ G ⁻¹' frontier C = frontier G.domain := by
    rw [hfront]
    exact hpre
  refine ⟨G, γ, q, β, hdom, hγ, hGeq, hmap, hproper, hloc, hcard, havoid,
    e.surjective.comp hαsurj, ?_⟩
  intro θ
  have hx : (α θ : EuclideanSpace ℝ (Fin 2)) ∈ D.domain :=
    D.isPLBall_domain.isPolyhedron.isClosed.frontier_subset (α θ).property
  change (G (α θ) : E × E × ℝ) = ι (γ θ : E)
  refine (hGeq hx).trans ?_
  change ι (R.projection (D.map (α θ))) = ι (γ θ : E)
  rw [hα θ, hγ]
  exact congrArg ι (R.boundaryMap_eq (D.boundaryLoop θ)).symm

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundaryLoop.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalShellCompression.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsSphericalShell.exists_compression_of_essential_disk
    {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hsep : Separates S.space B₀ B₁) {D U : Set (EuclideanSpace ℝ (Fin 3))}
    {r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hmeet : D ∩ S.space = r '' stdSimplexBoundary 2)
    (hnon : ¬ (⟨Set.inclusion (hmeet.symm.subset.trans inter_subset_right),
      continuous_inclusion _⟩ : C(r '' stdSimplexBoundary 2, S.space)).Nullhomotopic)
    (hDX : D ⊆ interior X) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ (N W D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3))
      (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
      (r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 N ∧ N ⊆ U ∧ N ⊆ interior X ∧ D ⊆ N ∧ D \ S.space ⊆ interior N ∧
      D ∩ frontier N = r '' stdSimplexBoundary 2 ∧ N ∈ 𝓝ˢ[S.space ∪ D] D ∧
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) N ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = r x) ∧
      S.space ∩ N = W ∧ W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) ∧
      IsPolyhedron W ∧ W ∈ 𝓝ˢ[S.space] (r '' stdSimplexBoundary 2) ∧
      IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) W ∧
      (∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x) ∧
      (∀ x ∈ stdSimplexBoundary 2, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (r x, t) = f (x, t)) ∧
      IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀ ∧
      IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ ∧ Disjoint D₀ D₁ ∧
      frontier N = W ∪ D₀ ∪ D₁ ∧
      W ∩ D₀ = r₀ '' stdSimplexBoundary 2 ∧ W ∩ D₁ = r₁ '' stdSimplexBoundary 2 ∧
      r₀ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(-1 : ℝ)}) ∧
      r₁ '' stdSimplexBoundary 2 = ρ '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}) ∧
      ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
        letI := hPfin.to_subtype
        let C := closure (S.space \ W) ∪ D₀ ∪ D₁
        IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
        IsTwoSided P.space ∧ P.space ⊆ C ∧ P.space ⊆ interior X ∧ Separates P.space B₀ B₁ ∧
        Homology.bettiOne P.space < Homology.bettiOne S.space ∧
        ∀ x ∈ P.space, connectedComponentIn C x = P.space := by
  obtain ⟨N, W, D₀, D₁, f, ρ, r₀, r₁, hN, hNU, hDN, hinside, hproper, hNnear,
    hf, hzero, hwall, hW, hWpoly, hWnear, hρ, hρzero, hcompatible,
    hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hconn (by simp) hr hmeet
      (hU.inter isOpen_interior) (fun x hx => ⟨hDU hx, hDX hx⟩)
  have hNX : N ⊆ interior X := hNU.trans inter_subset_right
  refine ⟨N, W, D₀, D₁, f, ρ, r₀, r₁, hN, hNU.trans inter_subset_left, hNX, hDN,
    hinside, hproper, hNnear, hf, hzero, hwall, hW, hWpoly, hWnear, hρ, hρzero,
    hcompatible, hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁, ?_⟩
  exact hX.exists_separating_component_bettiOne_lt_of_spanning_disk S hS hconn hsep
    hr hmeet hnon hρ hρzero hN hwall hNX hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁

open Classical in
theorem IsSphericalShell.exists_separating_component_bettiOne_lt_of_loop_theorem
    (h252 : Moise252) {X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsSphericalShell X B₀ B₁)
    (S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hconn : IsConnected S.space)
    (hnot : ¬ IsPLSphere 2 S.space) (hsep : Separates S.space B₀ B₁) :
    ∃ (P : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
      IsTwoSided P.space ∧ P.space ⊆ interior X ∧ Separates P.space B₀ B₁ ∧
      Homology.bettiOne P.space < Homology.bettiOne S.space := by
  let _ : SimplyConnectedSpace (interior X) := hX.simplyConnectedSpace_interior
  have hSX := hX.subset_interior_of_separates hconn.isPreconnected hsep
  obtain ⟨D, r, hr, hDX, hmeet, _, hnon⟩ :=
    IsCombinatorialManifold.exists_essential_disk_in_neighborhood_of_loop_theorem
      h252 S hS (by simp) hconn hnot isOpen_interior hSX
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, P, hPfin, hP, hPc, hPo, hPt, _, hPX, hPsep, hβ, _⟩ :=
    hX.exists_compression_of_essential_disk S hS hconn hsep hr hmeet hnon hDX
      isOpen_interior hDX
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPX, hPsep, hβ⟩

theorem moise304_of_moise252 (h252 : Moise252) : Moise304 := by
  intro X B₀ B₁ hX
  obtain ⟨S, hSfin, hS, hSc, _, _, hSX, hsep, hmin⟩ :=
    hX.exists_connected_separating_surface_bettiOne_min
  let _ : Finite S.faces := hSfin.to_subtype
  have hsphere : IsPLSphere 2 S.space := by
    by_contra hnot
    obtain ⟨P, hPfin, hP, hPc, _, _, _, hPsep, hβ⟩ :=
      IsSphericalShell.exists_separating_component_bettiOne_lt_of_loop_theorem
        h252 hX S hS hSc hnot hsep
    exact (not_lt_of_ge (hmin P hPfin hP hPc hPsep)) hβ
  exact ⟨S.space, hsphere, hSX, hsep⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalShellCompression.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalBasepoint.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open CategoryTheory in
theorem fundamentalGroupChangeBasepoint_loopRepresentativeAlong
    {X : Type*} [TopologicalSpace X] {x y z : X}
    (β : Path x y) (q : Path y z) (γ : basedCircleLoop z) :
    fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q γ) =
      loopRepresentativeAlong (β.trans q) γ := by
  let b : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦β⟧
  let c : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦q⟧
  let g : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z :=
    (basedCircleFundamentalGroupClass γ).toArrow
  apply CategoryTheory.End.ext
  change (b ≫ ((c ≫ g) ≫ Groupoid.inv c)) ≫ Groupoid.inv b =
    ((b ≫ c) ≫ g) ≫ Groupoid.inv (b ≫ c)
  simp [Category.assoc]

open Classical in
theorem normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    {X : Type*} [TopologicalSpace X] {x y : X}
    (β : Path x y) (γ : freeLoop X) (q : Path y (γ 0))
    (N : Subgroup (FundamentalGroup X x)) [N.Normal] :
    conjugacyClassMeets (normalSystemLoopConjugacyClass y γ q)
        (N.comap (fundamentalGroupChangeBasepoint β).toMonoidHom) ↔
      conjugacyClassMeets (normalSystemLoopConjugacyClass x γ (β.trans q)) N := by
  constructor
  · intro h
    have hmem := (conjugacyClassMeets_iff_carrier_subset _
      (N.comap (fundamentalGroupChangeBasepoint β).toMonoidHom)).mp h
        (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    change fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q ⟨γ, rfl⟩) ∈ N at hmem
    rw [fundamentalGroupChangeBasepoint_loopRepresentativeAlong] at hmem
    exact ⟨_, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, hmem⟩
  · intro h
    have hmem := (conjugacyClassMeets_iff_carrier_subset _ N).mp h
      (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl)
    refine ⟨loopRepresentativeAlong q ⟨γ, rfl⟩,
      ConjClasses.mem_carrier_iff_mk_eq.mpr rfl, ?_⟩
    change fundamentalGroupChangeBasepoint β (loopRepresentativeAlong q ⟨γ, rfl⟩) ∈ N
    rw [fundamentalGroupChangeBasepoint_loopRepresentativeAlong]
    exact hmem

namespace NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def atBoundaryLoop (S : NormalSystem E) : NormalSystem E := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { S with
    basepoint := S.boundaryLoop 0
    connector := Path.refl _
    normalSubgroup := S.normalSubgroup.comap
      (fundamentalGroupChangeBasepoint S.connector).toMonoidHom
    normal := inferInstance
    loopClass_avoids_normal := ?_ }
  intro h
  have h' := (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector S.boundaryLoop (Path.refl _) S.normalSubgroup).mp h
  rw [S.loopConjugacyClass_eq_of_connector] at h'
  exact S.loopClass_avoids_normal h'

@[simp]
theorem atBoundaryLoop_basepoint (S : NormalSystem E) :
    S.atBoundaryLoop.basepoint = S.atBoundaryLoop.boundaryLoop 0 :=
  rfl

@[simp]
theorem atBoundaryLoop_sourceComplex (S : NormalSystem E) :
    S.atBoundaryLoop.sourceComplex = S.sourceComplex :=
  rfl

@[simp]
theorem atBoundaryLoop_singularMap (S : NormalSystem E) :
    S.atBoundaryLoop.singularMap = S.singularMap :=
  rfl

@[simp]
theorem atBoundaryLoop_complexity (S : NormalSystem E) :
    S.atBoundaryLoop.complexity = S.complexity :=
  rfl

@[simp]
theorem atBoundaryLoop_boundaryComplex (S : NormalSystem E) :
    S.atBoundaryLoop.boundaryComplex = S.boundaryComplex :=
  rfl

@[simp]
theorem atBoundaryLoop_normalSubgroup (S : NormalSystem E) :
    S.atBoundaryLoop.normalSubgroup = S.normalSubgroup.comap
      (fundamentalGroupChangeBasepoint S.connector).toMonoidHom :=
  rfl

open Classical in
noncomputable def NonsingularCell.ofAtBoundaryLoop {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : NonsingularCell S := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { D with
    connector := S.connector.trans D.connector
    loopClass_avoids_normal := ?_ }
  intro h
  apply D.loopClass_avoids_normal
  exact (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector D.boundaryLoop D.connector S.normalSubgroup).mpr h

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_sourceComplex {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.sourceComplex = D.sourceComplex :=
  rfl

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_vertexMap {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.vertexMap = D.vertexMap :=
  rfl

@[simp]
theorem NonsingularCell.ofAtBoundaryLoop_boundaryLoop {S : NormalSystem E}
    (D : NonsingularCell S.atBoundaryLoop) : D.ofAtBoundaryLoop.boundaryLoop = D.boundaryLoop :=
  rfl

open Classical in
noncomputable def EmbeddedDisk.ofAtBoundaryLoop {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : EmbeddedDisk S := by
  let _ : S.normalSubgroup.Normal := S.normal
  refine { D with
    connector := S.connector.trans D.connector
    loopClass_avoids_normal := ?_ }
  intro h
  apply D.loopClass_avoids_normal
  exact (normalSystemLoopConjugacyClass_comap_changeBasepoint_iff
    S.connector D.boundaryLoop D.connector S.normalSubgroup).mpr h

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_domain {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : D.ofAtBoundaryLoop.domain = D.domain :=
  rfl

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_map {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) : D.ofAtBoundaryLoop.map = D.map :=
  rfl

@[simp]
theorem EmbeddedDisk.ofAtBoundaryLoop_boundaryLoop {S : NormalSystem E}
    (D : EmbeddedDisk S.atBoundaryLoop) :
    D.ofAtBoundaryLoop.boundaryLoop = D.boundaryLoop :=
  rfl

theorem nonempty_embeddedDisk_of_atBoundaryLoop {S : NormalSystem E}
    (h : Nonempty (EmbeddedDisk S.atBoundaryLoop)) : Nonempty (EmbeddedDisk S) :=
  h.map EmbeddedDisk.ofAtBoundaryLoop

theorem nonempty_nonsingularCell_of_atBoundaryLoop {S : NormalSystem E}
    (h : Nonempty (NonsingularCell S.atBoundaryLoop)) : Nonempty (NonsingularCell S) :=
  h.map NonsingularCell.ofAtBoundaryLoop

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/NormalBasepoint.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskTower.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_embeddedDisk_of_stallings_induction
    (lemmaTwo :
      ∀ {M M' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin M))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin M'))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N)))
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have inductionStatement :
      ∀ k : ℕ, ∀ (M : ℕ) (R : NormalSystem (EuclideanSpace ℝ (Fin M))),
        R.complexity = k →
        R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
          frontier R.sourceComplex.space →
        R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k inductionHypothesis =>
        intro M R hcomplexity hproperR hbaseR
        by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
        · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
        · obtain ⟨M', T, ⟨reduction⟩, hbaseT, hproperT⟩ :=
            R.exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
              hproperR hbaseR sphereBoundary
          refine lemmaTwo reduction hproperT hbaseT ?_
          exact inductionHypothesis T.complexity
            (by simpa only [hcomplexity] using reduction.complexity_lt) M' T rfl hproperT hbaseT
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (inductionStatement S.atBoundaryLoop.complexity N S.atBoundaryLoop rfl hproper rfl)

theorem exists_embeddedDisk_of_stallings_induction_general
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have normalised : ∀ R : NormalSystem E,
      R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
        frontier R.sourceComplex.space →
      R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro R hproperR hbaseR
    by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
    · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
    · obtain ⟨M, T, ⟨reduction⟩, hbaseT, hproperT⟩ :=
        R.exists_doubleCoverReduction_of_boundaryComponent_not_isPLSphere
          hproperR hbaseR sphereBoundary
      exact lemmaTwo reduction hproperT hbaseT
        (exists_embeddedDisk_of_stallings_induction
          (fun reduction' hproper' hbase' hdisk' => lemmaTwo reduction' hproper' hbase' hdisk')
          T hproperT)
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (normalised S.atBoundaryLoop hproper rfl)

theorem nonempty_embeddedDisk_of_lemmaTwo_of_properness
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    (properness :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (S : NormalSystem F),
        S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
          frontier S.sourceComplex.space) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : NormalSystem E), Nonempty (NormalSystem.EmbeddedDisk S) :=
  fun S => exists_embeddedDisk_of_stallings_induction_general
    (fun reduction hproper' hbase' hdisk' => lemmaTwo reduction hproper' hbase' hdisk')
    S (properness S)

theorem moise252_of_lemmaTwo
    (lemmaTwo :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
        NormalSystem.DoubleCoverReduction S T →
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)) :
    Moise252 :=
  moise252_of_normalSystemDiskOfProper fun S hproper =>
    exists_embeddedDisk_of_stallings_induction_general lemmaTwo S hproper

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDiskTower.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoEndpoint.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

def LemmaTwoStatement : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))},
    NormalSystem.DoubleCoverReduction S T →
    T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
      frontier T.sourceComplex.space →
    T.basepoint = T.boundaryLoop 0 →
    Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)

theorem moise304_of_lemmaTwo (lemmaTwo : LemmaTwoStatement) : Moise304 :=
  moise304_of_moise252 (moise252_of_lemmaTwo lemmaTwo)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoEndpoint.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ComplexityInduction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

namespace NormalSingularSetTriangulation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM : Set M}

theorem nonempty_branch_of_complexity_ne_zero (T : NormalSingularSetTriangulation D BdM)
    (h : T.complexity ≠ 0) : Nonempty T.Branch := by
  rw [← not_isEmpty_iff]
  intro hempty
  let _ : Finite T.Branch := T.finite_branch
  have hclosed : T.closedBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  have hboundary : T.boundaryBranchCount = 0 :=
    Finite.card_eq_zero_iff.mpr (Subtype.isEmpty_of_false fun c _ => hempty.false c)
  exact h (Nat.add_eq_zero_iff.mpr ⟨hclosed, hboundary⟩)

end NormalSingularSetTriangulation

namespace NormalSingularCellData

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}

theorem doublePointSet_eq_empty_of_complexity_eq_zero (hD : NormalSingularCellData D BdM B)
    (h : hD.singularSet.complexity = 0) : doublePointSet D D.domain = ∅ :=
  (doublePointSet_eq_empty_iff_injOn D D.domain).mpr (hD.complexity_eq_zero_iff.mp h)

theorem exists_complexity_eq_zero_of_descendingSurgery_of_motive
    (motive : ∀ D₀ : SingularTwoCell M, NormalSingularCellData D₀ BdM B → Prop)
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 → motive D₀ hD₀ →
      ∃ S : hD₀.DescendingSurgery, motive S.cell S.normal)
    (hD : NormalSingularCellData D BdM B) (hmotive : motive D hD) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧ motive D' hD' := by
  have key : ∀ n : ℕ, ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity = n → motive D₀ hD₀ →
      ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
        hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
        doublePointSet D' D'.domain = ∅ ∧ motive D' hD' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n inductionHypothesis =>
      intro D₀ hD₀ hn hD₀motive
      by_cases hzero : hD₀.singularSet.complexity = 0
      · exact ⟨D₀, hD₀, hzero, hD₀.complexity_eq_zero_iff.mp hzero,
          hD₀.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hD₀motive⟩
      · obtain ⟨S, hS⟩ := step D₀ hD₀ hzero hD₀motive
        refine inductionHypothesis S.normal.singularSet.complexity ?_ S.cell S.normal rfl hS
        rw [← hn]
        exact S.complexity_lt
  exact key hD.singularSet.complexity D hD rfl hmotive

theorem exists_complexity_eq_zero_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, -, -, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun D₀ _ => ∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N)
      (fun D₀ hD₀ hne hD₀loop => by
        obtain ⟨S, e, δ, hδ, hδN⟩ := step D₀ hD₀ hne hD₀loop
        exact ⟨S, e, δ, hδ, hδN⟩)
      hD hloop
  exact ⟨D', hD', hzero, hD'loop⟩

theorem exists_isNonsingular_of_descendingSurgery {X : Type v} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {N : Subgroup (FundamentalGroup X x)} {ρ : X → M}
    (step : ∀ (D₀ : SingularTwoCell M) (hD₀ : NormalSingularCellData D₀ BdM B),
      hD₀.singularSet.complexity ≠ 0 →
      (∃ (e : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D₀ (e θ)) ∧ ¬loopClassMeets δ x N) →
      ∃ (S : hD₀.DescendingSurgery) (e : loopCircle ≃ₜ frontier S.cell.domain)
        (δ : freeLoop X), (∀ θ, ρ (δ θ) = S.cell (e θ)) ∧ ¬loopClassMeets δ x N)
    (hD : NormalSingularCellData D BdM B)
    (hloop : ∃ (e : loopCircle ≃ₜ frontier D.domain) (δ : freeLoop X),
      (∀ θ, ρ (δ θ) = D (e θ)) ∧ ¬loopClassMeets δ x N) :
    ∃ (D' : SingularTwoCell M) (hD' : NormalSingularCellData D' BdM B),
      hD'.singularSet.complexity = 0 ∧ D'.IsNonsingular ∧
      doublePointSet D' D'.domain = ∅ ∧
      ∃ (e : loopCircle ≃ₜ frontier D'.domain) (δ : freeLoop X),
        (∀ θ, ρ (δ θ) = D' (e θ)) ∧ ¬loopClassMeets δ x N := by
  obtain ⟨D', hD', hzero, hD'loop⟩ :=
    exists_complexity_eq_zero_of_descendingSurgery step hD hloop
  exact ⟨D', hD', hzero, hD'.complexity_eq_zero_iff.mp hzero,
    hD'.doublePointSet_eq_empty_of_complexity_eq_zero hzero, hD'loop⟩

end NormalSingularCellData

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ComplexityInduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoSpine.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
def GeneralPositionInDoubleStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (G : SingularTwoCell (double 3 K).space)
      (β : ContinuousMap loopCircle (frontier G.domain))
      (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, Set.InjOn G U) →
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) →
      Set.range G.boundary ⊆ B →
      G '' G.domain ∩ Bd = Set.range G.boundary →
      MapsTo G G.domain C →
      G.domain ∩ G ⁻¹' Bd = frontier G.domain →
      Function.Surjective β →
      (∀ θ, ((G (β θ) : (double 3 K).space) : E × E × ℝ) = ι (γ θ)) →
      ¬loopClassMeets γ S.basepoint S.normalSubgroup →
      ∃ (A : SingularTwoCell (double 3 K).space) (_ : NormalSingularCellData A Bd B),
        A.domain = G.domain ∧ MapsTo A A.domain C ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

open Classical in
def DescentStepStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (D₀ : SingularTwoCell (double 3 K).space) (hD₀ : NormalSingularCellData D₀ Bd B),
      hD₀.singularSet.complexity ≠ 0 →
      MapsTo D₀ D₀.domain C →
      (∀ z ∈ Set.range D₀.boundary, B ∈ 𝓝[Bd] z) →
      (∃ (c : loopCircle ≃ₜ frontier D₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
        (∀ θ, ((D₀ (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
          ¬loopClassMeets δ S.basepoint S.normalSubgroup) →
      ∃ Sg : hD₀.DescendingSurgery,
        MapsTo Sg.cell Sg.cell.domain C ∧
        (∀ z ∈ Set.range Sg.cell.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier Sg.cell.domain)
          (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((Sg.cell (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

theorem lemmaTwoStatement_of_generalPosition_of_descentStep
    (generalPosition : GeneralPositionInDoubleStatement)
    (descentStep : DescentStepStatement) :
    LemmaTwoStatement := by
  classical
  intro F _ _ _ M S T R _ _ hdisk
  obtain ⟨D⟩ := hdisk
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
  let B := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' S.boundaryNeighborhood.space)
  obtain ⟨G, γ, q, β, -, -, -, hmapC, hproperC, hloc, hcard, havoid, hβsurj, hβ⟩ :=
    R.toDoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift D
  have hfrontC : frontier C = Bd := by
    have hC : C = ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
        (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space := by
      rw [glued₂_space]
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  have havoidγ : ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
    have h := havoid
    rw [normalSystemLoopConjugacyClass_eq_conjugacyClass γ q] at h
    exact h
  have hBsub : Set.range G.boundary ⊆ B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    exact ⟨(γ θ : F), (γ θ).2, (hβ θ).symm⟩
  have hproperBd : G.domain ∩ G ⁻¹' Bd = frontier G.domain := by
    rw [← hfrontC]
    exact hproperC
  have hinterBd : G '' G.domain ∩ Bd = Set.range G.boundary := by
    rw [← image_inter_preimage, hproperBd]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  obtain ⟨A, hA, -, hAside, hAbuffer, hAloop⟩ :=
    generalPosition S G β γ (Covering.isLocallyInjective_domRestrict_iff.mp hloc) hcard
      hBsub hinterBd hmapC hproperBd hβsurj hβ havoidγ
  obtain ⟨A', hA', -, hnonsingular, -, hside, -, hloop⟩ :=
    NormalSingularCellData.exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun A₀ _ => MapsTo A₀ A₀.domain C ∧
        (∀ z ∈ Set.range A₀.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A₀ (c θ) : (double 3 K).space) : F × F × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup)
      (fun A₀ hA₀ hcomplexity hmotive =>
        descentStep S A₀ hA₀ hcomplexity hmotive.1 hmotive.2.1 hmotive.2.2)
      hA ⟨hAside, hAbuffer, hAloop⟩
  refine S.exists_embeddedDisk_of_nonsingular_two_cell_in_double A' hnonsingular ?_
    hA'.image_inter_boundary hloop
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hside hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoSpine.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoBuffered.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def LemmaTwoBufferedStatement : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : ℕ} {S : NormalSystem F} {T : NormalSystem (EuclideanSpace ℝ (Fin M))}
    (R : NormalSystem.DoubleCoverReduction S T),
    T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
      frontier T.sourceComplex.space →
    T.basepoint = T.boundaryLoop 0 →
    (∀ x ∈ T.boundaryNeighborhood.space,
      S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) →
    Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S)

theorem lemmaTwoBufferedStatement_of_lemmaTwoStatement (lemmaTwo : LemmaTwoStatement) :
    LemmaTwoBufferedStatement :=
  fun R hproper hbase _ hdisk => lemmaTwo R hproper hbase hdisk

theorem exists_embeddedDisk_of_stallings_induction_buffered
    (lemmaTwo :
      ∀ {M M' : ℕ} {S : NormalSystem (EuclideanSpace ℝ (Fin M))}
        {T : NormalSystem (EuclideanSpace ℝ (Fin M'))}
        (R : NormalSystem.DoubleCoverReduction S T),
        T.sourceComplex.space ∩ T.singularMap ⁻¹' T.boundaryComplex.space =
          frontier T.sourceComplex.space →
        T.basepoint = T.boundaryLoop 0 →
        (∀ x ∈ T.boundaryNeighborhood.space,
          S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (R.projection x)) →
        Nonempty (NormalSystem.EmbeddedDisk T) → Nonempty (NormalSystem.EmbeddedDisk S))
    {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N)))
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have inductionStatement :
      ∀ k : ℕ, ∀ (M : ℕ) (R : NormalSystem (EuclideanSpace ℝ (Fin M))),
        R.complexity = k →
        R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
          frontier R.sourceComplex.space →
        R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k inductionHypothesis =>
        intro M R hcomplexity hproperR hbaseR
        by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
        · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
        · obtain ⟨M', T, reduction, hbaseT, hproperT, hbufferT⟩ :=
            R.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
              hproperR hbaseR sphereBoundary
          refine lemmaTwo reduction hproperT hbaseT hbufferT ?_
          exact inductionHypothesis T.complexity
            (by simpa only [hcomplexity] using reduction.complexity_lt) M' T rfl hproperT hbaseT
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (inductionStatement S.atBoundaryLoop.complexity N S.atBoundaryLoop rfl hproper rfl)

theorem exists_embeddedDisk_of_stallings_induction_general_buffered
    (lemmaTwo : LemmaTwoBufferedStatement)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E)
    (hproper : S.sourceComplex.space ∩ S.singularMap ⁻¹' S.boundaryComplex.space =
      frontier S.sourceComplex.space) :
    Nonempty (NormalSystem.EmbeddedDisk S) := by
  have normalised : ∀ R : NormalSystem E,
      R.sourceComplex.space ∩ R.singularMap ⁻¹' R.boundaryComplex.space =
        frontier R.sourceComplex.space →
      R.basepoint = R.boundaryLoop 0 → Nonempty (NormalSystem.EmbeddedDisk R) := by
    intro R hproperR hbaseR
    by_cases sphereBoundary : IsPLSphere 2 R.boundaryComponent
    · exact R.nonempty_embeddedDisk_of_isPLSphere_boundaryComponent sphereBoundary
    · obtain ⟨M, T, reduction, hbaseT, hproperT, hbufferT⟩ :=
        R.exists_doubleCoverReduction_boundary_mem_nhdsWithin_of_not_isPLSphere
          hproperR hbaseR sphereBoundary
      exact lemmaTwo reduction hproperT hbaseT hbufferT
        (exists_embeddedDisk_of_stallings_induction_buffered
          (fun reduction' hproper' hbase' hbuffer' hdisk' =>
            lemmaTwo reduction' hproper' hbase' hbuffer' hdisk')
          T hproperT)
  exact NormalSystem.nonempty_embeddedDisk_of_atBoundaryLoop
    (normalised S.atBoundaryLoop hproper rfl)

theorem moise252_of_lemmaTwoBuffered (lemmaTwo : LemmaTwoBufferedStatement) : Moise252 :=
  moise252_of_normalSystemDiskOfProper fun S hproper =>
    exists_embeddedDisk_of_stallings_induction_general_buffered lemmaTwo S hproper

theorem moise304_of_lemmaTwoBuffered (lemmaTwo : LemmaTwoBufferedStatement) : Moise304 :=
  moise304_of_moise252 (moise252_of_lemmaTwoBuffered lemmaTwo)

open Classical in
def GeneralPositionInDoubleBufferedStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : NormalSystem E),
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
    let B := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' S.boundaryNeighborhood.space)
    ∀ (G : SingularTwoCell (double 3 K).space)
      (β : ContinuousMap loopCircle (frontier G.domain))
      (γ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ x ∈ G.domain, ∃ U ∈ 𝓝[G.domain] x, Set.InjOn G U) →
      (∀ y, (G.domain ∩ G ⁻¹' {y}).encard ≤ 2) →
      Set.range G.boundary ⊆ B →
      (∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z) →
      G '' G.domain ∩ Bd = Set.range G.boundary →
      MapsTo G G.domain C →
      G.domain ∩ G ⁻¹' Bd = frontier G.domain →
      Function.Surjective β →
      (∀ θ, ((G (β θ) : (double 3 K).space) : E × E × ℝ) = ι (γ θ)) →
      ¬loopClassMeets γ S.basepoint S.normalSubgroup →
      ∃ (A : SingularTwoCell (double 3 K).space) (_ : NormalSingularCellData A Bd B),
        A.domain = G.domain ∧ MapsTo A A.domain C ∧
        (∀ z ∈ Set.range A.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A (c θ) : (double 3 K).space) : E × E × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup

theorem generalPositionInDoubleBufferedStatement_of_generalPositionInDoubleStatement
    (generalPosition : GeneralPositionInDoubleStatement) :
    GeneralPositionInDoubleBufferedStatement :=
  fun S G β γ hinj hfiber hsubset _ hinter hside hproper hsurj hparam havoid =>
    generalPosition S G β γ hinj hfiber hsubset hinter hside hproper hsurj hparam havoid

theorem lemmaTwoBufferedStatement_of_generalPosition_of_descentStep
    (generalPosition : GeneralPositionInDoubleBufferedStatement)
    (descentStep : DescentStepStatement) :
    LemmaTwoBufferedStatement := by
  classical
  intro F _ _ _ M S T R _ _ hbuffer hdisk
  obtain ⟨D⟩ := hdisk
  let K := S.manifoldComplex
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' (PiecewiseLinear.boundaryComplex 3 K).space)
  let B := ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
    (ι '' S.boundaryNeighborhood.space)
  let π : (double 3 K).space → F := fun x => glueSnd F F (x : F × F × ℝ)
  obtain ⟨G, γ, q, β, -, hγ, -, hmapC, hproperC, hloc, hcard, havoid, hβsurj, hβ⟩ :=
    R.toDoubleCoverDiagram.exists_projected_singular_two_cell_with_boundaryLoop_lift D
  have hfrontC : frontier C = Bd := by
    have hC : C = ((↑) : (double 3 K).space → F × F × ℝ) ⁻¹'
        (glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id).space := by
      rw [glued₂_space]
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K S.isManifold
  have havoidγ : ¬loopClassMeets γ S.basepoint S.normalSubgroup := by
    have h := havoid
    rw [normalSystemLoopConjugacyClass_eq_conjugacyClass γ q] at h
    exact h
  have hBsub : Set.range G.boundary ⊆ B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    exact ⟨(γ θ : F), (γ θ).2, (hβ θ).symm⟩
  have hproperBd : G.domain ∩ G ⁻¹' Bd = frontier G.domain := by
    rw [← hfrontC]
    exact hproperC
  have hinterBd : G '' G.domain ∩ Bd = Set.range G.boundary := by
    rw [← image_inter_preimage, hproperBd]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  have hπcont : Continuous π := continuous_glueSnd.comp continuous_subtype_val
  have hπι : ∀ x ∈ K.space, glueSnd F F (ι x) = x := fun x hx =>
    glueSnd_simplicialMap K (PiecewiseLinear.boundaryComplex 3 K) id hx
  have hγK : ∀ θ, (γ θ : F) ∈ K.space := fun θ =>
    PiecewiseLinear.boundaryComplex_space_subset 3 K
      (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (γ θ).property)
  have hγproj : ∀ θ, (γ θ : F) = R.projection (D.boundaryLoop θ) := by
    intro θ
    rw [hγ]
    exact R.boundaryMap_eq (D.boundaryLoop θ)
  have hbufferBd : ∀ z ∈ Set.range G.boundary, B ∈ 𝓝[Bd] z := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := hβsurj x
    have hval : ((G.boundary (β θ) : (double 3 K).space) : F × F × ℝ) = ι (γ θ) := hβ θ
    have hz : π (G.boundary (β θ)) = (γ θ : F) := by
      change glueSnd F F ((G.boundary (β θ) : (double 3 K).space) : F × F × ℝ) = (γ θ : F)
      rw [hval]
      exact hπι _ (hγK θ)
    have hp : S.boundaryNeighborhood.space ∈ 𝓝[S.boundaryComplex.space] (γ θ : F) := by
      rw [hγproj θ]
      exact hbuffer (D.boundaryLoop θ) (D.boundaryLoop θ).property
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨π ⁻¹' V, ?_, ?_⟩
    · apply hπcont.continuousAt.preimage_mem_nhds
      rw [hz]
      exact hV
    · rintro w ⟨hwV, b, hb, hbw⟩
      have hπw : π w = b := by
        change glueSnd F F ((w : (double 3 K).space) : F × F × ℝ) = b
        rw [← hbw]
        exact hπι b (PiecewiseLinear.boundaryComplex_space_subset 3 K hb)
      refine ⟨b, hVsub ⟨?_, hb⟩, hbw⟩
      rw [← hπw]
      exact hwV
  obtain ⟨A, hA, -, hAside, hAbuffer, hAloop⟩ :=
    generalPosition S G β γ (Covering.isLocallyInjective_domRestrict_iff.mp hloc) hcard
      hBsub hbufferBd hinterBd hmapC hproperBd hβsurj hβ havoidγ
  obtain ⟨A', hA', -, hnonsingular, -, hside, -, hloop⟩ :=
    NormalSingularCellData.exists_complexity_eq_zero_of_descendingSurgery_of_motive
      (fun A₀ _ => MapsTo A₀ A₀.domain C ∧
        (∀ z ∈ Set.range A₀.boundary, B ∈ 𝓝[Bd] z) ∧
        ∃ (c : loopCircle ≃ₜ frontier A₀.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
          (∀ θ, ((A₀ (c θ) : (double 3 K).space) : F × F × ℝ) = ι (δ θ)) ∧
            ¬loopClassMeets δ S.basepoint S.normalSubgroup)
      (fun A₀ hA₀ hcomplexity hmotive =>
        descentStep S A₀ hA₀ hcomplexity hmotive.1 hmotive.2.1 hmotive.2.2)
      hA ⟨hAside, hAbuffer, hAloop⟩
  refine S.exists_embeddedDisk_of_nonsingular_two_cell_in_double A' hnonsingular ?_
    hA'.image_inter_boundary hloop
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact hside hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/LemmaTwoBuffered.lean ======
