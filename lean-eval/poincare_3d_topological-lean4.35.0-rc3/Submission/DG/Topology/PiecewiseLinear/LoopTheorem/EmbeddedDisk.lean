-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BoundaryInwardPush
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.DoubleCoverProjection
import Submission.DG.Topology.PiecewiseLinear.BoundaryLocalEmbedding
import Submission.DG.Topology.PiecewiseLinear.BallFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem NonsingularCell.exists_isPLHomeomorphOn_eqOn_boundary
    {S : NormalSystem E} (D : NonsingularCell S) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → E,
      IsPLHomeomorphOn f D.sourceComplex.space (f '' D.sourceComplex.space) ∧
      MapsTo f D.sourceComplex.space S.manifoldComplex.space ∧
      EqOn f (simplicialMap D.sourceComplex D.vertexMap) (frontier D.sourceComplex.space) ∧
      D.sourceComplex.space ∩ f ⁻¹' S.boundaryComplex.space = frontier D.sourceComplex.space ∧
      f '' D.sourceComplex.space ∩ S.boundaryComplex.space = f '' frontier D.sourceComplex.space ∧
      range (fun θ => (D.boundaryLoop θ : E)) = f '' frontier D.sourceComplex.space := by
  let _ : Finite D.sourceComplex.faces := D.finite_source.to_subtype
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  have hfront : frontier D.sourceComplex.space ⊆ D.sourceComplex.space :=
    frontier_subset_closure.trans (isPolyhedron_space D.sourceComplex).isClosed.closure_eq.subset
  have hmap := simplicialMap_mapsTo D.sourceComplex S.manifoldComplex D.vertexMap D.source_faces_map
  have hb : MapsTo (simplicialMap D.sourceComplex D.vertexMap) (frontier D.sourceComplex.space)
      (PiecewiseLinear.boundaryComplex 3 S.manifoldComplex).space := by
    intro x hx
    have hrange : simplicialMap D.sourceComplex D.vertexMap x ∈
        range (fun θ => (D.boundaryLoop θ : E)) := D.boundary_range.symm ▸ ⟨x, hx, rfl⟩
    obtain ⟨θ, hθ⟩ := hrange
    rw [← hθ]
    exact derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (D.boundaryLoop θ).2
  obtain ⟨f, hf, hfmap, hfix, hpre, hinter⟩ :=
    S.isManifold.exists_isPLHomeomorphOn_eqOn_preimage_boundary S.manifoldComplex
      (isPolyhedron_space D.sourceComplex) D.source_isPLBall.isPLSphere_frontier.isPolyhedron
      hfront (isPiecewiseAffineOn_simplicialMap D.sourceComplex D.vertexMap) D.nonsingular hmap hb
  have himage := hfix.image_eq
  exact ⟨f, hf, hfmap, hfix, hpre, hinter.trans himage.symm,
    D.boundary_range.trans himage.symm⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem DoubleCoverDiagram.preimage_boundaryComplex_subset
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T) :
    T.manifoldComplex.space ∩ R.projection ⁻¹' S.boundaryComplex.space ⊆
      T.boundaryComplex.space := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ : Finite T.manifoldComplex.faces := T.manifoldComplex_faces_finite.to_subtype
  have hpl := R.isPiecewiseAffineOn_projection.mono_of_isPolyhedron
    (isPolyhedron_space T.manifoldComplex) T.manifoldComplex_space_subset_ambient
  obtain ⟨hloc, -⟩ := Covering.locally_injective_fiber_le_of_isCoveringMap_restrict
    R.isCoveringMap (fun _ => rfl) (continuous_id.continuousOn (s := T.manifoldComplex.space))
    (Function.injective_id.injOn) T.manifoldComplex_space_subset_ambient
    (fun y => (R.fiber_card y).le)
  exact hpl.preimage_boundaryComplex_subset_of_isLocallyInjective T.manifoldComplex
    S.manifoldComplex T.isManifold S.isManifold
    (R.projection_mapsTo.mono_left T.manifoldComplex_space_subset_ambient)
    (Covering.isLocallyInjective_domRestrict_iff.mpr hloc)

open Classical in
theorem DoubleCoverDiagram.exists_projected_disk_with_boundary
    {S : NormalSystem E} {T : NormalSystem F} (R : DoubleCoverDiagram S T)
    (D : NonsingularCell T) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → F) (f : EuclideanSpace ℝ (Fin 2) → E)
      (γ : freeLoop S.boundaryNeighborhoodSpace) (q : Path S.basepoint (γ 0)),
      IsPLHomeomorphOn g D.sourceComplex.space (g '' D.sourceComplex.space) ∧
      MapsTo g D.sourceComplex.space T.manifoldComplex.space ∧
      EqOn g (simplicialMap D.sourceComplex D.vertexMap) (frontier D.sourceComplex.space) ∧
      f = R.projection ∘ g ∧ IsPiecewiseAffineOn f D.sourceComplex.space ∧
      MapsTo f D.sourceComplex.space S.manifoldComplex.space ∧
      (∀ x ∈ D.sourceComplex.space, ∃ U ∈ 𝓝[D.sourceComplex.space] x, InjOn f U) ∧
      (∀ y, (D.sourceComplex.space ∩ f ⁻¹' {y}).encard ≤ 2) ∧
      D.sourceComplex.space ∩ f ⁻¹' S.boundaryComplex.space = frontier D.sourceComplex.space ∧
      f '' D.sourceComplex.space ∩ S.boundaryComplex.space = f '' frontier D.sourceComplex.space ∧
      range (fun θ => (γ θ : E)) = f '' frontier D.sourceComplex.space ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass S.basepoint γ q) S.normalSubgroup := by
  obtain ⟨g, hg, hgmap, hgfix, hgpre, -, -⟩ := D.exists_isPLHomeomorphOn_eqOn_boundary
  obtain ⟨f, γ, q, hfg, hf, hfmap, hloc, htwo, hboundary, havoid⟩ :=
    R.exists_projected_disk_of_embedding D hg.isPiecewiseAffineOn hg.bijOn.injOn hgmap hgfix
  have hfront : frontier D.sourceComplex.space ⊆ D.sourceComplex.space :=
    frontier_subset_closure.trans D.source_isPLBall.isPolyhedron.isClosed.closure_eq.subset
  have hfb : MapsTo f (frontier D.sourceComplex.space) S.boundaryComplex.space := by
    intro x hx
    obtain ⟨θ, hθ⟩ := hboundary.symm.subset ⟨x, hx, rfl⟩
    rw [← hθ]
    exact derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex (γ θ).2
  have hpre : D.sourceComplex.space ∩ f ⁻¹' S.boundaryComplex.space =
      frontier D.sourceComplex.space := by
    apply Subset.antisymm
    · rintro x ⟨hx, hfx⟩
      have hgx : g x ∈ T.boundaryComplex.space :=
        R.preimage_boundaryComplex_subset ⟨hgmap hx, by
          simpa only [mem_preimage, hfg, Function.comp_apply] using hfx⟩
      exact hgpre.subset ⟨hx, hgx⟩
    · exact fun x hx => ⟨hfront hx, hfb hx⟩
  refine ⟨g, f, γ, q, hg, hgmap, hgfix, hfg, hf, hfmap, hloc, htwo, hpre, ?_, hboundary, havoid⟩
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hfx⟩
    exact ⟨x, hpre.subset ⟨hx, hfx⟩, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    exact ⟨⟨x, hfront hx, rfl⟩, hfb hx⟩
end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/ProjectedBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
structure EmbeddedDisk (S : NormalSystem E) where
  domain : Set (EuclideanSpace ℝ (Fin 2))
  isPLBall_domain : IsPLBall 2 domain
  map : EuclideanSpace ℝ (Fin 2) → E
  isPLHomeomorphOn : IsPLHomeomorphOn map domain (map '' domain)
  mapsTo : MapsTo map domain S.manifoldComplex.space
  boundaryLoop : freeLoop S.boundaryNeighborhoodSpace
  boundary_range : range (fun θ => (boundaryLoop θ : E)) = map '' frontier domain
  boundary_preimage : domain ∩ map ⁻¹' S.boundaryComplex.space = frontier domain
  connector : Path S.basepoint (boundaryLoop 0)
  loopClass_avoids_normal :
    ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass S.basepoint boundaryLoop connector) S.normalSubgroup

theorem EmbeddedDisk.image_inter_boundaryComplex {S : NormalSystem E} (D : EmbeddedDisk S) :
    D.map '' D.domain ∩ S.boundaryComplex.space = D.map '' frontier D.domain := by
  rw [← image_inter_preimage, D.boundary_preimage]

open Classical in
theorem EmbeddedDisk.exists_boundaryLoop_of_comap {S : NormalSystem E} (D : EmbeddedDisk S)
    {V : Set E} (β : C(S.boundaryNeighborhoodSpace, V))
    (hβ : ∀ x, (β x : E) = (x : E)) {y : V} (hb : β S.basepoint = y)
    (N : Subgroup (FundamentalGroup V y)) [N.Normal]
    (hN : S.normalSubgroup = N.comap (FundamentalGroup.mapOfEq β hb)) :
    ∃ (γ : freeLoop V) (r : Path y (γ 0)),
      range (fun θ => (γ θ : E)) = D.map '' frontier D.domain ∧
      ¬conjugacyClassMeets (normalSystemLoopConjugacyClass y γ r) N := by
  let γ := β.comp D.boundaryLoop
  let r : Path y (γ 0) := (D.connector.map β.continuous).cast hb.symm rfl
  have hrange : range (fun θ => (γ θ : E)) = D.map '' frontier D.domain := by
    rw [← D.boundary_range]
    congr 1
    funext θ
    exact hβ (D.boundaryLoop θ)
  have havoid : ¬conjugacyClassMeets
      (normalSystemLoopConjugacyClass S.basepoint D.boundaryLoop D.connector)
      (N.comap (FundamentalGroup.mapOfEq β hb)) := by
    rw [← hN]
    exact D.loopClass_avoids_normal
  exact ⟨γ, r, hrange,
    normalSystemLoopConjugacyClass_map_avoids β hb D.boundaryLoop D.connector N havoid⟩

variable [FiniteDimensional ℝ E]

theorem EmbeddedDisk.isPLBall_image {S : NormalSystem E} (D : EmbeddedDisk S) :
    IsPLBall 2 (D.map '' D.domain) :=
  D.isPLBall_domain.of_isPLHomeomorphOn D.isPLHomeomorphOn

open Classical in
noncomputable def NonsingularCell.embeddedDisk {S : NormalSystem E} (D : NonsingularCell S) :
    EmbeddedDisk S := by
  let h := D.exists_isPLHomeomorphOn_eqOn_boundary
  let f := Classical.choose h
  have hf := Classical.choose_spec h
  exact
    { domain := D.sourceComplex.space
      isPLBall_domain := D.source_isPLBall
      map := f
      isPLHomeomorphOn := hf.1
      mapsTo := hf.2.1
      boundaryLoop := D.boundaryLoop
      boundary_range := hf.2.2.2.2.2
      boundary_preimage := hf.2.2.2.1
      connector := D.connector
      loopClass_avoids_normal := D.loopClass_avoids_normal }

@[simp]
theorem NonsingularCell.embeddedDisk_domain {S : NormalSystem E} (D : NonsingularCell S) :
    D.embeddedDisk.domain = D.sourceComplex.space :=
  rfl

@[simp]
theorem NonsingularCell.embeddedDisk_boundaryLoop {S : NormalSystem E} (D : NonsingularCell S) :
    D.embeddedDisk.boundaryLoop = D.boundaryLoop :=
  rfl

open Classical in
theorem NonsingularCell.embeddedDisk_eqOn_boundary {S : NormalSystem E} (D : NonsingularCell S) :
    EqOn D.embeddedDisk.map (simplicialMap D.sourceComplex D.vertexMap)
      (frontier D.sourceComplex.space) :=
  (Classical.choose_spec D.exists_isPLHomeomorphOn_eqOn_boundary).2.2.1

open Classical in
theorem EmbeddedDisk.preimage_boundaryComplex_eq {S : NormalSystem E} (D : EmbeddedDisk S)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hSK : S.manifoldComplex.space ⊆ K.space)
    (hBK : S.boundaryNeighborhood.space ⊆ (PiecewiseLinear.boundaryComplex 3 K).space) :
    D.domain ∩ D.map ⁻¹' (PiecewiseLinear.boundaryComplex 3 K).space = frontier D.domain := by
  let _ : Finite S.manifoldComplex.faces := S.manifoldComplex_faces_finite.to_subtype
  apply Subset.antisymm
  · rintro x ⟨hx, hfx⟩
    exact D.boundary_preimage.subset ⟨hx,
      inter_boundaryComplex_space_subset_of_subset K S.manifoldComplex
        hK S.isManifold hSK ⟨D.mapsTo hx, hfx⟩⟩
  · intro x hx
    obtain ⟨θ, hθ⟩ := D.boundary_range.symm.subset (mem_image_of_mem D.map hx)
    refine ⟨D.boundary_preimage.superset hx |>.1, ?_⟩
    change D.map x ∈ (PiecewiseLinear.boundaryComplex 3 K).space
    rw [← hθ]
    exact hBK (D.boundaryLoop θ).2

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/EmbeddedDisk.lean ======
