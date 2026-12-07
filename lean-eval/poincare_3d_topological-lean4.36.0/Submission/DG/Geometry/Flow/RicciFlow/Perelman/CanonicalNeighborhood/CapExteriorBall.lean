-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphericalCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExterior.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExteriorBall.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientPositive
import Submission.DG.Geometry.Curvature.PositiveRicciCover
import Submission.DG.Geometry.Comparison.BonnetMyers.SectionalRicci
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Connected.OpenPartition
import Submission.DG.Topology.Embedding.LocalSeparation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
import Submission.DG.Topology.SphereSeparation.HalfSpaceClosure
import Submission.DG.Topology.Covering.SphericalBall
import Submission.DG.Topology.ProjectiveSpace.SmoothNonembedding
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphericalCover.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem exists_spherical_cover_of_compact_ancientKappa
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M] :
    (∃ p : DifferentialGeometry.Topology.SphereThree → F.M,
      IsCoveringMap p ∧ Function.Surjective p ∧ IsLocalDiffeomorph (𝓡 3) I3 ∞ p) ∧
      ∀ x : F.M, Finite (FundamentalGroup F.M x) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hpos := ancientKappa_curvatureOperatorPositive_of_compact F hF hdim
  have hric : positiveRicciMetric (F.S.base.metric 0) := by
    intro x v hv
    rw [metricRicciAt_apply_eq_ricciTensor]
    apply DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_pos_of_sec
      (F.S.base.metric 0) x (by rw [hdim]; norm_num) ?_ hv
    intro a b ha hb hab
    apply (curvatureOperatorPositiveAt_iff_sectional (F.S.base.metric 0) x hdim).mp (hpos 0 le_rfl x)
    rw [hab, zero_pow (by norm_num), sub_zero]
    exact mul_pos ((F.S.base.metric 0).pos x a ha) ((F.S.base.metric 0).pos x b hb)
  exact DifferentialGeometry.Geometry.exists_spherical_cover_of_admits_positive_ricci
    ⟨inferInstance, hF.connected, inferInstance, hdim⟩ ⟨F.S.base.metric 0, hric⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CompactAncientSphericalCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExterior.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.outer_boundary_isSmoothEmbedding (cap : LocalCap S eps x t U) :
    Manifold.IsSmoothEmbedding I2 I3 ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
  let f : Sphere 2 → Cylinder := fun z => (z, 1)
  have hf : Manifold.IsSmoothEmbedding I2 IC ∞ f :=
    (Manifold.IsSmoothEmbedding.id : Manifold.IsSmoothEmbedding I2 I2 ∞ (Prod.fst ∘ f)).of_comp
      (J := IC) (by simp) (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hsrc (z : Sphere 2) : f z ∈ cap.tubeMap.source :=
    cap.tube_domain ⟨mem_univ _, zero_le_one, le_rfl⟩
  have hcont : ContMDiff I2 I3 ∞ (cap.tubeMap ∘ f) :=
    contMDiffOn_univ.mp (cap.tubeMap.contMDiffOn_toFun.comp hf.contMDiff.contMDiffOn
      (fun z _ => hsrc z))
  have hinj : Function.Injective (cap.tubeMap ∘ f) := by
    intro a b hab
    exact congrArg Prod.fst (cap.tubeMap.toPartialEquiv.injOn (hsrc a) (hsrc b) hab)
  refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp) hcont ?_,
    (hcont.continuous.isClosedEmbedding hinj).isEmbedding⟩
  intro z
  change Function.Injective (mfderiv I2 I3 (cap.tubeMap ∘ f) z)
  have hlocal := cap.tubeMap.isLocalDiffeomorphAt IC I3 ∞ (hsrc z)
  rw [mfderiv_comp z (hlocal.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiable (by simp) z)]
  exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((hf.isImmersion.isImmersionAt z).mfderiv_injective (by simp))

omit [T2Space M] [SigmaCompactSpace M] in
theorem LocalCap.range_outer_boundary_eq (cap : LocalCap S eps x t U) :
    range (fun z : Sphere 2 => cap.tubeMap (z, 1)) = frontier U := by
  rw [← cap.outer_boundary]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨⟨z, s⟩, hs, rfl⟩
    have hs1 : s = 1 := hs.2
    rw [hs1]
    exact mem_range_self z

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.isConnected_interior_and_compl [PreconnectedSpace M]
    (cap : LocalCap S eps x t U) : IsConnected (interior U) ∧ IsConnected Uᶜ := by
  let _ : ConnectedSpace (Sphere 2) := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  have hi : (interior U).Nonempty := ⟨x, cap.core_inside (interior_subset cap.center_inside)⟩
  have hfront : (frontier U).Nonempty := by
    let p : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    refine ⟨cap.tubeMap (p, 1), ?_⟩
    rw [← cap.outer_boundary]
    exact ⟨(p, 1), ⟨mem_univ _, rfl⟩, rfl⟩
  have hext : Uᶜ.Nonempty := by
    by_contra h
    have hU : U = univ := eq_univ_of_forall fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    simp only [hU, frontier_univ, Set.not_nonempty_empty] at hfront
  have hcover : interior U ∪ Uᶜ = (frontier U)ᶜ := by
    rw [compl_frontier_eq_union_interior, hc.isOpen_compl.interior_eq]
  have hcard : ENat.card (ConnectedComponents ↥(interior U ∪ Uᶜ)) ≤ 2 := by
    rw [hcover, ← cap.range_outer_boundary_eq]
    exact cap.outer_boundary_isSmoothEmbedding.card_connectedComponents_compl_le_two_of_compact
      (by simp [ThreeSpace])
  exact DifferentialGeometry.Topology.isConnected_open_partition_of_card_connectedComponents_le_two
    isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hi hext hcard

omit [SigmaCompactSpace M] in
theorem LocalCap.complementary_region [PreconnectedSpace M] [CompactSpace M]
    (cap : LocalCap S eps x t U) :
    IsOpen Uᶜ ∧ IsConnected Uᶜ ∧ IsCompact (closure Uᶜ) ∧
      IsConnected (closure Uᶜ) ∧ closure Uᶜ = (interior U)ᶜ ∧
      frontier Uᶜ = frontier U ∧ U ∪ closure Uᶜ = univ ∧ U ∩ closure Uᶜ = frontier U ∧
      range (fun z : Sphere 2 => cap.tubeMap (z, 1)) = frontier Uᶜ ∧
      Manifold.IsSmoothEmbedding I2 I3 ∞ (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  have hext := cap.isConnected_interior_and_compl.2
  refine ⟨hc.isOpen_compl, hext, isClosed_closure.isCompact, hext.closure,
    closure_compl, frontier_compl U, ?_, ?_, ?_, cap.outer_boundary_isSmoothEmbedding⟩
  · rw [closure_compl]
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · exact Or.inr fun h => hy (interior_subset h)
  · rw [closure_compl, hc.frontier_eq]
    rfl
  · rw [frontier_compl]
    exact cap.range_outer_boundary_eq

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end

section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}
  {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.interior_closure_compl (cap : LocalCap S eps x t U) :
    interior (closure Uᶜ) = Uᶜ := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  rw [closure_compl, interior_compl]
  exact congrArg compl (by simpa only [hK] using K.regular_closed)

theorem LocalCap.frontier_closure_compl (cap : LocalCap S eps x t U) :
    frontier (closure Uᶜ) = frontier U := by
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  calc
    frontier (closure Uᶜ) = closure Uᶜ \ Uᶜ := by
      rw [frontier, closure_closure, cap.interior_closure_compl]
    _ = frontier Uᶜ := by rw [frontier, hc.isOpen_compl.interior_eq]
    _ = frontier U := frontier_compl U

theorem LocalCap.nonempty_smoothSideClosure_compl (cap : LocalCap S eps x t U) :
    Nonempty (SmoothSideClosure Uᶜ (frontier U)) := by
  obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
  have hregular : closure (interior U) = U := by
    simpa only [hK] using K.regular_closed
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  let e : Sphere 2 → M := fun z => cap.tubeMap (z, 1)
  have he : Manifold.IsSmoothEmbedding I2 I3 ∞ e := cap.outer_boundary_isSmoothEmbedding
  have hrange : range e = frontier U := cap.range_outer_boundary_eq
  have hBclosure : closure Uᶜ = Uᶜ ∪ range e := by
    rw [hrange, ← frontier_compl U]
    exact closure_eq_self_union_frontier _
  have hCclosure : closure (interior U) = interior U ∪ range e := by
    rw [hregular, hrange, ← closure_eq_interior_union_frontier, hc.closure_eq]
  have hnormal (z : Sphere 2) : Nonempty (EmbeddedSphereSideNormalChart e Uᶜ z) := by
    apply exists_embeddedSphereSideNormalChart_of_isOpen_side he hc.isOpen_compl isOpen_interior
      ?_ ?_ ?_ hBclosure hCclosure z
    · rw [hrange]
      exact compl_subset_compl.mpr (hc.frontier_subset)
    · exact (disjoint_compl_right.mono_left interior_subset).symm
    · rw [hrange, compl_frontier_eq_union_interior, hc.isOpen_compl.interior_eq, union_comm]
  have hresult : Nonempty (SmoothSideClosure Uᶜ (range e)) :=
    ⟨smoothSideClosure hc.isOpen_compl hBclosure hnormal⟩
  rwa [hrange] at hresult

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExterior.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExteriorBall.lean ======
section


section
set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem eq_of_connected_open_of_frontier_eq
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hcA : IsPreconnected A) (hcB : IsPreconnected B)
    (hF : frontier A = frontier B) (hAB : (A ∩ B).Nonempty) : A = B := by
  have hdis : Disjoint A (frontier B) := by
    rw [← hF]
    simpa only [hA.interior_eq] using (disjoint_interior_frontier (s := A))
  have hdis' : Disjoint B (frontier A) := by
    rw [hF]
    simpa only [hB.interior_eq] using (disjoint_interior_frontier (s := B))
  exact ((DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
    hcA hAB hdis).trans interior_subset).antisymm
      ((DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
        hcB (by simpa only [inter_comm] using hAB) hdis').trans interior_subset)

theorem LocalCap.exists_exterior_ball_of_compact_ancientKappa_of_projective_slice
    (F : PointedFlowData.{u, 0, 0} I3 ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    {eps t : ℝ} {x : F.M} {U : Set F.M} (cap : LocalCap F.S eps x t U)
    (rp : SphereAntipodalQuotient → F.M)
    (hrp : Manifold.IsSmoothEmbedding I2 I3 ∞ rp) (hrpU : range rp ⊆ U) :
    ∃ G : PartialDiffeomorph I3 I3 ThreeSpace F.M ∞,
      Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
      G '' Metric.ball (0 : ThreeSpace) 1 = Uᶜ ∧
      G '' Metric.closedBall (0 : ThreeSpace) 1 = closure Uᶜ ∧
      G '' Metric.sphere (0 : ThreeSpace) 1 = frontier U := by
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨⟨p, hp, honto, hlocal⟩, _hpi⟩ := exists_spherical_cover_of_compact_ancientKappa F hF
  have hxU : x ∈ interior U := cap.core_inside (interior_subset cap.center_inside)
  have hxout : x ∉ range (fun z : Sphere 2 => cap.tubeMap (z, 1)) := by
    rw [cap.range_outer_boundary_eq]
    exact fun h => disjoint_interior_frontier.le_bot ⟨hxU, h⟩
  obtain ⟨G, hG, hGs⟩ := DifferentialGeometry.Topology.exists_ball_chart_of_spherical_cover
    hp honto hlocal (fun z : Sphere 2 => cap.tubeMap (z, 1)) cap.outer_boundary_isSmoothEmbedding hxout
  rw [cap.range_outer_boundary_eq] at hGs
  let B := G '' Metric.ball (0 : ThreeSpace) 1
  have hbs : Metric.ball (0 : ThreeSpace) 1 ⊆ G.source := Metric.ball_subset_closedBall.trans hG
  have hBo : IsOpen B := DifferentialGeometry.image_opens_isOpen G (U := ⟨_, Metric.isOpen_ball⟩) hbs
  have hBc : IsConnected B := ((convex_ball (0 : ThreeSpace) (1 : ℝ)).isConnected
    ⟨0, Metric.mem_ball_self zero_lt_one⟩).image G (G.contMDiffOn_toFun.continuousOn.mono hbs)
  have hKc : IsCompact (G '' Metric.closedBall (0 : ThreeSpace) 1) :=
    (isCompact_closedBall (0 : ThreeSpace) 1).image_of_continuousOn
      (G.contMDiffOn_toFun.continuousOn.mono hG)
  have hBcl : closure B = G '' Metric.closedBall (0 : ThreeSpace) 1 := by
    apply subset_antisymm
    · exact closure_minimal (image_mono Metric.ball_subset_closedBall) hKc.isClosed
    · have hc : ContinuousOn G (closure (Metric.ball (0 : ThreeSpace) 1)) := by
        rw [closure_ball _ one_ne_zero]
        exact G.contMDiffOn_toFun.continuousOn.mono hG
      simpa only [closure_ball _ one_ne_zero] using hc.image_closure
  have hBfr : frontier B = frontier U := by
    rw [frontier, hBcl, hBo.interior_eq, ← hGs]
    apply subset_antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hnot⟩
      have hznot : z ∉ Metric.ball (0 : ThreeSpace) 1 := fun h => hnot (mem_image_of_mem _ h)
      refine ⟨z, ?_, rfl⟩
      rw [Metric.mem_sphere]
      exact le_antisymm hz (not_lt.mp hznot)
    · rintro y ⟨z, hz, rfl⟩
      have hzc : z ∈ Metric.closedBall (0 : ThreeSpace) 1 := hz.le
      refine ⟨mem_image_of_mem _ hzc, ?_⟩
      rintro ⟨w, hw, heq⟩
      have hwz : w = z := G.toPartialEquiv.injOn (hbs hw) (hG hzc) heq
      subst w
      exact (ne_of_lt hw) hz
  have hc : IsClosed U := cap.isCompact_carrier.isClosed
  have hUi := cap.isConnected_interior_and_compl
  have hfrontUi : frontier (interior U) = frontier U := by
    obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
    have hreg : closure (interior U) = U := by simpa only [hK] using K.regular_closed
    rw [frontier, hreg, interior_interior, hc.frontier_eq]
  have hBside : B = interior U ∨ B = Uᶜ := by
    obtain ⟨y, hy⟩ := hBc.nonempty
    have hyF : y ∉ frontier U := by
      rw [← hBfr]
      exact fun h => disjoint_interior_frontier.le_bot ⟨hBo.interior_eq.symm ▸ hy, h⟩
    have hycases : y ∈ interior U ∪ Uᶜ := by
      rw [← hc.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
      exact hyF
    rcases hycases with hyU | hyU
    · exact Or.inl (eq_of_connected_open_of_frontier_eq hBo isOpen_interior
        hBc.isPreconnected hUi.1.isPreconnected (hBfr.trans hfrontUi.symm) ⟨y, hy, hyU⟩)
    · exact Or.inr (eq_of_connected_open_of_frontier_eq hBo hc.isOpen_compl
        hBc.isPreconnected hUi.2.isPreconnected (hBfr.trans (frontier_compl U).symm) ⟨y, hy, hyU⟩)
  have hBext : B = Uᶜ := by
    rcases hBside with hinside | hout
    · have hUimage : U = G '' Metric.closedBall (0 : ThreeSpace) 1 := by
        obtain ⟨K, hK, _hx⟩ := cap.exists_compactDomain
        have hreg : closure (interior U) = U := by simpa only [hK] using K.regular_closed
        rw [← hBcl, hinside, hreg]
      apply False.elim
      apply SphereAntipodalQuotient.not_range_subset_partialDiffeomorph_target rp hrp G
      apply hrpU.trans
      rw [hUimage]
      rintro y ⟨z, hz, rfl⟩
      exact G.map_source' (hG hz)
    · exact hout
  exact ⟨G, hG, hBext, hBcl.symm.trans (congrArg closure hBext), hGs⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/CapExteriorBall.lean ======
