-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/EdgeSideCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingBlock.lean, DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionInAdaptedChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/GenericVertexMapLinesPlanes.lean, DifferentialGeometry/Topology/PiecewiseLinear/WallGenericVertexMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/EdgeCrossingBlock.lean, DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksOfWallGenericity.lean, DifferentialGeometry/Topology/PiecewiseLinear/NormalizationPreparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CutOutPieceOfClosureSubset.lean, DifferentialGeometry/Topology/PiecewiseLinear/GluedCellInAdaptedChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/TransitionSubdivisionOnOverlap.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCell.lean, DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/GeneralPositionInDoubleAssembly.lean, DifferentialGeometry/Topology/PiecewiseLinear/DoublePointFibreAgreement.lean, DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionInDouble.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GluedEdgeSides
import Submission.DG.Topology.PiecewiseLinear.TriangleCrossingBlock
import Submission.DG.Topology.PiecewiseLinear.WallProductBlocksStableOnFixedSubdivision
import Submission.DG.Topology.PiecewiseLinear.StableCrossingDoubleCrossing
import Submission.DG.Topology.PiecewiseLinear.GenericPlacementClauses
import Submission.DG.Topology.PiecewiseLinear.ProtectedSubdivisionStarInj
import Submission.DG.Topology.PiecewiseLinear.WallChartLocalPicture
import Submission.DG.Topology.PiecewiseLinear.GenericDoublePointSheets
import Submission.DG.Topology.PiecewiseLinear.SheetBlockAssembly
import Submission.DG.Topology.PiecewiseLinear.GluedCellGlobalInvariants
import Submission.DG.Topology.PiecewiseLinear.BallFrontier
import Submission.DG.Topology.PiecewiseLinear.SingularGeneralPosition
import Submission.DG.Topology.Covering.EmbeddedProjection
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary
import Submission.DG.Topology.PiecewiseLinear.ManifoldInvariance
import Submission.DG.Topology.PiecewiseLinear.GeneratedSubcomplex
import Submission.DG.Topology.PiecewiseLinear.DualCells
import Submission.DG.Topology.PiecewiseLinear.Triangulation
import Mathlib.Geometry.Manifold.LocalInvariantProperties
import Submission.DG.Topology.PiecewiseLinear.ControlledInwardPush
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Groupoid
import Submission.DG.Topology.PiecewiseLinear.LocallyFinitePLPastingManifold
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorph
import Submission.DG.Topology.PiecewiseLinear.PiecewiseAffineSimplicial
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.NormalCell
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.SingularSetLocalModel
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.MoiseChainPL
import Submission.DG.Topology.PiecewiseLinear.StableCrossingBlock
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoBuffered
import Submission.DG.Topology.PiecewiseLinear.CommonWallComplex
import Submission.DG.Topology.PiecewiseLinear.WallSystemBlocks
import Submission.DG.Topology.PiecewiseLinear.WallSystemCellTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EdgeSideCoordinates.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem exists_eq_add_smul_of_mem_openSimplex_pair {a b x : E} (hab : a ≠ b)
    (hx : x ∈ openSimplex ({a, b} : Finset E)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x = a + θ • (b - a) := by
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  rw [Finset.sum_pair hab] at hw₁ hwx
  have ha := hw₀ a (Finset.mem_insert_self a {b})
  have hb := hw₀ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨w b, hb, by linarith, ?_⟩
  rw [← hwx, show w a = 1 - w b by linarith]
  module

theorem pair_independent_of_affineIndependent_insert {a b c x : E}
    (hind : AffineIndependent ℝ ((↑) : ↥(insert c ({a, b} : Finset E)) → E)) (hab : a ≠ b)
    (hc : c ∉ ({a, b} : Finset E)) {θ : ℝ} (hx : x = a + θ • (b - a)) :
    ∀ α β : ℝ, α • (b - a) + β • (c - x) = 0 → α = 0 ∧ β = 0 := by
  intro α β h
  have hca : c ≠ a := fun hh => hc (by rw [hh]; exact Finset.mem_insert_self a {b})
  have hcb : c ≠ b := fun hh => hc (by
    rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hba : b ≠ a := hab.symm
  let w : E → ℝ := fun u => if u = a then 1 else 0
  let w' : E → ℝ := fun u => if u = a then 1 - (α - β * θ) - β else if u = b then α - β * θ
    else β
  have wc : w c = 0 := ite_eq_right hca
  have wa : w a = 1 := ite_eq_left rfl
  have wb : w b = 0 := ite_eq_right hba
  have w'c : w' c = β := by
    change (if c = a then 1 - (α - β * θ) - β else if c = b then α - β * θ else β) = β
    rw [ite_eq_right hca, ite_eq_right hcb]
  have w'a : w' a = 1 - (α - β * θ) - β := ite_eq_left rfl
  have w'b : w' b = α - β * θ := by
    change (if b = a then 1 - (α - β * θ) - β else if b = b then α - β * θ else β) = α - β * θ
    rw [ite_eq_right hba, ite_eq_left rfl]
  have hw : ∑ u ∈ insert c ({a, b} : Finset E), w u = 1 := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, wc, wa, wb]
    ring
  have hw' : ∑ u ∈ insert c ({a, b} : Finset E), w' u = 1 := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, w'c, w'a, w'b]
    ring
  have hcomb : ∑ u ∈ insert c ({a, b} : Finset E), w u • u =
      ∑ u ∈ insert c ({a, b} : Finset E), w' u • u := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, Finset.sum_insert hc, Finset.sum_pair hab,
      wc, wa, wb, w'c, w'a, w'b]
    have key : β • c + ((1 - (α - β * θ) - β) • a + (α - β * θ) • b) =
        a + (α • (b - a) + β • (c - x)) := by
      rw [hx]
      module
    rw [key, h]
    module
  have hww := eq_on_of_sum_smul_eq hind hw hw' hcomb
  have hc' := hww c (Finset.mem_insert_self c _)
  have hb' := hww b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b)))
  rw [wc, w'c] at hc'
  rw [wb, w'b, ← hc'] at hb'
  refine ⟨?_, hc'.symm⟩
  linarith

end General

section Plane

theorem exists_eq_insert_of_ssubset_of_card_eq_two
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {σ u : Finset (EuclideanSpace ℝ (Fin 2))} (hσ2 : σ.card = 2) (hu : u ∈ K.faces)
    (hσu : σ ⊆ u) (hne : u ≠ σ) : ∃ c, c ∉ σ ∧ u = insert c σ := by
  have h3 : u.card ≤ 3 := by
    have h := (K.indep hu).card_le_finrank_succ
    have h2' := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : u → EuclideanSpace ℝ (Fin 2))))
    rw [Fintype.card_coe] at h
    rw [finrank_euclideanSpace_fin] at h2'
    omega
  have hlt : σ.card < u.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hσu, fun h => hne h.symm⟩)
  obtain ⟨c, hc, hins⟩ := Finset.exists_eq_insert_iff.mpr ⟨hσu, by omega⟩
  exact ⟨c, hc, hins.symm⟩

theorem exists_edgeSideCoordinates (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hx : x ∈ openSimplex ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hc : c ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hτ : insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ K.faces) :
    ∃ (G : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
      x = a + θ • (b - a) ∧ (∀ α β : ℝ, G (α • (b - a) + β • (c - x)) = (α, β)) ∧
      (∀ ζ, ζ = (G ζ).1 • (b - a) + (G ζ).2 • (c - x)) ∧
      (∀ ζ, (G ζ).2 = 0 → ζ ∈ vectorSpan ℝ
        ((({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (G (a - x)).2 = 0 ∧ (G (b - x)).2 = 0 ∧ (G (c - x)).2 = 1 := by
  obtain ⟨θ, hθ0, hθ1, hxθ⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab hx
  have hen := pair_independent_of_affineIndependent_insert (K.indep hτ) hab hc hxθ
  obtain ⟨G, hG⟩ := exists_linearEquiv_prod_of_independent_pair finrank_euclideanSpace_fin hen
  have hdec : ∀ ζ, ζ = (G ζ).1 • (b - a) + (G ζ).2 • (c - x) := by
    intro ζ
    apply G.injective
    rw [hG]
  refine ⟨G, θ, hθ0, hθ1, hxθ, hG, hdec, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    rw [hdec ζ, hζ, zero_smul, add_zero, Finset.coe_pair, vectorSpan_pair]
    refine Submodule.smul_mem _ _ ?_
    have hmem : (a -ᵥ b) ∈ Submodule.span ℝ {a -ᵥ b} := Submodule.mem_span_singleton_self _
    have hneg := Submodule.neg_mem _ hmem
    rwa [vsub_eq_sub, neg_sub] at hneg
  · have h : a - x = (-θ) • (b - a) + (0 : ℝ) • (c - x) := by
      rw [hxθ]
      module
    rw [h, hG]
  · have h : b - x = (1 - θ) • (b - a) + (0 : ℝ) • (c - x) := by
      rw [hxθ]
      module
    rw [h, hG]
  · have h : c - x = (0 : ℝ) • (b - a) + (1 : ℝ) • (c - x) := by module
    rw [h, hG]

end Plane

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EdgeSideCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingBlock.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_boundaryEdgeSheet
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ≠ 0)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hpnn : ∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x))
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hSball : closure (interior S) = S) {σ : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hσ : σ ∈ R.faces) (h2 : σ.card = 2) (hσB : σ ⊆ Bv)
    (hx : x ∈ openSimplex σ) (hRnb : R.space ∈ 𝓝[S] x)
    (hfree : ∀ τ ∈ R.faces, x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ τ, v ∉ Ac.space) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (ε : ℝ), c ∉ σ ∧ insert c σ ∈ R.faces ∧
      EqOn (simplicialMap R φ) A' (convexHull ℝ ((insert c σ : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) ∧
      Function.Injective A'.linear ∧ 0 < ε ∧
      (∀ z ∈ ball x ε, z ∈ S ↔ 0 ≤ ℓ (A'.linear (z - x))) ∧
      (∀ z ∈ ball x ε, z ∈ S → z ∈ convexHull ℝ ((insert c σ : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ ζ, ℓ (A'.linear ζ) = 0 → ζ ∈ vectorSpan ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      0 < ℓ (φ c) := by
  have : Finite R.faces := hRsfin.to_subtype
  have hhull : ∀ {τ : Finset (EuclideanSpace ℝ (Fin 2))}, τ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hτ z hz => hsub.space_eq ▸ R.convexHull_subset_space hτ hz
  have hxh := openSimplex_subset_convexHull σ hx
  have hxL : x ∈ Lc.space :=
    convexHull_subset_of_subset_boundaryVertices hsub hBvL hpzero hσ hσB hxh
  have hxfr : x ∈ frontier S := by
    rw [hLspace] at hxL
    exact hxL.2
  have hxcl : x ∈ closure (interior S) := by
    rw [hSball]
    exact hRS (hhull hσ x hxh)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
  obtain ⟨c, hc, hτ⟩ := exists_insert_mem_faces_of_mem_closure_interior R hσ h2 hx hRnb hxcl
  obtain ⟨A', hA'⟩ := exists_affineMap_eqOn_simplicialMap R φ hτ
  have hxτ : x ∈ convexHull ℝ (((insert c ({a, b} : Finset _)) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hxh
  have hvφ : ∀ v ∈ insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), A' v = φ v := by
    intro v hv
    rw [← hA' (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hτ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hcard3 : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hc, Finset.card_pair hab]
  have hind : AffineIndependent ℝ
      (fun v : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) =>
        φ (v : EuclideanSpace ℝ (Fin 2))) := by
    refine affineIndependent_of_wallGuard hℓ hguard ?_ (by omega)
      ((Finset.card_le_card Finset.inter_subset_left).trans hcard3.le) (hfree _ hτ hxτ)
    intro v hv
    exact R.down_closed hτ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hind' : AffineIndependent ℝ
      (fun v : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∪
        insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) =>
        φ (v : EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.union_self]
    exact hind
  have hint : interior (convexHull ℝ (((insert c ({a, b} : Finset _)) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2)))) = openSimplex (insert c ({a, b} : Finset _)) :=
    interior_convexHull_eq_openSimplex (R.indep hτ) (by rw [hcard3, finrank_euclideanSpace_fin])
  have hL : Function.Injective A'.linear := by
    refine linear_injective_of_injOn_of_interior_nonempty (C := convexHull ℝ
      (((insert c ({a, b} : Finset _)) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) ?_
      ⟨(insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).centroid ℝ id, by
        rw [hint]; exact centroid_mem_openSimplex (R.nonempty_of_mem_faces hτ)⟩
    intro z hz z' hz' h
    exact eq_of_simplicialMap_eq_of_affineIndependent R φ hτ hτ hz hz' hind'
      (by rw [hA' hz, hA' hz', h])
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ℓ.comp A'.linear
  have hf : ∀ ζ, f ζ = ℓ (A'.linear ζ) := fun _ => rfl
  have hAx : ℓ (A' x) = 0 := by
    rw [← hA' hxτ]
    exact (hpzero x (hhull hσ x hxh)).mpr hxL
  have hlin : ∀ v, f (v - x) = ℓ (A' v) := by
    intro v
    have h := A'.linearMap_vsub v x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [hf, h, map_sub, hAx, sub_zero]
  have hBv0 : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), ℓ (φ v) = 0 := by
    intro v hv
    have hvV : v ∈ R.vertices :=
      R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hvL := (hBvL v hvV).mp (hσB hv)
    rw [← simplicialMap_vertex R φ hvV]
    exact (hpzero v (hhull hσ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).mpr hvL
  have hfσ : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), f (v - x) = 0 := by
    intro v hv
    rw [hlin, hvφ v (Finset.mem_insert_of_mem hv), hBv0 v hv]
  have hcB : c ∉ Bv := by
    intro hcB
    refine not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hτ hcard3 ?_
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hcB
    · exact hσB hv
  have hℓc : 0 < ℓ (φ c) := by
    have hcV : c ∈ R.vertices :=
      R.down_closed hτ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c _))
        (Finset.singleton_nonempty c)
    have hcRc : c ∈ Rc.space := hhull hτ c (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_insert_self c _)))
    rw [← simplicialMap_vertex R φ hcV]
    refine lt_of_le_of_ne (hpnn c hcRc) fun h => hcB ?_
    exact (hBvL c hcV).mpr ((hpzero c hcRc).mp h.symm)
  have hfc : f (c - x) = ℓ (φ c) := by rw [hlin, hvφ c (Finset.mem_insert_self c _)]
  obtain ⟨G, θ, -, -, -, -, hdec, hkerG, -, -, -⟩ := exists_edgeSideCoordinates R hab hx hc hτ
  have hfe : f (b - a) = 0 := by
    have h : b - a = (b - x) - (a - x) := by abel
    rw [h, map_sub, hfσ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)),
      hfσ a (Finset.mem_insert_self a {b}), sub_zero]
  have hker : ∀ ζ, f ζ = 0 → ζ ∈ vectorSpan ℝ
      (((({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro ζ hζ
    apply hkerG
    have h := congrArg f (hdec ζ)
    rw [map_add, map_smul, map_smul, hfe, hfc, smul_zero, zero_add, smul_eq_mul, hζ] at h
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact h0
    · exact absurd h0 hℓc.ne'
  obtain ⟨ε₀, hε₀, hb₀⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτ) hx hc
    f hker (by rw [hfc]; exact hℓc.ne')
  have hside : ∀ c', c' ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) →
      insert c' ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces → 0 < f (c' - x) := by
    intro c' hc' hτ'
    rcases lt_trichotomy (f (c' - x)) 0 with hneg | hzero | hpos
    · exfalso
      obtain ⟨ε', hε', hb'⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτ') hx
        hc' f hker hneg.ne
      have hsubS : ball x (min ε₀ ε') ⊆ S := by
        intro z hz
        rcases le_or_gt 0 (f (z - x)) with h | h
        · exact hRS (hhull hτ z (hb₀ z (ball_subset_ball (min_le_left _ _) hz)
            (by rw [hfc]; exact mul_nonneg h hℓc.le)))
        · exact hRS (hhull hτ' z (hb' z (ball_subset_ball (min_le_right _ _) hz) (by nlinarith)))
      have hxint : x ∈ interior S :=
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨_, lt_min hε₀ hε', hsubS⟩)
      exact hxfr.2 hxint
    · exfalso
      obtain ⟨G', θ', -, -, -, hG', -, -, -, -, hGc'⟩ := exists_edgeSideCoordinates R hab hx hc' hτ'
      have hmem := hker _ hzero
      rw [Finset.coe_pair, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
      obtain ⟨α, hα⟩ := hmem
      have h1 : c' - x = (-α) • (b - a) + (0 : ℝ) • (c' - x) := by
        rw [← hα, vsub_eq_sub]
        module
      rw [h1, hG'] at hGc'
      simp at hGc'
    · exact hpos
  obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hRnb
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (eventually_mem_space_iff_mem_coface R hσ hx))
  have hconv : ∀ z ∈ convexHull ℝ (((({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) :
      Set (EuclideanSpace ℝ (Fin 2)))), f (z - x) = 0 := by
    have hc0 : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | f (q - x) = 0} := by
      have h : {q : EuclideanSpace ℝ (Fin 2) | f (q - x) = 0} =
          (f.toAffineMap.comp ((AffineEquiv.vaddConst ℝ x).symm.toAffineMap)) ⁻¹' {0} := by
        ext q
        simp [vsub_eq_sub]
      rw [h]
      exact (convex_singleton (0 : ℝ)).affine_preimage _
    exact fun z hz => convexHull_min (fun v hv => hfσ v (Finset.mem_coe.mp hv)) hc0 hz
  have hnonneg : ∀ z ∈ ball x ε₁, z ∈ S → 0 ≤ f (z - x) := by
    intro z hz hzS
    obtain ⟨hzU, hzev⟩ := hb₁ hz
    obtain ⟨u, hu, hσu, hzu⟩ := hzev.mp (hUR ⟨hzU, hzS⟩)
    by_cases hue : u = {a, b}
    · rw [hue] at hzu
      exact (hconv z hzu).symm.le
    · obtain ⟨c', hc', hu'⟩ := exists_eq_insert_of_ssubset_of_card_eq_two R h2 hu hσu hue
      rw [hu'] at hzu hu
      obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hc' f hfσ hzu
      rw [hfr]
      exact mul_nonneg hr (hside c' hc' hu).le
  refine ⟨c, A', min ε₀ ε₁, hc, hτ, hA', hL, lt_min hε₀ hε₁, ?_, ?_, fun ζ hζ => hker ζ hζ, hℓc⟩
  · intro z hz
    constructor
    · intro hzS
      exact hnonneg z (ball_subset_ball (min_le_right _ _) hz) hzS
    · intro h
      exact hRS (hhull hτ z (hb₀ z (ball_subset_ball (min_le_left _ _) hz)
        (by rw [hfc]; exact mul_nonneg h hℓc.le)))
  · intro z hz hzS
    have h0 := hnonneg z (ball_subset_ball (min_le_right _ _) hz) hzS
    refine hb₀ z (ball_subset_ball (min_le_left _ _) hz) ?_
    rw [hfc]
    exact mul_nonneg h0 hℓc.le

section Ambient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem exists_wallProductBlock_of_boundary_crossing {BdM C : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hgc : ContinuousOn g S) (hgC : MapsTo g S C)
    (hSball : closure (interior S) = S)
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hgR : ∀ z ∈ Rc.space, g z ∈ (ecf i₀).source ∧ ecf i₀ (g z) = simplicialMap R φ z)
    {y : M} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) (hgx₁ : g x₁ = y)
    (hgx₂ : g x₂ = y) (hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂)
    (hRnb₁ : R.space ∈ 𝓝[S] x₁) (hRnb₂ : R.space ∈ 𝓝[S] x₂)
    (hfree₁ : ∀ σ ∈ R.faces, x₁ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    (hfree₂ : ∀ σ ∈ R.faces, x₂ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (h2₁ : σ₁.card = 2) (h2₂ : σ₂.card = 2) (hdisj : Disjoint σ₁ σ₂) (hB : σ₁ ∪ σ₂ ⊆ Bv)
    (hx₁ : x₁ ∈ openSimplex σ₁) (hx₂ : x₂ ∈ openSimplex σ₂)
    (hyE : y ∈ interior (Eb i₀)) (hyskel : y ∉ wallSystemSkeleton Q ρ) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
      WallProductBlock g S (ecf i₀) (ℓf i₀) BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
        chartBlock (ecf i₀) A r tlo ⊆ Eb i₀ ∧ A (ecf i₀ y) = 0 ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓf i₀ q)) := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ0 : ℓ ≠ 0 := hsys.normalNe i₀
  have hhull : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hσ z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hvσ : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ v ∈ σ, A v = φ v := by
    intro σ A hσ hA v hv
    rw [← hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hAform : ∀ (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x z : EuclideanSpace ℝ (Fin 2)), A z = A x + A.linear (z - x) := by
    intro A x z
    have h := A.linearMap_vsub z x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [h]
    abel
  have hfarpt : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)},
      IsClosed H → x ∉ H → ∃ ε > 0, Disjoint H (ball x ε) := by
    intro H x hcl hxn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hxn
    exact ⟨ε, hε, Set.disjoint_left.mpr fun z hz hzb => hball hzb hz⟩
  have hclosed : ∀ σ : Finset (EuclideanSpace ℝ (Fin 2)),
      IsClosed (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hpnn : ∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x) := by
    intro x hx
    rw [← (hgR x hx).2]
    exact (hsys.chartC i₀ (g x) (hgR x hx).1).mp (hgC (hRS hx))
  have hσ₁B : σ₁ ⊆ Bv := Finset.subset_union_left.trans hB
  have hσ₂B : σ₂ ⊆ Bv := Finset.subset_union_right.trans hB
  obtain ⟨c₁, A₁, ε₁, hc₁, hτ₁, hA₁, hL₁, hε₁, hS₁, hloc₁, hker₁, hℓc₁⟩ :=
    exists_boundaryEdgeSheet hℓ0 hsub hRsfin hRS hLspace hBvL hpzero hpnn hguard hSball hσ₁ h2₁
      hσ₁B hx₁ hRnb₁ hfree₁
  obtain ⟨c₂, A₂, ε₂, hc₂, hτ₂, hA₂, hL₂, hε₂, hS₂, hloc₂, hker₂, hℓc₂⟩ :=
    exists_boundaryEdgeSheet hℓ0 hsub hRsfin hRS hLspace hBvL hpzero hpnn hguard hSball hσ₂ h2₂
      hσ₂B hx₂ hRnb₂ hfree₂
  have hx₁h := openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := openSimplex_subset_convexHull σ₂ hx₂
  have hx₁τ : x₁ ∈ convexHull ℝ ((insert c₁ σ₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₁h
  have hx₂τ : x₂ ∈ convexHull ℝ ((insert c₂ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₂h
  have hRx₁ : x₁ ∈ Rc.space := hhull hσ₁ x₁ hx₁h
  have hRx₂ : x₂ ∈ Rc.space := hhull hσ₂ x₂ hx₂h
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hA₁x : A₁ x₁ = ec y := by rw [← hA₁ hx₁τ, ← (hgR x₁ hRx₁).2, hgx₁]
  have hA₂x : A₂ x₂ = ec y := by rw [← hA₂ hx₂τ, ← (hgR x₂ hRx₂).2, hgx₂]
  have hec₁ : ∀ z ∈ convexHull ℝ ((insert c₁ σ₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₁.linear (z - x₁) := fun z hz => by
    rw [(hgR z (hhull hτ₁ z hz)).2, hA₁ hz, hAform A₁ x₁ z, hA₁x]
  have hec₂ : ∀ z ∈ convexHull ℝ ((insert c₂ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₂.linear (z - x₂) := fun z hz => by
    rw [(hgR z (hhull hτ₂ z hz)).2, hA₂ hz, hAform A₂ x₂ z, hA₂x]
  have hx₁L : x₁ ∈ Lc.space :=
    convexHull_subset_of_subset_boundaryVertices hsub hBvL hpzero hσ₁ hσ₁B hx₁h
  have hℓy : ℓ (ec y) = 0 := by
    rw [← hgx₁, (hgR x₁ hRx₁).2]
    exact (hpzero x₁ hRx₁).mpr hx₁L
  have hyB : y ∈ BdM := (hsys.chartBd i₀ y hysrc).mpr hℓy
  have hℓv : ∀ v ∈ Bv, {v} ∈ R.faces → ℓ (φ v) = 0 := by
    intro v hvB hv
    have hvL := (hBvL v hv).mp hvB
    have hvR : v ∈ Rc.space := hsub.space_eq ▸ Geometry.SimplicialComplex.vertices_subset_space hv
    rw [← simplicialMap_vertex R φ hv]
    exact (hpzero v hvR).mpr hvL
  have hc₁V : {c₁} ∈ R.faces :=
    R.down_closed hτ₁ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  have hc₂V : {c₂} ∈ R.faces :=
    R.down_closed hτ₂ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  have hc₁B : c₁ ∉ Bv := fun h => absurd (hℓv c₁ h hc₁V) hℓc₁.ne'
  have hc₂B : c₂ ∉ Bv := fun h => absurd (hℓv c₂ h hc₂V) hℓc₂.ne'
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp h2₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp h2₂
  have ha₁σ : a₁ ∈ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) := Finset.mem_insert_self _ _
  have hb₁σ : b₁ ∈ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha₂σ : a₂ ∈ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) := Finset.mem_insert_self _ _
  have hb₂σ : b₂ ∈ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha₂σ₁ : a₂ ∉ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun h => Finset.disjoint_left.mp hdisj h ha₂σ
  have ha₁σ₂ : a₁ ∉ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun h => Finset.disjoint_left.mp hdisj ha₁σ h
  have ha₂τ₁ : a₂ ∉ insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hc₁B ?_, ha₂σ₁⟩
    rw [← h]
    exact hσ₂B ha₂σ
  have ha₁τ₂ : a₁ ∉ insert c₂ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hc₂B ?_, ha₁σ₂⟩
    rw [← h]
    exact hσ₁B ha₁σ
  have hcard₁ : (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hc₁, Finset.card_pair hab₁]
  have hvert : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hLab : ∀ (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      {τ : Finset (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}, τ ∈ R.faces →
      EqOn (simplicialMap R φ) A' (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2)))) →
      u ∈ τ → v ∈ τ → A'.linear (v - u) = φ v - φ u := by
    intro A' τ u v hτ hA' hu hv
    have h := A'.linearMap_vsub v u
    rw [vsub_eq_sub, vsub_eq_sub, hvσ hτ hA' v hv, hvσ hτ hA' u hu] at h
    exact h
  have hz : A₂.linear (a₂ - x₂) ∉ LinearMap.range A₁.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ a₂ = A₁ (x₁ + ζ) := by
      rw [← hvσ hτ₂ hA₂ a₂ (Finset.mem_insert_of_mem ha₂σ), hAform A₂ x₂ a₂, hA₂x, ← hζ,
        hAform A₁ x₁ (x₁ + ζ), hA₁x, add_sub_cancel_left]
    have hnotB : ¬ (insert a₂ (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2)))) ⊆ Bv) :=
      fun h => hc₁B (h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    obtain ⟨u, hu, huB⟩ := Finset.not_subset.mp hnotB
    have hind : AffineIndependent ℝ (fun u : (insert a₂ (insert c₁ ({a₁, b₁} :
        Finset (EuclideanSpace ℝ (Fin 2)))) : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
      refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ ?_
      · rw [Finset.coe_insert]
        exact insert_subset (hvert hσ₂ (Finset.mem_coe.mpr ha₂σ)) (hvert hτ₁)
      · rw [Finset.card_insert_of_notMem ha₂τ₁, hcard₁]
      · have hlt : (insert a₂ (insert c₁ ({a₁, b₁} : Finset _)) ∩ Bv).card <
            (insert a₂ (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))))).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun h => huB ?_⟩)
          have hmem : u ∈ insert a₂ (insert c₁ ({a₁, b₁} : Finset _)) ∩ Bv := by
            rw [h]
            exact hu
          exact (Finset.mem_inter.mp hmem).2
        rw [Finset.card_insert_of_notMem ha₂τ₁, hcard₁] at hlt
        omega
      · intro u' hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact hfree₂ _ hσ₂ hx₂h _ ha₂σ
        · exact hfree₁ _ hτ₁ hx₁τ u' hu'
    exact not_affineIndependent_insert_of_mem_range (R.indep hτ₁)
      (by rw [hcard₁, finrank_euclideanSpace_fin]) (hvσ hτ₁ hA₁) ha₂τ₁ hφ hind
  have htrans : ∃ ζ₁ ζ₂, A₁.linear ζ₁ = A₂.linear ζ₂ ∧ ℓ (A₁.linear ζ₁) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ζ₁, ζ₂, hζ, hζ0⟩ := exists_apply_eq_apply_ne_zero
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; norm_num) hL₁ hL₂
    have h1 := hker₁ ζ₁ (hcon ζ₁ ζ₂ hζ)
    have h2 := hker₂ ζ₂ (by rw [← hζ]; exact hcon ζ₁ ζ₂ hζ)
    rw [Finset.coe_pair, vectorSpan_pair, Submodule.mem_span_singleton] at h1 h2
    obtain ⟨α₁, hα₁⟩ := h1
    obtain ⟨α₂, hα₂⟩ := h2
    rw [vsub_eq_sub] at hα₁ hα₂
    have hα₂0 : α₂ ≠ 0 := fun h => hζ0 (by rw [hζ, ← hα₂, h, zero_smul, map_zero])
    have hrel : α₁ • (φ a₁ - φ b₁) = α₂ • (φ a₂ - φ b₂) := by
      rw [← hLab A₁ hτ₁ hA₁ (Finset.mem_insert_of_mem hb₁σ) (Finset.mem_insert_of_mem ha₁σ),
        ← hLab A₂ hτ₂ hA₂ (Finset.mem_insert_of_mem hb₂σ) (Finset.mem_insert_of_mem ha₂σ),
        ← map_smul, ← map_smul, hα₁, hα₂, hζ]
    obtain ⟨θ₁, -, -, hxθ₁⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab₁ hx₁
    obtain ⟨θ₂, -, -, hxθ₂⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab₂ hx₂
    have e1 : ec y = φ a₁ + θ₁ • (φ b₁ - φ a₁) := by
      rw [← hA₁x, hAform A₁ a₁ x₁, hxθ₁, add_sub_cancel_left, map_smul,
        hLab A₁ hτ₁ hA₁ (Finset.mem_insert_of_mem ha₁σ) (Finset.mem_insert_of_mem hb₁σ),
        hvσ hτ₁ hA₁ a₁ (Finset.mem_insert_of_mem ha₁σ)]
    have e2 : ec y = φ a₂ + θ₂ • (φ b₂ - φ a₂) := by
      rw [← hA₂x, hAform A₂ a₂ x₂, hxθ₂, add_sub_cancel_left, map_smul,
        hLab A₂ hτ₂ hA₂ (Finset.mem_insert_of_mem ha₂σ) (Finset.mem_insert_of_mem hb₂σ),
        hvσ hτ₂ hA₂ a₂ (Finset.mem_insert_of_mem ha₂σ)]
    have hv : φ b₂ - φ a₂ = (α₁ / α₂) • (φ b₁ - φ a₁) := by
      have h3 : φ b₂ - φ a₂ = -(α₂⁻¹ • (α₂ • (φ a₂ - φ b₂))) := by
        rw [smul_smul, inv_mul_cancel₀ hα₂0, one_smul, neg_sub]
      rw [h3, ← hrel]
      module
    have hφ : φ a₂ = AffineMap.lineMap (φ a₁) (φ b₁) (θ₁ - θ₂ * (α₁ / α₂)) := by
      rw [AffineMap.lineMap_apply_module']
      have e2' : φ a₂ = ec y - θ₂ • (φ b₂ - φ a₂) := by
        rw [e2]
        abel
      rw [e2', hv, e1]
      module
    have ha₂a₁ : a₂ ≠ a₁ := fun h => ha₂σ₁ (h ▸ ha₁σ)
    have ha₂b₁ : a₂ ≠ b₁ := fun h => ha₂σ₁ (h ▸ hb₁σ)
    have hind : AffineIndependent ℝ (fun u : (insert a₂ ({a₁, b₁} :
        Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
      refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ ?_
      · rw [Finset.coe_insert]
        exact insert_subset (hvert hσ₂ (Finset.mem_coe.mpr ha₂σ)) (hvert hσ₁)
      · rw [Finset.card_insert_of_notMem ha₂σ₁, Finset.card_pair hab₁]
        norm_num
      · refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        rw [Finset.card_insert_of_notMem ha₂σ₁, Finset.card_pair hab₁]
      · intro u' hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact hfree₂ _ hσ₂ hx₂h _ ha₂σ
        · exact hfree₁ _ hσ₁ hx₁h u' hu'
    exact not_affineIndependent_insert_of_eq_lineMap hab₁ ha₂a₁ ha₂b₁ hφ hind
  obtain ⟨A, F₁, F₂, hAν, hAF₁, hAF₂⟩ := exists_affineEquiv_flatSheets
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin hL₁ hL₂ hz htrans (ec y)
  have hAℓ : ∀ q, (A q).2.2 = ℓ q := fun q => by rw [hAν, map_sub, hℓy, sub_zero]
  have hA0 : A (ec y) = 0 := by
    have h := hAF₁ 0
    simp only [map_zero, add_zero] at h
    rw [h]
    rfl
  have hx₂τ₁ : x₂ ∉ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact ha₂τ₁ (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hτ₁ hx₂ h ha₂σ)
  have hx₁τ₂ : x₁ ∉ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact ha₁τ₂ (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hτ₂ hx₁ h ha₁σ)
  obtain ⟨ε₃, hε₃, hfar₃⟩ := hfarpt (hclosed _) hx₂τ₁
  obtain ⟨ε₄, hε₄, hfar₄⟩ := hfarpt (hclosed _) hx₁τ₂
  have hd12 : 0 < dist x₁ x₂ := dist_pos.mpr hne
  obtain ⟨ρ', hρ'pos, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ε₁ ∧ ρ' ≤ ε₂ ∧
      ρ' ≤ ε₃ ∧ ρ' ≤ ε₄ ∧ ρ' ≤ dist x₁ x₂ / 2 :=
    ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (dist x₁ x₂ / 2)),
      lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) (half_pos hd12)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hballs : Disjoint (ball x₁ ρ') (ball x₂ ρ') := Metric.ball_disjoint_ball (by linarith)
  obtain ⟨Osep, hOsep, hyOsep, hsep⟩ :=
    exists_isOpen_inter_preimage_subset_ball_union hS hgc hfib hρ'pos
  have hyw' : y ∈ ⋃ w ∈ Bf, wallSystemCell ρ w := by
    rw [← hsys.eqBd]
    exact hyB
  obtain ⟨w, hwBf, hyw⟩ := mem_iUnion₂.mp hyw'
  have hw : w ∈ wallSystemWalls Q := hsys.facesBd hwBf
  obtain ⟨cm, hcm, cp, hcp, -, hwm, hwp, -, U, hU, hyU, -, -, hUcells, hUwalls, hUskel, -, -, -,
    -, -⟩ := hsys.exists_wallChart_sides i₀ hw hyw hyskel (interior_subset hyE)
  obtain ⟨c, hcCf, hwc, hcuniq⟩ := hsys.boundarySides w hwBf
  have hOo : IsOpen (U ∩ interior (Eb i₀)) := hU.inter isOpen_interior
  obtain ⟨r, hr, hsmall⟩ := exists_pos_chartBlock_subset_of_isOpen ec A hysrc hA0
    (hOo.inter hOsep) ⟨⟨hyU, hyE⟩, hyOsep⟩
  obtain ⟨hbox, hcpt, hsrcl, hpts⟩ := hsmall r 0 hr le_rfl (by linarith)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_homeomorph_apply_eq_sub F₁ x₁
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_apply_eq_sub F₂ x₂
  have hpoly : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      IsHPolytope (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun hσ => isHPolytope_convexHull_of_affineIndependent _ (R.indep hσ)
  have hpa0 : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  have hF₁ : ∀ ζ, (F₁ ζ).2 = ℓ (A₁.linear ζ) := by
    intro ζ
    have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hAF₁ ζ)
    simp only at h
    rw [hAℓ, map_add, hℓy, zero_add] at h
    exact h.symm
  have hF₂ : ∀ ζ, (F₂ ζ).2 = ℓ (A₂.linear ζ) := by
    intro ζ
    have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hAF₂ ζ)
    simp only at h
    rw [hAℓ, map_add, hℓy, zero_add] at h
    exact h.symm
  have hfront : ∀ x ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) ∪ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) :
      Finset _) : Set (EuclideanSpace ℝ (Fin 2))), (x ∈ frontier S ↔ (A (ec (g x))).2.2 = 0) := by
    intro x hx
    have hxR : x ∈ Rc.space := by
      rcases hx with hx | hx
      · exact hhull hτ₁ x hx
      · exact hhull hτ₂ x hx
    rw [hAℓ, (hgR x hxR).2, hpzero x hxR, hLspace]
    exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
  have hpl₁ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₁)
      (hpoly hτ₁)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hτ₁ z hz)).2, hA₁ hz]
    rfl
  have hpl₂ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₂)
      (hpoly hτ₂)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hτ₂ z hz)).2, hA₂ hz]
    rfl
  have hgraph₁ : ∀ z ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).2.1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₁ z hz, hAF₁]
  have hgraph₂ : ∀ z ∈ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).2.1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₂ z hz, hAF₂]
  have hΦ₁' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjA ec A g z = Φ z) ∧
      ∀ z ∈ ball x₁ ρ', (z ∈ S ↔ ((0 : ℝ) = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₁, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [blockSheetProjA]
      rw [hec₁ z hz, hAF₁, hΦ₁]
    · rw [hS₁ z (ball_subset_ball hρ1 hz), hΦ₁, hF₁]
      exact ⟨fun h _ => h, fun h => h rfl⟩
  have hΦ₂' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjB ec A g z = Φ z) ∧
      ∀ z ∈ ball x₂ ρ', (z ∈ S ↔ ((0 : ℝ) = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₂, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [blockSheetProjB]
      rw [hec₂ z hz, hAF₂, hΦ₂]
    · rw [hS₂ z (ball_subset_ball hρ2 hz), hΦ₂, hF₂]
      exact ⟨fun h _ => h, fun h => h rfl⟩
  have hblk := isStableCrossingBlock_of_sheets (ℓ := ℓ) (BdM := BdM) hr one_pos le_rfl le_rfl
    (by norm_num) hcpt hsrcl (Or.inr ⟨rfl, hAℓ, hfront⟩)
    (fun _ x hx hs => by rw [hAℓ]; exact (hsys.chartC i₀ (g x) hs).mp (hgC hx))
    hgc hbox (fun z hz => hsep ⟨hz.1, hz.2.2⟩) hballs
    (fun z hz => hRS (hhull hτ₁ z hz)) (fun z hz => hRS (hhull hτ₂ z hz))
    (fun z hz => hloc₁ z (ball_subset_ball hρ1 hz.2) hz.1)
    (fun z hz => hloc₂ z (ball_subset_ball hρ2 hz.2) hz.1)
    (hfar₃.mono_right (ball_subset_ball hρ3)) (hfar₄.mono_right (ball_subset_ball hρ4))
    (hpoly hτ₁).isPolyhedron (hpoly hτ₂).isPolyhedron
    (fun z hz => (hgR z (hhull hτ₁ z hz)).1) (fun z hz => (hgR z (hhull hτ₂ z hz)).1)
    hpl₁ hpl₂ hgraph₁ hgraph₂ hΦ₁' hΦ₂' (fun _ _ _ => by simp) (fun _ _ _ => by simp) hpa0 hpa0
  have hbU : chartBlock ec A r 0 ⊆ U := fun z hz => (hbox hz).1.1
  have hCsub : chartBlock ec A r 0 ∩ C ⊆ wallSystemCell ρ c := by
    rintro z ⟨hzb, hzC⟩
    rw [hsys.eqC] at hzC
    obtain ⟨c'', hc''Cf, hzc''⟩ := mem_iUnion₂.mp hzC
    have hc'' := hUcells c'' (hsys.facesC hc''Cf) ⟨z, hbU hzb, hzc''⟩
    have hwc'' : w ⊆ c'' := by
      rcases hc'' with rfl | rfl
      · exact hwm
      · exact hwp
    rw [← hcuniq c'' hc''Cf hwc'']
    exact hzc''
  have hwB : wallSystemCell ρ w ⊆ BdM := by
    intro z hz
    rw [hsys.eqBd]
    exact mem_iUnion₂.mpr ⟨w, hwBf, hz⟩
  refine ⟨A, r, 0, _, _, _, _, 0, 0, ⟨hblk, Set.disjoint_of_subset_left hbU hUskel,
    Or.inr (Or.inr ⟨c, hsys.facesC hcCf, w, hw, rfl, hwc, hAℓ, hCsub, ?_, ?_,
      fun w' hw' z hz => hUwalls w' hw' ⟨hbU hz.1, hz.2⟩⟩)⟩,
    fun z hz => interior_subset (hbox hz).1.2, hA0, Or.inr ⟨rfl, hAℓ⟩⟩
  · obtain ⟨z, hz, hAz⟩ := hpts ((0 : ℝ), (0 : ℝ), r / 2)
      ⟨by simp only [abs_zero]; exact hr.le, by simp only [abs_zero]; exact hr.le,
        by linarith, by linarith⟩
    have hℓz : ℓ (ec z) = r / 2 := by rw [← hAℓ, hAz]
    have hzs : z ∈ ec.source := hz.1
    have hzC : z ∈ C := (hsys.chartC i₀ z hzs).mpr (by rw [hℓz]; linarith)
    have hzc : z ∈ wallSystemCell ρ c := hCsub ⟨hz, hzC⟩
    refine ⟨z, hz, ?_⟩
    by_contra hni
    obtain ⟨w', hw', hzw'⟩ :=
      mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall (hsys.facesC hcCf) ⟨hzc, hni⟩)
    have hzw := hUwalls w' hw' ⟨hbU hz, hzw'⟩
    have hzB := hwB hzw
    have h0 := (hsys.chartBd i₀ z hzs).mp hzB
    rw [hℓz] at h0
    linarith
  · rintro z ⟨hzb, hzB⟩
    rw [hsys.eqBd] at hzB
    obtain ⟨w'', hw''Bf, hzw''⟩ := mem_iUnion₂.mp hzB
    exact hUwalls w'' (hsys.facesBd hw''Bf) ⟨hbU hzb, hzw''⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryCrossingBlock.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionInAdaptedChart.lean ======
section


open Set Topology Metric
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem exists_pos_le_dist_of_disjoint {X : Type*} [MetricSpace X] {s t : Set X}
    (hs : IsCompact s) (ht : IsClosed t) (hst : Disjoint s t) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ s, ∀ b ∈ t, d ≤ dist a b := by
  obtain ⟨d, hd, hdisj⟩ := hst.exists_thickenings hs ht
  refine ⟨d, hd, fun a ha b hb => ?_⟩
  by_contra hlt
  have h1 : b ∈ thickening d s := mem_thickening_iff.mpr ⟨a, ha, by
    rw [dist_comm]
    exact not_le.mp hlt⟩
  exact Set.disjoint_left.mp hdisj h1 (self_subset_thickening hd t hb)

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem isPLOn_regionGluedMap (D : SingularTwoCell M) {V : Set M}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hVs : V ⊆ ec.source)
    (R Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Kc : Set (EuclideanSpace ℝ (Fin 2))} (hRfin : R.faces.Finite) (hRsp : R.space = Rc.space)
    (hRdom : Rc.space ⊆ D.domain) (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V)) (hΩ : IsOpen Ω)
    (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hKc : IsClosed Kc) (hKcΩ : Kc ⊆ Ω)
    (hgK : ∀ x ∈ D.domain, x ∉ Kc → regionGluedMap D ec R φ Rc x = D x) :
    IsPLOn 2 3 (regionGluedMap D ec R φ Rc) D.domain := by
  have : Finite R.faces := hRfin.to_subtype
  intro x hx
  by_cases hxK : x ∈ Kc
  · have hxΩ : x ∈ Ω := hKcΩ hxK
    have hxR : x ∈ Rc.space := hΩR ⟨hx, hxΩ⟩
    obtain ⟨v, hvV, hveq⟩ := hmaps hxR
    have hpt : simplicialMap R φ x ∈ ec.target := hveq ▸ ec.map_source (hVs hvV)
    have hgx : regionGluedMap D ec R φ Rc x = ec.symm (simplicialMap R φ x) :=
      regionGluedMap_of_mem D ec R φ hxR
    set c := chartAt (EuclideanSpace ℝ (Fin 3)) (regionGluedMap D ec R φ Rc x)
    have hT : ec.symm ≫ₕ c ∈ plGroupoid 3 :=
      StructureGroupoid.compatible_of_mem_maximalAtlas_left hec
    have hTpl := (mem_plGroupoid_iff.mp hT).1
    have hmem : simplicialMap R φ x ∈ (ec.symm ≫ₕ c).source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨hpt, ?_⟩
      rw [mem_preimage, ← hgx]
      exact mem_chart_source _ _
    have hp : IsPiecewiseAffineWithinAt (simplicialMap R φ) Rc.space x := by
      have h1 := isPiecewiseAffineOn_simplicialMap R φ
      rw [hRsp] at h1
      exact h1 x hxR
    have hcomp := IsPiecewiseAffineWithinAt.comp (f := simplicialMap R φ) (x := x)
      (hTpl _ hmem) hp
    obtain ⟨W₁, hW₁o, hxW₁, hW₁sub⟩ := mem_nhdsWithin.mp
      (hp.continuousWithinAt.preimage_mem_nhdsWithin
        ((ec.symm ≫ₕ c).open_source.mem_nhds hmem))
    have hWo : IsOpen (W₁ ∩ Ω) := hW₁o.inter hΩ
    have hxW : x ∈ W₁ ∩ Ω := ⟨hxW₁, hxΩ⟩
    have hset : (Rc.space ∩ simplicialMap R φ ⁻¹' (ec.symm ≫ₕ c).source) ∩ (W₁ ∩ Ω) =
        D.domain ∩ (W₁ ∩ Ω) := by
      ext y
      constructor
      · rintro ⟨⟨hyR, -⟩, hyW⟩
        exact ⟨hRdom hyR, hyW⟩
      · rintro ⟨hyD, hyW⟩
        have hyR : y ∈ Rc.space := hΩR ⟨hyD, hyW.2⟩
        exact ⟨⟨hyR, hW₁sub ⟨hyW.1, hyR⟩⟩, hyW⟩
    have heq : EqOn (fun y => c (regionGluedMap D ec R φ Rc y))
        ((ec.symm ≫ₕ c) ∘ simplicialMap R φ) (D.domain ∩ (W₁ ∩ Ω)) := by
      rintro y ⟨hyD, hyW⟩
      have hyR : y ∈ Rc.space := hΩR ⟨hyD, hyW.2⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans,
        regionGluedMap_of_mem D ec R φ hyR]
    have h1 := hcomp.inter_of_mem_nhds (hWo.mem_nhds hxW)
    rw [hset] at h1
    have hprop : IsPiecewiseAffineWithinAt (fun y => c (regionGluedMap D ec R φ Rc y))
        D.domain x := (h1.congr heq).of_inter_of_mem_nhds (hWo.mem_nhds hxW)
    have hcont : ContinuousWithinAt (regionGluedMap D ec R φ Rc) D.domain x := by
      have h3 : ContinuousWithinAt (simplicialMap R φ) D.domain x := by
        rw [← continuousWithinAt_inter (hΩ.mem_nhds hxΩ)]
        exact hp.continuousWithinAt.mono fun y hy => hΩR hy
      have h2 : ContinuousWithinAt (fun y => ec.symm (simplicialMap R φ y)) D.domain x :=
        (ec.continuousAt_symm hpt).comp_continuousWithinAt h3
      refine h2.congr_of_eventuallyEq ?_ hgx
      filter_upwards [inter_mem_nhdsWithin D.domain (hΩ.mem_nhds hxΩ)] with y hy
      exact regionGluedMap_of_mem D ec R φ (hΩR hy)
    exact ⟨hcont, hprop⟩
  · have hW : IsOpen Kcᶜ := hKc.isOpen_compl
    obtain ⟨hcont, hpl⟩ := D.isPLOn x hx
    have hcoord : IsPiecewiseAffineWithinAt
        (⇑(chartAt (EuclideanSpace ℝ (Fin 3)) (D x)) ∘ ⇑D) D.domain x := hpl
    have hgx : regionGluedMap D ec R φ Rc x = D x := hgK x hx hxK
    have heq : EqOn (fun y => chartAt (EuclideanSpace ℝ (Fin 3)) (D x)
        (regionGluedMap D ec R φ Rc y))
        (⇑(chartAt (EuclideanSpace ℝ (Fin 3)) (D x)) ∘ ⇑D) (D.domain ∩ Kcᶜ) := by
      rintro y ⟨hyD, hyK⟩
      simp only [Function.comp_apply, hgK y hyD hyK]
    have hprop := ((hcoord.inter_of_mem_nhds (hW.mem_nhds hxK)).congr heq).of_inter_of_mem_nhds
      (hW.mem_nhds hxK)
    have hcont' : ContinuousWithinAt (regionGluedMap D ec R φ Rc) D.domain x := by
      refine hcont.congr_of_eventuallyEq ?_ hgx
      filter_upwards [inter_mem_nhdsWithin D.domain (hW.mem_nhds hxK)] with y hy
      exact hgK y hy.1 hy.2
    refine ⟨hcont', ?_⟩
    rw [hgx]
    exact hprop

theorem exists_pos_hasStableCrossingBlocks_regionGluedMap (D : SingularTwoCell M)
    {BdM C Z V W : Set M} {η κ δ τS : ℝ}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hZclosed : IsClosed Z)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVs : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))} (hsub : IsSubdivision R Rc) (hRfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hstable : HasStableCrossingBlocks (⇑D) D.domain ec ℓ BdM (Z ∩ closure (V \ closure W)) η)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hκ : 0 < κ) (hδ : 0 < δ)
    (hcert : ∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
      StarInj T g → UniformInjectivityScale D.domain g κ ∧
        ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2)
    (hτS : 0 < τS)
    (hgood : ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τS →
        StarInj T (regionGluedMap D ec R φ Rc) ∧
          MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) ∧
          (∀ x ∈ Rc.space, dist (ec.symm (simplicialMap R φ x)) (D x) < δ) ∧
          (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
          ∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τS ∧ ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
        HasStableCrossingBlocks (regionGluedMap D ec R φ Rc) D.domain ec ℓ BdM
          (Z ∩ closure (V \ closure W)) (η / 2) := by
  classical
  have : Finite R.faces := hRfin.to_subtype
  have hQ'c : IsClosed (Z ∩ closure (V \ closure W)) := hZclosed.inter isClosed_closure
  obtain ⟨hη, m, A, r, tlo, SA, SB, a, b, La, Lb, hcov, hblk⟩ := hstable
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hRcomp : IsCompact Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact
  have hKcΩ : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover hRcomp.isClosed hNb hNbfr hNbA
  have hS : IsCompact D.domain := D.isPLBall_domain.isPolyhedron.isCompact
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hK₀ : IsCompact (doublePointSet (⇑D) D.domain ∩ (Z ∩ closure (V \ closure W))) :=
    (D.isCompact_doublePointSet hloc).inter_right hQ'c
  choose A' r' tlo' O hOo hyO hOs hOin ε₀ hε₀ lam₀ hlam₀ hmain using
    fun (y : M) (hy : y ∈ doublePointSet (⇑D) D.domain ∩ (Z ∩ closure (V \ closure W))) =>
      (hblk (Classical.choose (mem_iUnion.mp (hcov hy)))).exists_regional_perturbation hBdchart
        hy.1 (Classical.choose_spec (mem_iUnion.mp (hcov hy))) hΩ isClosed_closure hKcΩ
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover
    (fun p : ↥(doublePointSet (⇑D) D.domain ∩ (Z ∩ closure (V \ closure W))) => O p p.2)
    (fun p => hOo p p.2) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyO y hy⟩)
  have hOu : IsOpen (⋃ p ∈ t, O p p.2) := isOpen_biUnion fun p _ => hOo p p.2
  obtain ⟨m₀, hm₀, hΦ⟩ := exists_pos_doublePointSet_inter_subset hS D.continuousOn hκ hQ'c hOu ht
  obtain ⟨e₁, he₁, he₁le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => ε₀ p p.2) fun p _ => hε₀ p p.2
  obtain ⟨e₂, he₂, he₂le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => lam₀ p p.2) fun p _ => hlam₀ p p.2
  obtain ⟨Vs, Λ, hΛ, -, hdisp⟩ := exists_vertex_displacement_lipschitz R hRfin
  have hK₁ : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    (hRcomp.image_of_continuousOn (D.continuousOn.mono hRdom)).image_of_continuousOn
      (ec.continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hsrc x hx)
  have hK₁t : ⇑ec '' (⇑D '' Rc.space) ⊆ ec.target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ec.map_source (hsrc x hx)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt ec hK₁ hK₁t hm₀
  have hΛ1 : 0 < Λ + 1 := by linarith
  refine ⟨min (min τS e₁) (min (e₂ / (Λ + 1)) τ₁),
    lt_min (lt_min hτS he₁) (lt_min (div_pos he₂ hΛ1) hτ₁),
    (min_le_left _ _).trans (min_le_left _ _), fun Bv φ hadm => ?_⟩
  set τ := min (min τS e₁) (min (e₂ / (Λ + 1)) τ₁) with hτdef
  have hττS : τ ≤ τS := (min_le_left _ _).trans (min_le_left _ _)
  have hτe₁ : τ ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hτe₂ : τ ≤ e₂ / (Λ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hττ₁ : τ ≤ τ₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hstarg, hmaps, hdistδ, hℓ0, hℓL⟩ := hgood Bv φ (hadm.mono hττS)
  have hclose : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ := by
    intro x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hadm.2.2.1 (hRsp ▸ hx)
  have hgRc : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ V ∧
      ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x := fun x hx =>
    regionGluedMap_chart_of_mem D ec hVs R Rc φ hmaps hx
  have hgout : ∀ x ∉ Rc.space, regionGluedMap D ec R φ Rc x = D x := fun x hx =>
    regionGluedMap_of_notMem D ec R Rc φ hx
  have hgδ : ∀ x ∈ D.domain, dist (regionGluedMap D ec R φ Rc x) (D x) < δ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · rw [regionGluedMap_of_mem D ec R φ hxR]
      exact hdistδ x hxR
    · rw [hgout x hxR, dist_self]
      exact hδ
  have huis := (hcert _ hgδ hstarg).1
  have hgm : ∀ x ∈ D.domain, dist (regionGluedMap D ec R φ Rc x) (D x) < m₀ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · have hk : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) :=
        mem_image_of_mem ec (mem_image_of_mem D hxR)
      have h1 := (hτ₁' _ hk _ ((hclose x hxR).trans_le hττ₁)).2
      rw [regionGluedMap_of_mem D ec R φ hxR]
      rwa [ec.left_inv (hsrc x hxR)] at h1
    · rw [hgout x hxR, dist_self]
      exact hm₀
  have hDP := hΦ _ hgm huis
  obtain ⟨δφ, lam, hδpl, hδL, hlamΛ, hδeq⟩ := hdisp φ (fun v => ec (D v)) τ hadm.2.2.1
  have hΛτ : Λ * τ ≤ e₂ := by
    have h2 : Λ * τ ≤ Λ * (e₂ / (Λ + 1)) := mul_le_mul_of_nonneg_left hτe₂ hΛ
    have h3 : Λ * (e₂ / (Λ + 1)) ≤ e₂ := by
      rw [mul_div_assoc', div_le_iff₀ hΛ1]
      nlinarith
    linarith
  have hlam : ∀ p ∈ t, (lam : ℝ) ≤ lam₀ p p.2 := fun p hp =>
    hlamΛ.trans (hΛτ.trans (he₂le p hp))
  have hEqA : ∀ x ∈ Ac.space, simplicialMap R φ x = ec (D x) := by
    intro x hx
    have hxR : x ∈ Rc.space := by
      obtain ⟨t', ht', hxt⟩ := Ac.mem_space_iff.mp hx
      exact Rc.convexHull_subset_space (hAR ht') hxt
    rw [hsub.simplicialMap_eqOn_of_eqOn_vertices hAR (ψ := fun v => ec (D v))
      (fun v hv hvA => hadm.2.2.2.1 v hv hvA) hx]
    exact hlin' x hxR
  have hgK : ∀ x ∈ D.domain, x ∉ closure (Rc.space \ Ac.space) →
      regionGluedMap D ec R φ Rc x = D x := by
    intro x _ hxK
    by_cases hxR : x ∈ Rc.space
    · have hxA : x ∈ Ac.space := by
        by_contra hxA
        exact hxK (subset_closure ⟨hxR, hxA⟩)
      rw [regionGluedMap_of_mem D ec R φ hxR, hEqA x hxA, ec.left_inv (hsrc x hxR)]
    · exact hgout x hxR
  have hgΩ : ∀ x ∈ D.domain, x ∈ Ω → regionGluedMap D ec R φ Rc x ∈ ec.source ∧
      ec (regionGluedMap D ec R φ Rc x) = ec (D x) + δφ x := by
    intro x hxD hxΩ
    have hxR : x ∈ Rc.space := hΩR ⟨hxD, hxΩ⟩
    obtain ⟨hgV, hgeq⟩ := hgRc x hxR
    refine ⟨hVs hgV, ?_⟩
    rw [hgeq, hδeq x (hRsp ▸ hxR), hlin' x hxR, add_sub_cancel]
  have hG1 : ∀ x ∈ D.domain, regionGluedMap D ec R φ Rc x ∈ ec.source →
      D x ∈ ec.source ∧ ‖ec (regionGluedMap D ec R φ Rc x) - ec (D x)‖ ≤ e₁ := by
    intro x _ hgs
    by_cases hxR : x ∈ Rc.space
    · refine ⟨hsrc x hxR, ?_⟩
      rw [(hgRc x hxR).2, ← dist_eq_norm]
      exact (hclose x hxR).le.trans hτe₁
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨hgs, ?_⟩
      rw [sub_self, norm_zero]
      exact he₁.le
  have hfC : ∀ x ∈ D.domain, D x ∈ ec.source → 0 ≤ ℓ (ec (D x)) := fun x hx hs =>
    (hCchart _ hs).mp (hmapC hx)
  have hg4 : ∀ x ∈ D.domain, regionGluedMap D ec R φ Rc x ∈ ec.source →
      0 ≤ ℓ (ec (regionGluedMap D ec R φ Rc x)) ∧
        (x ∈ frontier D.domain ↔ ℓ (ec (regionGluedMap D ec R φ Rc x)) = 0) := by
    intro x hxD hgs
    by_cases hxR : x ∈ Rc.space
    · rw [(hgRc x hxR).2]
      refine ⟨hℓ0 x hxR, ?_⟩
      rw [hℓL x hxR, hLspace]
      exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨hfC x hxD hgs, ?_⟩
      rw [← hBdchart _ hgs]
      constructor
      · intro hfr
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
          rw [hproper]
          exact hfr
        exact hmem.2
      · intro hB
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hxD, hB⟩
        rw [hproper] at hmem
        exact hmem
  have hblocks : ∀ p ∈ t, ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ)
      (La' Lb' : ℝ), IsStableCrossingBlock (regionGluedMap D ec R φ Rc) D.domain ec ℓ BdM
        (A' p p.2) (r' p p.2) (tlo' p p.2) SA' SB' a' b' La' Lb' (η / 2) := fun p hp =>
    hmain p p.2 _ δφ lam (hlam p hp) hδpl hδL
      (fun x hx hgs => ⟨(hG1 x hx hgs).1, (hG1 x hx hgs).2.trans (he₁le p hp)⟩) hfC hgΩ hgK hg4
  choose! SA' SB' a' b' La' Lb' hblk' using hblocks
  refine hasStableCrossingBlocks_of_finset (half_pos hη) t (fun p => A' p p.2)
    (fun p => r' p p.2) (fun p => tlo' p p.2) SA' SB' a' b' La' Lb' ?_ hblk'
  intro y hy
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hDP hy)
  refine mem_iUnion₂.mpr ⟨p, hp, hOin p p.2 y hyp ?_⟩
  obtain ⟨⟨x, hx, -, -, -, hgx, -⟩, -⟩ := hy
  have hys : y ∈ ec.source := hOs p p.2 hyp
  rw [← hgx] at hys ⊢
  exact (hg4 x hx hys).1

open Classical in
theorem exists_protectedSubdivision_in_adaptedChart [CompactSpace M]
    (D : SingularTwoCell M) {BdM C Z O W V : Set M} {η κ δ ε : ℝ}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C)
    (hnormal : ∀ y ∈ doublePointSet (⇑D) D.domain ∩ O,
      ∃ e₀ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e₀.source ∧
        HasPLNormalDoubleCrossingAt (e₀ ∘ ⇑D) (D.domain ∩ ⇑D ⁻¹' e₀.source)
          (e₀ '' (e₀.source ∩ BdM)) (e₀ y))
    (hZclosed : IsClosed Z) (hOopen : IsOpen O) (hZO : Z ⊆ O)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (hℓ : ℓ ≠ 0) (hVopen : IsOpen V) (hVec : closure V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRman : IsCombinatorialManifoldWithBoundary 2 Rc)
    (hLR : Lc.faces ⊆ Rc.faces) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hWV : closure W ⊆ V) (hAfree : Disjoint Ac.space (⇑D ⁻¹' closure W))
    (hstable : HasStableCrossingBlocks (⇑D) D.domain ec ℓ BdM
      (Z ∩ closure (V \ closure W)) η)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hTfin : T.faces.Finite)
    (hTspace : T.space = D.domain) (hTstar : StarInj T (⇑D))
    (hκ : 0 < κ) (hδ : 0 < δ) (hε : 0 < ε)
    (hcert : ∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
      StarInj T g → UniformInjectivityScale D.domain g κ ∧
        ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2)
    (hconv : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < δ) :
    ∃ (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) (K : Set M),
      0 < τ ∧ IsSubdivision R Rc ∧ R.faces.Finite ∧
        (∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
          EqOn (fun x => ec (D x)) A
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))) ∧
        IsCompact K ∧ K ⊆ V ∧ ⇑D '' Rc.space ⊆ interior K ∧
        ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
          (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
          AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
          IsPiecewiseAffineOn (simplicialMap R φ) Rc.space ∧
            (∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < ε) ∧
            EqOn (simplicialMap R φ) (fun x => ec (D x)) Ac.space ∧
            (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
            (∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space) ∧
            (∀ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) →
              Disjoint
                (simplicialMap R φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
                (⇑ec '' closure W)) ∧
            MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) ∧
            regionGluedMap D ec R φ Rc '' Rc.space ⊆ K ∧
            StarInj T (regionGluedMap D ec R φ Rc) ∧
            (∀ y ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain ∩ Z ∩ K,
              (∃ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) ∧
                  (D.domain ∩ regionGluedMap D ec R φ Rc ⁻¹' {y} ∩
                    convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) →
                ∃ e₁ ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e₁.source ∧
                  HasPLNormalDoubleCrossingAt (⇑e₁ ∘ regionGluedMap D ec R φ Rc)
                    (D.domain ∩ regionGluedMap D ec R φ Rc ⁻¹' e₁.source)
                    (⇑e₁ '' (e₁.source ∩ BdM)) (e₁ y)) ∧
            HasStableCrossingBlocks (regionGluedMap D ec R φ Rc) D.domain ec ℓ BdM
              (Z ∩ closure (V \ closure W)) (η / 2) := by
  let _ := hfiber
  let _ := hnormal
  let _ := hOopen
  let _ := hZO
  let _ := hRman
  let _ := hLR
  have hVs : V ⊆ ec.source := subset_closure.trans hVec
  have hRsrc : Rc.space ⊆ ⇑D ⁻¹' ec.source := fun x hx => hVs (hRV hx)
  have : Finite Rc.faces := hRfin.to_subtype
  have : Finite Ac.faces := (hRfin.subset hAR).to_subtype
  have hWc : IsCompact (closure W) := isClosed_closure.isCompact
  have hWs : closure W ⊆ ec.source := hWV.trans (subset_closure.trans hVec)
  have hAR' : Ac.space ⊆ Rc.space := space_mono_of_faces_subset hAR
  have hKA : IsCompact (⇑ec '' (⇑D '' Ac.space)) :=
    ((isPolyhedron_space Ac).isCompact.image_of_continuousOn
      (D.continuousOn.mono (hAR'.trans hRdom))).image_of_continuousOn
      (ec.continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hRsrc (hAR' hx))
  have hKW : IsClosed (⇑ec '' closure W) :=
    (hWc.image_of_continuousOn (ec.continuousOn.mono hWs)).isClosed
  have hdisj : Disjoint (⇑ec '' (⇑D '' Ac.space)) (⇑ec '' closure W) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ ⟨w, hw, hwa⟩
    have h1 : w = D a := ec.injOn (hWs hw) (hRsrc (hAR' ha)) hwa
    exact Set.disjoint_left.mp hAfree ha (show D a ∈ closure W by rw [← h1]; exact hw)
  obtain ⟨d₀, hd₀, hd₀'⟩ := exists_pos_le_dist_of_disjoint hKA hKW hdisj
  have hd₀A : ∀ a ∈ Ac.space, ∀ w ∈ closure W, d₀ ≤ dist (ec (D a)) (ec w) :=
    fun a ha w hw => hd₀' _ (mem_image_of_mem ec (mem_image_of_mem D ha)) _
      (mem_image_of_mem ec hw)
  obtain ⟨R, hsub, hRfin', hlinear, hinjR, hmesh⟩ :=
    exists_isSubdivision_affine_injOn_closedStar_mesh D hloc hec Rc hRfin hRdom hRsrc
      (half_pos hd₀)
  have hL : IsCompact (⇑D '' Rc.space) :=
    (isPolyhedron_space Rc).isCompact.image_of_continuousOn (D.continuousOn.mono hRdom)
  obtain ⟨ρ, hρ, -, hKc, hKV, hKint⟩ := exists_pos_cthickening_chart_nhds ec hVopen hVs hL
    (by rintro _ ⟨x, hx, rfl⟩; exact hRV hx)
  have hconvV : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V := fun x hx z hz => (hconv x hx z hz).1
  obtain ⟨τb, hτb, hstar⟩ := exists_pos_starInj_regionGluedMap D hloc ec ℓ hVs Rc Lc Ac R hsub
    hRfin' hlinear hAR hRdom hRV hinjR hΩ hΩR hNb hNbfr hNbA T hTfin hTspace hTstar hε hconvV
  have hτa : 0 < min (d₀ / 2) (min ε ρ) := lt_min (half_pos hd₀) (lt_min hε hρ)
  have hτS : 0 < min (min (d₀ / 2) (min ε ρ)) τb := lt_min hτa hτb
  have hle1 : ∀ {τ : ℝ}, τ ≤ min (d₀ / 2) (min ε ρ) → τ ≤ d₀ / 2 := fun h =>
    h.trans (min_le_left _ _)
  have hle2 : ∀ {τ : ℝ}, τ ≤ min (d₀ / 2) (min ε ρ) → τ ≤ ε := fun h =>
    h.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : ∀ {τ : ℝ}, τ ≤ min (d₀ / 2) (min ε ρ) → τ ≤ ρ := fun h =>
    h.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSa : min (min (d₀ / 2) (min ε ρ)) τb ≤ min (d₀ / 2) (min ε ρ) := min_le_left _ _
  obtain ⟨τd, hτd, hτdS, hpersist⟩ := exists_pos_hasStableCrossingBlocks_regionGluedMap D hloc
    hproper hmapC hZclosed ec ℓ hVs hCchart hBdchart Rc Lc Ac R hsub hRfin' hlinear hAR hRdom
    hRV hLspace hΩ hΩR hNb hNbfr hNbA hstable T hκ hδ hcert hτS fun Bv φ hadm => by
      obtain ⟨-, c2, -, c4, c5, -, c7, -⟩ := admissibleVertexMap_region_clauses D hproper hmapC
        ec ℓ hVs hCchart hBdchart Rc Lc Ac R hsub hRfin' hlinear hAR hRdom hRV hLspace hd₀A
        hmesh (hle1 hSa) (hle2 hSa) hconvV (hle3 hSa) subset_rfl hadm
      exact ⟨hstar Bv φ (hadm.mono (min_le_right _ _)), c7,
        fun x hx => (hconv x hx _ ((c2 x hx).trans_le (hle2 hSa))).2, c4, c5⟩
  have hτda : τd ≤ min (d₀ / 2) (min ε ρ) := hτdS.trans hSa
  refine ⟨R, τd, ec.symm '' cthickening ρ (⇑ec '' (⇑D '' Rc.space)), hτd, hsub, hRfin', hlinear,
    hKc, hKV, hKint, fun Bv φ hadm => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := admissibleVertexMap_region_clauses D hproper hmapC
    ec ℓ hVs hCchart hBdchart Rc Lc Ac R hsub hRfin' hlinear hAR hRdom hRV hLspace hd₀A hmesh
    (hle1 hτda) (hle2 hτda) hconvV (hle3 hτda) subset_rfl hadm
  have hst := hstar Bv φ (hadm.mono (hτdS.trans (min_le_right _ _)))
  have hpers := hpersist Bv φ hadm
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hKcΩ : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover (hRsp ▸ (isPolyhedron_space Rc).isCompact.isClosed)
      hNb hNbfr hNbA
  have hgK : ∀ x ∈ D.domain, x ∉ closure (Rc.space \ Ac.space) →
      regionGluedMap D ec R φ Rc x = D x := by
    intro x _ hxK
    by_cases hxR : x ∈ Rc.space
    · have hxA : x ∈ Ac.space := by
        by_contra hxA
        exact hxK (subset_closure ⟨hxR, hxA⟩)
      rw [regionGluedMap_of_mem D ec R φ hxR, c3 hxA, ec.left_inv (hRsrc hxR)]
    · exact regionGluedMap_of_notMem D ec R Rc φ hxR
  refine ⟨c1, fun x hx => (c2 x hx).trans_le (hle2 hτda), c3, c4, c5, c6, c7, c8, hst, ?_, hpers⟩
  rintro y ⟨⟨hyDP, hyZ⟩, hyK⟩ ⟨σ, hσ, ⟨v, hvσ, hvA⟩, x, ⟨hxD, hxy⟩, hxσ⟩
  have hxR : x ∈ Rc.space := hRsp ▸ R.convexHull_subset_space hσ hxσ
  have hgx : regionGluedMap D ec R φ Rc x = y := hxy
  have hecy : ec y = simplicialMap R φ x := by
    rw [← hgx]
    exact (regionGluedMap_chart_of_mem D ec hVs R Rc φ c7 hxR).2
  have hyW : y ∉ closure W := by
    intro hyW
    exact Set.disjoint_left.mp (c6 σ hσ ⟨v, hvσ, hvA⟩) ⟨x, hxσ, rfl⟩ ⟨y, hyW, hecy⟩
  have hyQ : y ∈ Z ∩ closure (V \ closure W) := ⟨hyZ, subset_closure ⟨hKV hyK, hyW⟩⟩
  obtain ⟨-, m, A, r, tlo, SA, SB, a, b, La, Lb, hcov, hblk⟩ := hpers
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hyDP, hyQ⟩)
  let D' : SingularTwoCell M :=
    { domain := D.domain
      isPLBall_domain := D.isPLBall_domain
      toFun := regionGluedMap D ec R φ Rc
      isPLOn := isPLOn_regionGluedMap D hec hVs R Rc hRfin' hRsp hRdom φ c7 hΩ hΩR
        isClosed_closure hKcΩ hgK }
  exact hasPLNormalDoubleCrossingAt_of_isStableCrossingBlock D' ec ℓ hec hℓ hBdchart (hblk i)
    hyDP hi

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ProtectedSubdivisionInAdaptedChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GenericVertexMapLinesPlanes.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem finrank_direction_affineSpan_image_le_card_sub_one {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (ψ : ι → E) :
    Module.finrank ℝ (affineSpan ℝ (ψ '' ↑s)).direction ≤ s.card - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.coe_empty, image_empty, AffineSubspace.span_empty, AffineSubspace.direction_bot,
      finrank_bot]
    exact Nat.zero_le _
  · have := finrank_direction_affineSpan_image_lt_card hs ψ
    omega

theorem exists_small_vertexMap_generic_lines_planes_in_halfSpace {ι ιS ιP : Type*}
    [DecidableEq ι] [Finite ιS] [Finite ιP] (U Vf Bv : Finset ι) (Afz : Set ι)
    [DecidablePred (· ∈ Afz)] (hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Afz)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (φ₀ : ι → EuclideanSpace ℝ (Fin 3))
    (hφ₀ : ∀ u ∈ U, (ℓ (φ₀ u) = 0 ↔ u ∈ Bv) ∧ 0 ≤ ℓ (φ₀ u))
    (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hS : ∀ j, Module.finrank ℝ (S j).direction = 1)
    (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → EuclideanSpace ℝ (Fin 3), EqOn φ φ₀ (↑Vf)ᶜ ∧ (∀ u, dist (φ u) (φ₀ u) < ε) ∧
      (∀ u ∈ Vf, (u ∈ Bv → ℓ (φ u) = 0) ∧ (u ∉ Bv → 0 < ℓ (φ u))) ∧
      (∀ s ⊆ U, s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
        AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
          AffineIndependent ℝ (fun u : s => φ u)) ∧
      (∀ u ∈ Vf, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ S j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∉ P j) ∧
      (∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∈ P j →
                ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j) := by
  have hker2 : Module.finrank ℝ (LinearMap.ker ℓ) = 2 := by
    have hrange : LinearMap.range ℓ = ⊤ := by
      obtain ⟨q, hq⟩ : ∃ q, ℓ q ≠ 0 := by
        by_contra h
        push Not at h
        exact hℓ (LinearMap.ext h)
      refine eq_top_iff.mpr fun r _ => ⟨(r / ℓ q) • q, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hq]
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  let Inv : Finset ι → (ι → EuclideanSpace ℝ (Fin 3)) → Prop := fun T φ =>
    EqOn φ φ₀ (↑T)ᶜ ∧ (∀ u, dist (φ u) (φ₀ u) < ε) ∧
      (∀ u ∈ T, (u ∈ Bv → ℓ (φ u) = 0) ∧ (u ∉ Bv → 0 < ℓ (φ u))) ∧
      (∀ s ⊆ U, (∀ u ∈ s, u ∈ Vf → u ∈ T) → s.card ≤ 4 → (s ∩ Bv).card ≤ 3 →
        AffineIndependent ℝ (fun u : s.filter (· ∈ Afz) => φ u) →
          AffineIndependent ℝ (fun u : s => φ u)) ∧
      (∀ u ∈ T, ∀ j, φ u ∉ S j) ∧
      (∀ u ∈ T, ∀ j, (u ∈ Bv → ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j) → φ u ∉ P j) ∧
      (∀ β ⊆ T, β.card = 3 → ¬β ⊆ Bv → ∀ j, ¬S j ≤ affineSpan ℝ (φ '' ↑β)) ∧
      (∀ α ⊆ T, ∀ β ⊆ T,
        ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
          (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
          (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
        ∀ j (w w' : ι → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
          ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
            ∑ u ∈ α, w u • φ u ∉ S j) ∧
      (∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∉ P j) ∧
      (∀ α ⊆ T, ∀ β ⊆ T, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
        Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
          ∀ w w' : ι → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 → (∀ u ∈ β, 0 < w' u) →
            ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
              ∑ u ∈ α, w u • φ u ∈ P j →
                ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j)
  have hbase : Inv ∅ φ₀ := by
    refine ⟨fun _ _ => rfl, fun u => by simpa using hε,
      fun u hu => absurd hu (Finset.notMem_empty u), ?_,
      fun u hu => absurd hu (Finset.notMem_empty u), fun u hu => absurd hu (Finset.notMem_empty u),
      ?_, ?_, ?_, ?_⟩
    · intro s hsU hfree _ _ hfrz
      have hall : ∀ u ∈ s, u ∈ Afz := fun u hu => by
        by_contra hA
        exact Finset.notMem_empty u (hfree u hu ((hVf u).mpr ⟨hsU hu, hA⟩))
      rwa [Finset.filter_true_of_mem hall] at hfrz
    · intro β hβ h3
      rw [Finset.subset_empty.mp hβ] at h3
      simp at h3
    · intro α hα β _ hk
      rw [Finset.subset_empty.mp hα] at hk
      simp at hk
    · intro α hα β _ h3
      rw [Finset.subset_empty.mp hα] at h3
      simp at h3
    · intro α hα β _ h3
      rw [Finset.subset_empty.mp hα] at h3
      simp at h3
  have hKg : ∀ (T : Finset ι) (v : ι), {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
      (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3}.Finite :=
    fun T v => U.powerset.finite_toSet.subset fun s hs => Finset.mem_powerset.mpr hs.1
  have hphase1 : ∀ T : Finset ι, T ⊆ Vf.filter (· ∈ Bv) → ∃ φ, Inv T φ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨φ₀, hbase⟩
    | @insert v T hvT ih =>
      intro hsub
      obtain ⟨φ, hfix, hclose, hlay, hguard, hline, hplane, htri, hskel, hfold, hcross⟩ :=
        ih ((Finset.subset_insert v T).trans hsub)
      have hvmem := Finset.mem_filter.mp (hsub (Finset.mem_insert_self v T))
      have hvV : v ∈ Vf := hvmem.1
      have hvB : v ∈ Bv := hvmem.2
      have hTB : T ⊆ Bv := fun u hu =>
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hu))).2
      have hvU : v ∈ U := ((hVf v).mp hvV).1
      have hφ₀v : ℓ (φ₀ v) = 0 := ((hφ₀ v hvU).1).mpr hvB
      have hzeroB : ∀ u ∈ U, ℓ (φ u) = 0 → u ∈ Bv := fun u huU hu => by
        by_cases huT : u ∈ T
        · exact hTB huT
        · rw [hfix huT] at hu
          exact ((hφ₀ u huU).1).mp hu
      obtain ⟨L0, hL0⟩ : ∃ L0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          L0 = (LinearMap.ker ℓ).toAffineSubspace := ⟨_, rfl⟩
      have hL0dir : Module.finrank ℝ L0.direction = 2 := by
        rw [hL0, Submodule.toAffineSubspace_direction, hker2]
      have hmemL0 : ∀ q, q ∈ L0 ↔ ℓ q = 0 := fun q => by
        rw [hL0, Submodule.mem_toAffineSubspace, LinearMap.mem_ker]
      have hpos : (0 : ENNReal) < Module.finrank ℝ L0.direction := by
        rw [hL0dir]
        norm_num
      have hpos' : 0 < Module.finrank ℝ L0.direction := by
        rw [hL0dir]
        norm_num
      obtain ⟨Bk, hBk, hBkx⟩ := exists_dimH_lt_skeleton_update_boundary hvB hTB φ S hline hskel
      obtain ⟨Bg, hBg⟩ : ∃ Bg : Set (EuclideanSpace ℝ (Fin 3)), Bg = ⋃ s ∈ {s : Finset ι |
          s ⊆ U ∧ v ∈ s ∧ (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧
            (s ∩ Bv).card ≤ 3}, (affineSpan ℝ (φ '' ↑(s.erase v)) : Set _) := ⟨_, rfl⟩
      have hBgsmall : dimH (Bg ∩ L0) < Module.finrank ℝ L0.direction := by
        rw [hBg]
        refine dimH_biUnion_inter_lt (hKg T v) _ _ hpos fun s hs =>
          dimH_inter_lt_of_not_le hpos' ?_
        obtain ⟨hsU, hvs, -, h4, h3⟩ := hs
        intro hle
        have h1 : 2 ≤ Module.finrank ℝ (affineSpan ℝ (φ '' ↑(s.erase v))).direction := by
          have := Submodule.finrank_mono (AffineSubspace.direction_le hle)
          rwa [hL0dir] at this
        have h2 := finrank_direction_affineSpan_image_le_card_sub_one (s.erase v) φ
        have hce := Finset.card_erase_of_mem hvs
        have heq : L0 = affineSpan ℝ (φ '' ↑(s.erase v)) :=
          eq_of_le_of_finrank_direction_le hle ⟨0, (hmemL0 0).mpr (map_zero ℓ)⟩ (by omega)
        have hsB : s ⊆ Bv := by
          intro u hu
          by_cases huv : u = v
          · rw [huv]
            exact hvB
          · have hu' : u ∈ s.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            have hmem : φ u ∈ L0 := by
              rw [heq]
              exact subset_affineSpan ℝ _ (mem_image_of_mem φ hu')
            exact hzeroB u (hsU hu) ((hmemL0 _).mp hmem)
        rw [Finset.inter_eq_left.mpr hsB] at h3
        omega
      have hBSsmall : dimH ((⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∩ L0) <
          Module.finrank ℝ L0.direction := by
        rw [iUnion_inter]
        refine dimH_iUnion_lt_of_finite hpos fun j => ?_
        calc dimH ((S j : Set (EuclideanSpace ℝ (Fin 3))) ∩ L0) ≤
              dimH (S j : Set (EuclideanSpace ℝ (Fin 3))) := dimH_mono inter_subset_left
          _ < 2 := dimH_lt_two_of_finrank_direction_le_one (S j) (hS j).le
          _ = Module.finrank ℝ L0.direction := by
              rw [hL0dir]
              norm_num
      have hBPsmall : dimH ((⋃ j ∈ {j | ¬L0 ≤ P j}, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∩
          L0) < Module.finrank ℝ L0.direction :=
        dimH_biUnion_inter_lt (toFinite _) _ _ hpos fun j hj => dimH_inter_lt_of_not_le hpos' hj
      have hBksmall : dimH (Bk ∩ L0) < Module.finrank ℝ L0.direction :=
        calc dimH (Bk ∩ L0) ≤ dimH Bk := dimH_mono inter_subset_left
          _ < 2 := hBk
          _ = Module.finrank ℝ L0.direction := by
              rw [hL0dir]
              norm_num
      have hsmall : dimH ((Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j ∈ {j | ¬L0 ≤ P j}, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bk) ∩ L0) <
          Module.finrank ℝ L0.direction := by
        rw [union_inter_distrib_right, union_inter_distrib_right, union_inter_distrib_right,
          dimH_union, dimH_union, dimH_union]
        exact max_lt (max_lt (max_lt hBgsmall hBSsmall) hBPsmall) hBksmall
      obtain ⟨x, hxL, hxU, hxB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt L0
        ((hmemL0 _).mpr hφ₀v) (ball_mem_nhds _ hε) hsmall
      have hinsB : insert v T ⊆ Bv := Finset.insert_subset hvB hTB
      refine ⟨Function.update φ v x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have huv : u ≠ v := fun h => hu (by
          rw [h]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self v T))
        rw [Function.update_of_ne huv]
        exact hfix fun h => hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      · intro u
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact mem_ball.mp hxU
        · rw [Function.update_of_ne huv]
          exact hclose u
      · intro u hu
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact ⟨fun _ => (hmemL0 x).mp hxL, fun h => absurd hvB h⟩
        · rw [Function.update_of_ne huv]
          exact hlay u ((Finset.mem_insert.mp hu).resolve_left huv)
      · exact guard_update_of_forall_notMem_affineSpan hVf hvV hguard
          fun s hsU hvs hfree h4 h3 hxs => hxB (Or.inl (Or.inl (Or.inl (by
            rw [hBg]
            exact mem_biUnion (show s ∈ {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
              (∀ u ∈ s, u ∈ Vf → u ∈ insert v T) ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3} from
                ⟨hsU, hvs, hfree, h4, h3⟩) hxs))))
      · intro u hu j
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h⟩))))
        · rw [Function.update_of_ne huv]
          exact hline u ((Finset.mem_insert.mp hu).resolve_left huv) j
      · intro u hu j hpre
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          have hnle : ¬L0 ≤ P j := by
            rw [hL0]
            exact hpre (huv ▸ hvB)
          exact fun h => hxB (Or.inl (Or.inr (mem_biUnion hnle h)))
        · rw [Function.update_of_ne huv]
          exact hplane u ((Finset.mem_insert.mp hu).resolve_left huv) j hpre
      · intro β hβ _ hβB
        exact absurd (hβ.trans hinsB) hβB
      · exact hBkx x fun h => hxB (Or.inr h)
      · intro α hα _ _ _ hαB
        exact absurd (hα.trans hinsB) hαB
      · intro α hα _ _ _ _ hαB
        exact absurd (hα.trans hinsB) hαB
  have hphase2 : ∀ T : Finset ι, T ⊆ Vf.filter (· ∉ Bv) →
      ∃ φ, Inv (Vf.filter (· ∈ Bv) ∪ T) φ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨φ, hφ⟩ := hphase1 _ subset_rfl
      exact ⟨φ, by rwa [Finset.union_empty]⟩
    | @insert v T hvT ih =>
      intro hsub
      obtain ⟨φ, hfix, hclose, hlay, hguard, hline, hplane, htri, hskel, hfold, hcross⟩ :=
        ih ((Finset.subset_insert v T).trans hsub)
      have hvmem := Finset.mem_filter.mp (hsub (Finset.mem_insert_self v T))
      have hvV : v ∈ Vf := hvmem.1
      have hvB : v ∉ Bv := hvmem.2
      have hvU : v ∈ U := ((hVf v).mp hvV).1
      have hφ₀v : 0 < ℓ (φ₀ v) := lt_of_le_of_ne (hφ₀ v hvU).2
        fun h => hvB (((hφ₀ v hvU).1).mp h.symm)
      have hT'V : Vf.filter (· ∈ Bv) ∪ T ⊆ Vf := Finset.union_subset (Finset.filter_subset _ _)
        fun u hu => (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hu))).1
      rw [Finset.union_insert]
      obtain ⟨T', hT'⟩ : ∃ T' : Finset ι, T' = Vf.filter (· ∈ Bv) ∪ T := ⟨_, rfl⟩
      rw [← hT'] at hfix hlay hguard hline hplane htri hskel hfold hcross hT'V ⊢
      have hind : ∀ s ⊆ T', s.card ≤ 3 → AffineIndependent ℝ (fun u : s => φ u) := by
        intro s hs h3
        refine hguard s (fun u hu => ((hVf u).mp (hT'V (hs hu))).1) (fun u hu _ => hs hu)
          (by omega) ((Finset.card_le_card Finset.inter_subset_left).trans h3) ?_
        have hempty : IsEmpty (s.filter (· ∈ Afz)) := ⟨fun u =>
          ((hVf u).mp (hT'V (hs (Finset.mem_filter.mp u.2).1))).2 (Finset.mem_filter.mp u.2).2⟩
        exact affineIndependent_of_subsingleton ℝ _
      obtain ⟨Bt, hBt, hBtx⟩ := exists_dimH_lt_tri_update (v := v) φ S hS hline htri
      obtain ⟨Bs, hBs, hBsx⟩ := exists_dimH_lt_skeleton_update hvB φ S hS hind hline htri hskel
      obtain ⟨Bf, hBf, hBfx⟩ := exists_dimH_lt_fold_update (v := v) φ ℓ P hind hplane hfold
      obtain ⟨Bc, hBc, hBcx⟩ := exists_dimH_lt_cross_update (v := v) φ ℓ P hind hplane hcross
      obtain ⟨Bg, hBg⟩ : ∃ Bg : Set (EuclideanSpace ℝ (Fin 3)), Bg = ⋃ s ∈ {s : Finset ι |
          s ⊆ U ∧ v ∈ s ∧ (∀ u ∈ s, u ∈ Vf → u ∈ insert v T') ∧ s.card ≤ 4 ∧
            (s ∩ Bv).card ≤ 3}, (affineSpan ℝ (φ '' ↑(s.erase v)) : Set _) := ⟨_, rfl⟩
      have hBgsmall : dimH Bg < 3 := by
        have h := dimH_biUnion_inter_lt (hKg T' v)
          (fun s => (affineSpan ℝ (φ '' ↑(s.erase v)) : Set (EuclideanSpace ℝ (Fin 3)))) univ
          (c := 3) (by norm_num) fun s hs => by
            rw [inter_univ]
            refine dimH_lt_three_of_finrank_direction_le_two _ ?_
            have h1 := finrank_direction_affineSpan_image_le_card_sub_one (s.erase v) φ
            have h2 := Finset.card_erase_of_mem hs.2.1
            have h3 := hs.2.2.2.1
            omega
        rw [inter_univ] at h
        rw [hBg]
        exact h
      have hBSsmall : dimH (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) < 3 :=
        dimH_iUnion_lt_of_finite (by norm_num) fun j =>
          dimH_lt_three_of_finrank_direction_le_two (S j) (by rw [hS j]; norm_num)
      have hBPsmall : dimH (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) < 3 :=
        dimH_iUnion_lt_of_finite (by norm_num) fun j =>
          dimH_lt_three_of_finrank_direction_le_two (P j) (hP j)
      have hsmall3 : dimH (Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bt ∪ Bs ∪ Bf ∪ Bc) < 3 := by
        rw [dimH_union, dimH_union, dimH_union, dimH_union, dimH_union, dimH_union]
        exact max_lt (max_lt (max_lt (max_lt (max_lt (max_lt hBgsmall hBSsmall) hBPsmall) hBt)
          hBs) hBf) hBc
      have hsmall : dimH ((Bg ∪ (⋃ j, (S j : Set (EuclideanSpace ℝ (Fin 3)))) ∪
          (⋃ j, (P j : Set (EuclideanSpace ℝ (Fin 3)))) ∪ Bt ∪ Bs ∪ Bf ∪ Bc) ∩
            (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))) <
          Module.finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))).direction := by
        rw [AffineSubspace.top_coe, inter_univ, AffineSubspace.direction_top, finrank_top,
          finrank_euclideanSpace_fin]
        exact_mod_cast hsmall3
      have hUx : ball (φ₀ v) ε ∩ {q | 0 < ℓ q} ∈ 𝓝 (φ₀ v) :=
        Filter.inter_mem (ball_mem_nhds _ hε) ((isOpen_lt continuous_const
          (LinearMap.continuous_of_finiteDimensional ℓ)).mem_nhds hφ₀v)
      obtain ⟨x, -, hxU, hxB⟩ := exists_mem_inter_notMem_of_dimH_inter_lt ⊤
        (AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin 3)) (φ₀ v)) hUx hsmall
      refine ⟨Function.update φ v x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have huv : u ≠ v := fun h => hu (by
          rw [h]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self v T'))
        rw [Function.update_of_ne huv]
        exact hfix fun h => hu (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
      · intro u
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact mem_ball.mp hxU.1
        · rw [Function.update_of_ne huv]
          exact hclose u
      · intro u hu
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact ⟨fun h => absurd h hvB, fun _ => hxU.2⟩
        · rw [Function.update_of_ne huv]
          exact hlay u ((Finset.mem_insert.mp hu).resolve_left huv)
      · exact guard_update_of_forall_notMem_affineSpan hVf hvV hguard
          fun s hsU hvs hfree h4 h3 hxs => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inl (by
              rw [hBg]
              exact mem_biUnion (show s ∈ {s : Finset ι | s ⊆ U ∧ v ∈ s ∧
                (∀ u ∈ s, u ∈ Vf → u ∈ insert v T') ∧ s.card ≤ 4 ∧ (s ∩ Bv).card ≤ 3} from
                  ⟨hsU, hvs, hfree, h4, h3⟩) hxs)))))))
      · intro u hu j
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr (mem_iUnion.mpr ⟨j, h⟩)))))))
        · rw [Function.update_of_ne huv]
          exact hline u ((Finset.mem_insert.mp hu).resolve_left huv) j
      · intro u hu j hpre
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          exact fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h⟩))))))
        · rw [Function.update_of_ne huv]
          exact hplane u ((Finset.mem_insert.mp hu).resolve_left huv) j hpre
      · exact hBtx x fun h => hxB (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact hBsx x fun h => hxB (Or.inl (Or.inl (Or.inr h)))
      · exact hBfx x fun h => hxB (Or.inl (Or.inr h))
      · exact hBcx x fun h => hxB (Or.inr h)
  have hfinal := hphase2 (Vf.filter (· ∉ Bv)) subset_rfl
  have hVeq : Vf.filter (· ∈ Bv) ∪ Vf.filter (· ∉ Bv) = Vf :=
    Finset.filter_union_filter_not_eq _ _
  rw [hVeq] at hfinal
  obtain ⟨φ, hfix, hclose, hlay, hguard, -, hplane, -, hskel, hfold, hcross⟩ := hfinal
  exact ⟨φ, hfix, hclose, hlay, fun s hsU h4 h3 => hguard s hsU (fun u _ hu => hu) h4 h3, hplane,
    hskel, hfold, hcross⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GenericVertexMapLinesPlanes.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/WallGenericVertexMap.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem simplicialMap_eq_of_eqOn_affineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Geometry.SimplicialComplex ℝ E) (f : E → F)
    {s : Finset E} (hs : s ∈ K.faces) {A : E →ᵃ[ℝ] F} (hA : EqOn f A (convexHull ℝ (s : Set E)))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : simplicialMap K f x = f x := by
  rw [simplicialMap_eq_of_mem K f hs hx, hA hx]
  have hw := sum_weights hx
  have h1 : ∑ v ∈ s, weights s x v • v = s.affineCombination ℝ id (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s id (weights s x) hw).symm
  have h2 : ∑ v ∈ s, weights s x v • A v = s.affineCombination ℝ (A ∘ id) (weights s x) :=
    (Finset.affineCombination_eq_linear_combination s (A ∘ id) (weights s x) hw).symm
  calc ∑ v ∈ s, weights s x v • f v
      = ∑ v ∈ s, weights s x v • A v := Finset.sum_congr rfl fun v hv => by
          rw [hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    _ = A (∑ v ∈ s, weights s x v • v) := by
        rw [h1, h2, Finset.map_affineCombination s id (weights s x) hw A]
    _ = A x := by rw [sum_weights_smul hx]

open Classical in
theorem faces_cases_of_simplicialMap_eq_of_guard
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (hfr₁ : ∀ v ∈ σ₁, v ∉ Ac.space) (hfr₂ : ∀ v ∈ σ₂, v ∉ Ac.space)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ∈ openSimplex σ₁) (hx₂ : x₂ ∈ openSimplex σ₂)
    (hne : x₁ ≠ x₂) (heq : simplicialMap R φ x₁ = simplicialMap R φ x₂) :
    (σ₁.card = 3 ∧ σ₂.card = 3 ∧ (σ₁ ∩ σ₂).card ≤ 1) ∨
      (σ₁.card = 2 ∧ σ₂.card = 3 ∧ Disjoint σ₁ σ₂) ∨
      (σ₁.card = 3 ∧ σ₂.card = 2 ∧ Disjoint σ₁ σ₂) ∨
      (σ₁.card = 2 ∧ σ₂.card = 2 ∧ Disjoint σ₁ σ₂ ∧ σ₁ ∪ σ₂ ⊆ Bv) := by
  have hvert : ∀ σ ∈ R.faces, (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun σ hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hcard3 : ∀ σ ∈ R.faces, σ.card ≤ 3 := by
    intro σ hσ
    have h := (R.indep hσ).card_le_finrank_succ
    have h2 := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : σ → EuclideanSpace ℝ (Fin 2))))
    rw [Fintype.card_coe] at h
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hx₁h := openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := openSimplex_subset_convexHull σ₂ hx₂
  have key : (σ₁ ∪ σ₂).card ≤ 4 → ((σ₁ ∪ σ₂) ∩ Bv).card ≤ 3 → False := by
    intro h4 h3
    have hsR : ((σ₁ ∪ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices := by
      rw [Finset.coe_union]
      exact union_subset (hvert σ₁ hσ₁) (hvert σ₂ hσ₂)
    have hfree : ∀ v ∈ σ₁ ∪ σ₂, v ∉ Ac.space := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hfr₁ v h
      · exact hfr₂ v h
    exact hne (eq_of_simplicialMap_eq_of_affineIndependent R φ hσ₁ hσ₂ hx₁h hx₂h
      (affineIndependent_of_wallGuard hℓ hguard hsR h4 h3 hfree) heq)
  have hc₁ := hcard3 σ₁ hσ₁
  have hc₂ := hcard3 σ₂ hσ₂
  have hui := Finset.card_union_add_card_inter σ₁ σ₂
  by_cases hB : σ₁ ∪ σ₂ ⊆ Bv
  · have h1 : σ₁.card ≤ 2 := by
      by_contra h
      exact htri σ₁ hσ₁ (by omega) (Finset.subset_union_left.trans hB)
    have h2 : σ₂.card ≤ 2 := by
      by_contra h
      exact htri σ₂ hσ₂ (by omega) (Finset.subset_union_right.trans hB)
    have hinter : (σ₁ ∪ σ₂) ∩ Bv = σ₁ ∪ σ₂ := Finset.inter_eq_left.mpr hB
    by_cases h4 : (σ₁ ∪ σ₂).card ≤ 3
    · exact (key (by omega) (by rw [hinter]; exact h4)).elim
    · have hdis : (σ₁ ∩ σ₂).card = 0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hdis), hB⟩))
  · have hlt : ((σ₁ ∪ σ₂) ∩ Bv).card < (σ₁ ∪ σ₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h => hB ?_⟩)
      rw [← h]
      exact Finset.inter_subset_right
    have h5 : 5 ≤ (σ₁ ∪ σ₂).card := by
      by_contra h
      exact key (by omega) (by omega)
    by_cases h0 : (σ₁ ∩ σ₂).card = 0
    · have hdisj : Disjoint σ₁ σ₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      have hcases : (σ₁.card = 3 ∧ σ₂.card = 3) ∨ (σ₁.card = 2 ∧ σ₂.card = 3) ∨
          (σ₁.card = 3 ∧ σ₂.card = 2) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h2, hdisj⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, hdisj⟩))
    · exact Or.inl ⟨by omega, by omega, by omega⟩

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem not_subset_boundary_of_card_eq_three_of_eqOn_affineMap (D : SingularTwoCell M)
    {BdM V : Set M} (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hVec : V ⊆ ec.source) (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    {Rc R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))} (hsub : IsSubdivision R Rc)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB0 : ∀ v ∈ R.vertices, v ∈ Bv → ℓ (ec (D v)) = 0)
    {σ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ : σ ∈ R.faces) (h3 : σ.card = 3)
    {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : EqOn (fun x => ec (D x)) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))) :
    ¬σ ⊆ Bv := by
  intro hB
  have hσR : ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hzero : convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (ℓ.toAffineMap.comp A) ⁻¹' {0} := by
    refine convexHull_min (fun v hv => ?_) ((convex_singleton (0 : ℝ)).affine_preimage _)
    have hvV : v ∈ R.vertices := R.down_closed hσ (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
    have h0 : ℓ (ec (D v)) = 0 := hB0 v hvV (hB hv)
    have hAv : ec (D v) = A v := hA (subset_convexHull ℝ _ hv)
    rw [hAv] at h0
    exact h0
  have hint : interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = openSimplex σ :=
    interior_convexHull_eq_openSimplex (R.indep hσ) (by rw [h3, finrank_euclideanSpace_fin])
  have hc := centroid_mem_openSimplex (R.nonempty_of_mem_faces hσ)
  rw [← hint] at hc
  have hcR := hσR _ (interior_subset hc)
  have hcS : σ.centroid ℝ id ∈ interior D.domain :=
    interior_mono (fun z hz => hRdom (hσR z hz)) hc
  have hAc : ec (D (σ.centroid ℝ id)) = A (σ.centroid ℝ id) := hA (interior_subset hc)
  have hℓc : ℓ (ec (D (σ.centroid ℝ id))) = 0 := by
    rw [hAc]
    exact hzero (interior_subset hc)
  have hBd : D (σ.centroid ℝ id) ∈ BdM := (hBdchart _ (hVec (hRV hcR))).mpr hℓc
  have hfr : σ.centroid ℝ id ∈ frontier D.domain := by
    rw [← hproper]
    exact ⟨hRdom hcR, hBd⟩
  exact hfr.2 hcS

open Classical in
theorem notMem_wallSystemSkeleton_of_generic (D : SingularTwoCell M) {Eb : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb ∧
      ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x)
    {ιS : Type*} (S : ιS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hSk : ∀ y ∈ Eb, y ∈ wallSystemSkeleton Q ρ → ∃ j, ec y ∈ S j)
    (hskel : ∀ α ⊆ Vf, ∀ β ⊆ Vf,
      ((α.card = 3 ∧ β.card = 3 ∧ ¬α ⊆ Bv ∧ ¬β ⊆ Bv ∧ (α ∩ β).card ≤ 1) ∨
        (α.card = 3 ∧ ¬α ⊆ Bv ∧ β.card = 2 ∧ Disjoint α β) ∨
        (α.card = 2 ∧ β.card = 2 ∧ α ⊆ Bv ∧ β ⊆ Bv ∧ Disjoint α β)) →
      ∀ j (w w' : EuclideanSpace ℝ (Fin 2) → ℝ), (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
        (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 → ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u →
          ∑ u ∈ α, w u • φ u ∉ S j) :
    ∀ y ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D ec R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ := by
  rintro y ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ hfree hyskel
  have hG₁ := hfree x₁ ⟨hx₁S, hgx₁⟩
  have hG₂ := hfree x₂ ⟨hx₂S, hgx₂⟩
  have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
  have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
  have hRx₁ : x₁ ∈ Rc.space := hsub.space_eq ▸ hx₁R
  have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
  have hσ₁ := carrierFace_mem hx₁R
  have hσ₂ := carrierFace_mem hx₂R
  have hx₁o := mem_openSimplex_carrierFace hx₁R
  have hx₂o := mem_openSimplex_carrierFace hx₂R
  have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
  have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2, ← (hgR x₂ hRx₂).2, hgx₁, hgx₂]
  have hcases := faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂
    hx₁o hx₂o hne hpeq
  have hyE : y ∈ Eb := hgx₁ ▸ (hgR x₁ hRx₁).1
  obtain ⟨j, hj⟩ := hSk y hyE hyskel
  have hzS : simplicialMap R φ x₁ ∈ S j := by
    rw [← (hgR x₁ hRx₁).2, hgx₁]
    exact hj
  have hx₁h := openSimplex_subset_convexHull _ hx₁o
  have hx₂h := openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ carrierFace R x₁, 0 < weights (carrierFace R x₁) x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ carrierFace R x₂, 0 < weights (carrierFace R x₂) x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hσ₁V := hsubVf _ hσ₁ hfr₁
  have hσ₂V := hsubVf _ hσ₂ hfr₂
  have hsums : ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v • φ v =
      ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v := by
    rw [← hp₁, ← hp₂, hpeq]
  have hz₁ : ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v • φ v ∈ S j := by
    rw [← hp₁]
    exact hzS
  have hz₂ : ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v ∈ S j := by
    rw [← hp₂, ← hpeq]
    exact hzS
  rcases hcases with ⟨h3₁, h3₂, hint⟩ | ⟨h2₁, h3₂, hd⟩ | ⟨h3₁, h2₂, hd⟩ | ⟨h2₁, h2₂, hd, hB⟩
  · exact hskel _ hσ₁V _ hσ₂V (Or.inl ⟨h3₁, h3₂, htri _ hσ₁ h3₁, htri _ hσ₂ h3₂, hint⟩) j _ _
      hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) hsums hz₁
  · exact hskel _ hσ₂V _ hσ₁V (Or.inr (Or.inl ⟨h3₂, htri _ hσ₂ h3₂, h2₁, hd.symm⟩)) j _ _
      hw₂p (sum_weights hx₂h) hw₁p (sum_weights hx₁h) hsums.symm hz₂
  · exact hskel _ hσ₁V _ hσ₂V (Or.inr (Or.inl ⟨h3₁, htri _ hσ₁ h3₁, h2₂, hd⟩)) j _ _
      hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) hsums hz₁
  · exact hskel _ hσ₁V _ hσ₂V (Or.inr (Or.inr ⟨h2₁, h2₂, Finset.subset_union_left.trans hB,
      Finset.subset_union_right.trans hB, hd⟩)) j _ _ hw₁p (sum_weights hx₁h) hw₂p
      (sum_weights hx₂h) hsums hz₁

open Classical in
theorem notMem_wallSystemCell_of_generic_edge (D : SingularTwoCell M) {BdM Eb : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hker : Module.finrank ℝ (LinearMap.ker ℓ) = 2)
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) (hRdom : Rc.space ⊆ D.domain)
    {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓ (φ v)))
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb ∧
      regionGluedMap D ec R φ Rc x ∈ ec.source ∧
        ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x)
    {ιP : Type*} (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2)
    (hPw : ∀ y ∈ Eb, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ec x ∈ P j)
    (hfold : ∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → ¬α ⊆ Bv → β.card = 2 → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j →
        ∀ w w' : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
          (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u → ∑ u ∈ α, w u • φ u ∉ P j) :
    ∀ y ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain,
      IsFreeDoubleGerm R Ac (regionGluedMap D ec R φ Rc) D.domain BdM y →
        ∀ σ ∈ R.faces, σ.card ≤ 2 →
          y ∈ regionGluedMap D ec R φ Rc ''
              (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
            ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w := by
  intro y hyd hfree σ hσ hσ2 hyim w hw hyw
  obtain ⟨hyB, hfr⟩ := hfree
  obtain ⟨x₁, ⟨hRx₁, hx₁σ⟩, hgx₁⟩ := hyim
  obtain ⟨a, haS, b, hbS, hab, hga, hgb⟩ := hyd
  obtain ⟨x₂, hx₂S, hne, hgx₂⟩ : ∃ x₂ ∈ D.domain, x₁ ≠ x₂ ∧
      regionGluedMap D ec R φ Rc x₂ = y := by
    by_cases hax : a = x₁
    · exact ⟨b, hbS, fun h => hab (hax.trans h), hgb⟩
    · exact ⟨a, haS, fun h => hax h.symm, hga⟩
  have hx₁S : x₁ ∈ D.domain := hRdom hRx₁
  have hG₁ := hfr x₁ ⟨hx₁S, hgx₁⟩
  have hG₂ := hfr x₂ ⟨hx₂S, hgx₂⟩
  have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
  have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
  have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
  have hσ₁ := carrierFace_mem hx₁R
  have hσ₂ := carrierFace_mem hx₂R
  have hx₁o := mem_openSimplex_carrierFace hx₁R
  have hx₂o := mem_openSimplex_carrierFace hx₂R
  have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
  have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
  have hc₁ : (carrierFace R x₁).card ≤ 2 :=
    (Finset.card_le_card (carrierFace_subset hx₁R hσ hx₁σ)).trans hσ2
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2.2, ← (hgR x₂ hRx₂).2.2, hgx₁, hgx₂]
  have hcases := faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂
    hx₁o hx₂o hne hpeq
  have hx₁h := openSimplex_subset_convexHull _ hx₁o
  have hx₂h := openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ carrierFace R x₁, 0 < weights (carrierFace R x₁) x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ carrierFace R x₂, 0 < weights (carrierFace R x₂) x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hvert : ∀ v ∈ carrierFace R x₁, v ∈ R.vertices := fun v hv =>
    R.down_closed hσ₁ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hℓz : ℓ (simplicialMap R φ x₁) =
      ∑ v ∈ carrierFace R x₁, weights (carrierFace R x₁) x₁ v * ℓ (φ v) := by
    rw [hp₁, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hzy : simplicialMap R φ x₁ = ec y := by
    rw [← (hgR x₁ hRx₁).2.2, hgx₁]
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).2.1
  have hyE : y ∈ Eb := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hnotB : ¬carrierFace R x₁ ⊆ Bv := fun hB => hyB ((hBdchart y hysrc).mpr (by
    rw [← hzy, hℓz]
    exact Finset.sum_eq_zero fun u hu => by rw [((hℓv u (hvert u hu)).1 (hB hu)), mul_zero]))
  have hpos : 0 < ℓ (simplicialMap R φ x₁) := by
    rw [hℓz]
    obtain ⟨v, hvσ, hvB⟩ := Finset.not_subset.mp hnotB
    refine Finset.sum_pos' (fun u hu => mul_nonneg (hw₁p u hu).le ?_)
      ⟨v, hvσ, mul_pos (hw₁p v hvσ) ((hℓv v (hvert v hvσ)).2 hvB)⟩
    by_cases huB : u ∈ Bv
    · exact ((hℓv u (hvert u hu)).1 huB).ge
    · exact ((hℓv u (hvert u hu)).2 huB).le
  rcases hcases with ⟨h3₁, -, -⟩ | ⟨h2₁, h3₂, hd⟩ | ⟨h3₁, -, -⟩ | ⟨-, -, -, hB⟩
  · omega
  · obtain ⟨j, hj⟩ := hPw y hyE w hw hyw
    have hzP : simplicialMap R φ x₁ ∈ P j := by
      rw [hzy]
      exact hj y hyw
    by_cases hkerle : (LinearMap.ker ℓ).toAffineSubspace ≤ P j
    · have heq := eq_of_le_of_finrank_direction_le hkerle
        ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩
        (by rw [Submodule.toAffineSubspace_direction, hker]; exact hP j)
      rw [← heq] at hzP
      exact hpos.ne' (LinearMap.mem_ker.mp (Submodule.mem_toAffineSubspace.mp hzP))
    · have hz₂ : ∑ v ∈ carrierFace R x₂, weights (carrierFace R x₂) x₂ v • φ v ∈ P j := by
        rw [← hp₂, ← hpeq]
        exact hzP
      exact hfold _ (hsubVf _ hσ₂ hfr₂) _ (hsubVf _ hσ₁ hfr₁) h3₂ (htri _ hσ₂ h3₂) h2₁ hnotB
        hd.symm j hkerle _ _ hw₂p (sum_weights hx₂h) hw₁p (sum_weights hx₁h)
        (by rw [← hp₁, ← hp₂, hpeq]) hz₂
  · omega
  · exact hnotB (Finset.subset_union_left.trans hB)

open Classical in
theorem exists_wallSystemCells_of_generic_crossing (D : SingularTwoCell M) {BdM C : Set M}
    {ι : Type} (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hker : Module.finrank ℝ (LinearMap.ker (ℓf i₀)) = 2)
    {Rc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc) (hRdom : Rc.space ⊆ D.domain)
    {Bv Vf : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv)
    (hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓf i₀ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓf i₀ (φ v)))
    (hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf)
    (hgR : ∀ x ∈ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x ∈ Eb i₀ ∧
      regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source ∧
        ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = simplicialMap R φ x)
    {ιP : Type*} (P : ιP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
    (hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2)
    (hPw : ∀ y ∈ Eb i₀, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ecf i₀ x ∈ P j)
    (hplane : ∀ u ∈ Vf, ∀ j, (u ∈ Bv → ¬(LinearMap.ker (ℓf i₀)).toAffineSubspace ≤ P j) →
      φ u ∉ P j)
    (hcross : ∀ α ⊆ Vf, ∀ β ⊆ Vf, α.card = 3 → β.card = 3 → ¬α ⊆ Bv → ¬β ⊆ Bv →
      Disjoint α β → ∀ j, ¬(LinearMap.ker (ℓf i₀)).toAffineSubspace ≤ P j →
        ∀ w w' : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ u ∈ α, 0 < w u) → ∑ u ∈ α, w u = 1 →
          (∀ u ∈ β, 0 < w' u) → ∑ u ∈ β, w' u = 1 →
          ∑ u ∈ α, w u • φ u = ∑ u ∈ β, w' u • φ u → ∑ u ∈ α, w u • φ u ∈ P j →
            ¬affineSpan ℝ (φ '' ↑α) ⊓ affineSpan ℝ (φ '' ↑β) ≤ P j)
    (hskelgen : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ) :
    ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
          ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
            y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
            ∀ U ∈ 𝓝 y,
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cm).Nonempty ∧
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cp).Nonempty := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ : ℓ ≠ 0 := hsys.normalNe i₀
  intro y hyd hint w hw hyw
  obtain ⟨⟨hyB, hfr⟩, hint3⟩ := hint
  have hyskel := hskelgen y hyd hfr
  obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ := hyd
  obtain ⟨σ₁, hσ₁, h3₁, hx₁i⟩ := hint3 x₁ ⟨hx₁S, hgx₁⟩
  obtain ⟨σ₂, hσ₂, h3₂, hx₂i⟩ := hint3 x₂ ⟨hx₂S, hgx₂⟩
  have hint₁ : interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) =
      openSimplex σ₁ :=
    interior_convexHull_eq_openSimplex (R.indep hσ₁) (by rw [h3₁, finrank_euclideanSpace_fin])
  have hint₂ : interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) =
      openSimplex σ₂ :=
    interior_convexHull_eq_openSimplex (R.indep hσ₂) (by rw [h3₂, finrank_euclideanSpace_fin])
  have hx₁o : x₁ ∈ openSimplex σ₁ := hint₁ ▸ hx₁i
  have hx₂o : x₂ ∈ openSimplex σ₂ := hint₂ ▸ hx₂i
  have hRx₁ : x₁ ∈ Rc.space :=
    hsub.space_eq ▸ R.convexHull_subset_space hσ₁ (interior_subset hx₁i)
  have hRx₂ : x₂ ∈ Rc.space :=
    hsub.space_eq ▸ R.convexHull_subset_space hσ₂ (interior_subset hx₂i)
  have hfr₁ := (hfr x₁ ⟨hx₁S, hgx₁⟩).2 σ₁ hσ₁ (interior_subset hx₁i)
  have hfr₂ := (hfr x₂ ⟨hx₂S, hgx₂⟩).2 σ₂ hσ₂ (interior_subset hx₂i)
  have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
    rw [← (hgR x₁ hRx₁).2.2, ← (hgR x₂ hRx₂).2.2, hgx₁, hgx₂]
  have hint12 : (σ₁ ∩ σ₂).card ≤ 1 := by
    rcases faces_cases_of_simplicialMap_eq_of_guard hℓ hguard htri hσ₁ hσ₂ hfr₁ hfr₂ hx₁o
      hx₂o hne hpeq with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · omega
    · omega
    · omega
  have hσne : σ₁ ≠ σ₂ := fun h => by
    rw [h, Finset.inter_self] at hint12
    omega
  have hx₁h := openSimplex_subset_convexHull _ hx₁o
  have hx₂h := openSimplex_subset_convexHull _ hx₂o
  have hw₁p : ∀ v ∈ σ₁, 0 < weights σ₁ x₁ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₁) subset_rfl hx₁h).mp hx₁o v hv).mpr hv
  have hw₂p : ∀ v ∈ σ₂, 0 < weights σ₂ x₂ v := fun v hv =>
    ((mem_openSimplex_iff_weights_pos (R.indep hσ₂) subset_rfl hx₂h).mp hx₂o v hv).mpr hv
  have hp₁ := simplicialMap_eq_of_mem R φ hσ₁ hx₁h
  have hp₂ := simplicialMap_eq_of_mem R φ hσ₂ hx₂h
  have hσ₁V := hsubVf _ hσ₁ hfr₁
  have hσ₂V := hsubVf _ hσ₂ hfr₂
  have hzy : simplicialMap R φ x₁ = ec y := by
    rw [← (hgR x₁ hRx₁).2.2, hgx₁]
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).2.1
  have hyE : y ∈ Eb i₀ := hgx₁ ▸ (hgR x₁ hRx₁).1
  obtain ⟨cm, hcm, cp, hcp, hcmp, hwm, hwp, ν, U', hU'o, hyU', -, -, -, -, -, hνw, -, -, hνm,
    hνp⟩ := hsys.exists_wallChart_sides i₀ hw hyw hyskel hyE
  refine ⟨cm, hcm, cp, hcp, hcmp, convexHull_mono (Finset.coe_subset.mpr hwm) hyw,
    convexHull_mono (Finset.coe_subset.mpr hwp) hyw, ?_⟩
  obtain ⟨j, hPcell⟩ := hPw y hyE w hw hyw
  have hvert : ∀ v ∈ σ₁, v ∈ R.vertices := fun v hv =>
    R.down_closed hσ₁ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  set z := simplicialMap R φ x₁ with hzdef
  have hzP : z ∈ P j := by
    rw [hzy]
    exact hPcell y hyw
  have hℓz : 0 < ℓ z := by
    rw [hp₁, map_sum]
    simp only [map_smul, smul_eq_mul]
    obtain ⟨v, hvσ, hvB⟩ := Finset.not_subset.mp (htri σ₁ hσ₁ h3₁)
    refine Finset.sum_pos' (fun u hu => mul_nonneg (hw₁p u hu).le ?_)
      ⟨v, hvσ, mul_pos (hw₁p v hvσ) ((hℓv v (hvert v hvσ)).2 hvB)⟩
    by_cases huB : u ∈ Bv
    · exact ((hℓv u (hvert u hu)).1 huB).ge
    · exact ((hℓv u (hvert u hu)).2 huB).le
  have hkerle : ¬(LinearMap.ker ℓ).toAffineSubspace ≤ P j := fun hle => by
    have heq := eq_of_le_of_finrank_direction_le hle
      ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩
      (by rw [Submodule.toAffineSubspace_direction, hker]; exact hP j)
    have hz0 : z ∈ (LinearMap.ker ℓ).toAffineSubspace := by
      rw [heq]
      exact hzP
    exact hℓz.ne' (LinearMap.mem_ker.mp (Submodule.mem_toAffineSubspace.mp hz0))
  have hnotle : ¬affineSpan ℝ (φ '' ↑σ₁) ⊓ affineSpan ℝ (φ '' ↑σ₂) ≤ P j := by
    by_cases hd : Disjoint σ₁ σ₂
    · exact hcross _ hσ₁V _ hσ₂V h3₁ h3₂ (htri σ₁ hσ₁ h3₁) (htri σ₂ hσ₂ h3₂) hd j hkerle _ _
        hw₁p (sum_weights hx₁h) hw₂p (sum_weights hx₂h) (by rw [← hp₁, ← hp₂, hpeq])
        (by rw [← hp₁]; exact hzP)
    · obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hd
      intro hle
      exact hplane v (hσ₁V hv₁) j (fun _ => hkerle) (hle ((AffineSubspace.mem_inf_iff _ _ _).mpr
        ⟨subset_affineSpan ℝ _ (mem_image_of_mem φ hv₁),
          subset_affineSpan ℝ _ (mem_image_of_mem φ hv₂)⟩))
  obtain ⟨q, hqL, hqnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  obtain ⟨hq₁, hq₂⟩ := (AffineSubspace.mem_inf_iff _ _ _).mp hqL
  set d := q - z with hd
  have hdir : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      σ.card = 3 → EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set _)) →
      ∀ q' ∈ affineSpan ℝ (φ '' ↑σ), ∀ z' ∈ affineSpan ℝ (φ '' ↑σ),
        ∃ e : EuclideanSpace ℝ (Fin 2), A.linear e = q' - z' := by
    intro σ A hσ h3 hA q' hq' z' hz'
    have himg : φ '' ↑σ = A '' ↑σ := image_congr fun v hv => by
      rw [← hA (subset_convexHull ℝ _ hv), simplicialMap_vertex R φ
        (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))]
    have hrange : Set.range ((↑) : σ → EuclideanSpace ℝ (Fin 2)) =
        (σ : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext
      simp
    have htop : affineSpan ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
      rw [← hrange]
      exact (R.indep hσ).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Fintype.card_coe, h3, finrank_euclideanSpace_fin])
    have hmem : q' -ᵥ z' ∈ (affineSpan ℝ (φ '' ↑σ)).direction :=
      AffineSubspace.vsub_mem_direction hq' hz'
    rw [himg, ← AffineSubspace.map_span, htop, AffineSubspace.map_direction,
      AffineSubspace.direction_top] at hmem
    obtain ⟨e, -, he⟩ := Submodule.mem_map.mp hmem
    exact ⟨e, he⟩
  obtain ⟨A₁, hA₁⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₁
  obtain ⟨A₂, hA₂⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₂
  have hz₁ : z ∈ affineSpan ℝ (φ '' ↑σ₁) := by
    rw [hp₁]
    exact sum_smul_mem_affineSpan_image (sum_weights hx₁h) φ
  have hz₂ : z ∈ affineSpan ℝ (φ '' ↑σ₂) := by
    rw [hpeq, hp₂]
    exact sum_smul_mem_affineSpan_image (sum_weights hx₂h) φ
  obtain ⟨e₁, he₁⟩ := hdir hσ₁ h3₁ hA₁ q hq₁ z hz₁
  obtain ⟨e₂, he₂⟩ := hdir hσ₂ h3₂ hA₂ q hq₂ z hz₂
  have hAx : ∀ {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
      {x e : EuclideanSpace ℝ (Fin 2)}, A x = z → A.linear e = d → ∀ t : ℝ,
        A (x + t • e) = z + t • d := by
    intro A x e hx he t
    rw [add_comm x, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, map_smul, he, hx,
      add_comm]
  have hA₁x : A₁ x₁ = z := (hA₁ (interior_subset hx₁i)).symm
  have hA₂x : A₂ x₂ = z := by
    rw [← hA₂ (interior_subset hx₂i), hpeq]
  have hzt : z ∈ ec.target := by
    rw [hzy]
    exact ec.map_source hysrc
  have hy0 : ec.symm z = y := by
    rw [hzy, ec.left_inv hysrc]
  have hev : ∀ Uy ∈ 𝓝 y, ∀ᶠ t in 𝓝 (0 : ℝ),
      x₁ + t • e₁ ∈ interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      x₂ + t • e₂ ∈ interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      z + t • d ∈ ec.target ∧ ec.symm (z + t • d) ∈ Uy ∩ U' := by
    intro Uy hUy
    have hc₁ : Continuous fun t : ℝ => x₁ + t • e₁ := by fun_prop
    have hc₂ : Continuous fun t : ℝ => x₂ + t • e₂ := by fun_prop
    have hcz : Continuous fun t : ℝ => z + t • d := by fun_prop
    have hsymm : ContinuousAt (fun t : ℝ => ec.symm (z + t • d)) 0 :=
      (ec.continuousAt_symm hzt).comp_of_eq hcz.continuousAt (by simp)
    refine (hc₁.continuousAt.eventually_mem ?_).and ((hc₂.continuousAt.eventually_mem ?_).and
      ((hcz.continuousAt.eventually_mem ?_).and (hsymm.eventually_mem ?_)))
    · simpa using isOpen_interior.mem_nhds hx₁i
    · simpa using isOpen_interior.mem_nhds hx₂i
    · simpa using ec.open_target.mem_nhds hzt
    · show Uy ∩ U' ∈ 𝓝 (ec.symm (z + (0 : ℝ) • d))
      rw [zero_smul, add_zero, hy0]
      exact Filter.inter_mem hUy (hU'o.mem_nhds hyU')
  have hdp : ∀ t : ℝ,
      x₁ + t • e₁ ∈ interior (convexHull ℝ (σ₁ : Set (EuclideanSpace ℝ (Fin 2)))) →
      x₂ + t • e₂ ∈ interior (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ec.symm (z + t • d) ∈ doublePointSet (regionGluedMap D ec R φ Rc) D.domain := by
    intro t h₁ h₂
    have hR₁ : x₁ + t • e₁ ∈ Rc.space :=
      hsub.space_eq ▸ R.convexHull_subset_space hσ₁ (interior_subset h₁)
    have hR₂ : x₂ + t • e₂ ∈ Rc.space :=
      hsub.space_eq ▸ R.convexHull_subset_space hσ₂ (interior_subset h₂)
    have hg₁ : regionGluedMap D ec R φ Rc (x₁ + t • e₁) = ec.symm (z + t • d) := by
      rw [regionGluedMap_of_mem D ec R φ hR₁, hA₁ (interior_subset h₁), hAx hA₁x he₁ t]
    have hg₂ : regionGluedMap D ec R φ Rc (x₂ + t • e₂) = ec.symm (z + t • d) := by
      rw [regionGluedMap_of_mem D ec R φ hR₂, hA₂ (interior_subset h₂), hAx hA₂x he₂ t]
    refine ⟨x₁ + t • e₁, hRdom hR₁, x₂ + t • e₂, hRdom hR₂, fun heq => hσne ?_, hg₁, hg₂⟩
    have ho₁ : x₁ + t • e₁ ∈ openSimplex σ₁ := hint₁ ▸ h₁
    have ho₂ : x₁ + t • e₁ ∈ openSimplex σ₂ := by
      rw [heq, ← hint₂]
      exact h₂
    exact Finset.Subset.antisymm
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hσ₂ ho₁
        (openSimplex_subset_convexHull σ₂ ho₂))
      (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hσ₁ ho₂
        (openSimplex_subset_convexHull σ₁ ho₁))
  have hνz : ν z = 0 := by
    rw [hzy]
    exact (hνw y hyU').mp hyw
  have hνt : ∀ t : ℝ, ν (z + t • d) = t * ν.linear d := fun t => by
    rw [add_comm, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, hνz, add_zero, map_smul,
      smul_eq_mul]
  have hνd : ν.linear d ≠ 0 := by
    intro h0
    obtain ⟨t, ⟨-, -, h₃, h₄⟩, ht⟩ := (((hev U' (hU'o.mem_nhds hyU')).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    have hν0 : ν (ec (ec.symm (z + t • d))) = 0 := by
      rw [ec.right_inv h₃, hνt, h0, mul_zero]
    have hyw' : ec.symm (z + t • d) ∈ wallSystemCell ρ w := (hνw _ h₄.2).mpr hν0
    have hmemP : z + t • d ∈ P j := by
      have h := hPcell _ hyw'
      rwa [ec.right_inv h₃] at h
    have hdP : d ∈ (P j).direction := by
      have hv := AffineSubspace.vsub_mem_direction hmemP hzP
      rw [vsub_eq_sub, add_sub_cancel_left] at hv
      have h := (P j).direction.smul_mem t⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] at h
    apply hqnot
    have h := AffineSubspace.vadd_mem_of_mem_direction hdP hzP
    rwa [vadd_eq_add, hd, sub_add_cancel] at h
  intro Uy hUy
  obtain ⟨t₁, ⟨h₁, h₂, h₃, h₄⟩, ht₁⟩ := (((hev Uy hUy).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  obtain ⟨t₂, ⟨k₁, k₂, k₃, k₄⟩, ht₂⟩ := (((hev Uy hUy).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio (0 : ℝ)) (a := 0))).exists
  have hν₁ : ν (ec (ec.symm (z + t₁ • d))) = t₁ * ν.linear d := by
    rw [ec.right_inv h₃, hνt]
  have hν₂ : ν (ec (ec.symm (z + t₂ • d))) = t₂ * ν.linear d := by
    rw [ec.right_inv k₃, hνt]
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : t₂ < 0 := ht₂
  rcases lt_or_gt_of_ne hνd with hneg | hpos
  · exact ⟨⟨_, ⟨hdp t₁ h₁ h₂, h₄.1⟩, hνm _ h₄.2 (by
        rw [hν₁]
        exact mul_neg_of_pos_of_neg ht₁' hneg)⟩,
      ⟨_, ⟨hdp t₂ k₁ k₂, k₄.1⟩, hνp _ k₄.2 (by
        rw [hν₂]
        exact mul_pos_of_neg_of_neg ht₂' hneg)⟩⟩
  · exact ⟨⟨_, ⟨hdp t₂ k₁ k₂, k₄.1⟩, hνm _ k₄.2 (by
        rw [hν₂]
        exact mul_neg_of_neg_of_pos ht₂' hpos)⟩,
      ⟨_, ⟨hdp t₁ h₁ h₂, h₄.1⟩, hνp _ h₄.2 (by
        rw [hν₁]
        exact mul_pos ht₁' hpos)⟩⟩

open Classical in
theorem exists_wallGenericVertexMap (D : SingularTwoCell M) {BdM C V : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hVec : V ⊆ (ecf i₀).source)
    (hVE : closure V ⊆ interior (Eb i₀))
    (Rc Lc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hLR : Lc.faces ⊆ Rc.faces) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ecf i₀ (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D (ecf i₀) (ℓf i₀) Lc Ac R Bv φ τ ∧
        (∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
          (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
            (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
            AffineIndependent ℝ
              (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
            AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
            y ∉ wallSystemSkeleton Q ρ) ∧
        (∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          IsFreeDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
            ∀ σ ∈ R.faces, σ.card ≤ 2 →
              y ∈ regionGluedMap D (ecf i₀) R φ Rc ''
                  (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
                ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w) ∧
        ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
          IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
            ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
              ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
                y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
                ∀ U ∈ 𝓝 y,
                  (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                    wallSystemCellInt ρ cm).Nonempty ∧
                  (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                    wallSystemCellInt ρ cp).Nonempty := by
  let _ := hLR
  let _ := hAR
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ : ℓ ≠ 0 := hsys.normalNe i₀
  have hker2 : Module.finrank ℝ (LinearMap.ker ℓ) = 2 := by
    have hrange : LinearMap.range ℓ = ⊤ := by
      obtain ⟨q, hq⟩ : ∃ q, ℓ q ≠ 0 := by
        by_contra h
        push Not at h
        exact hℓ (LinearMap.ext h)
      refine eq_top_iff.mpr fun r _ => ⟨(r / ℓ q) • q, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hq]
    have h := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  have hvfin : R.vertices.Finite := Set.Finite.preimage Finset.singleton_injective.injOn hRsfin
  have hvert : ∀ σ ∈ R.faces, ∀ v ∈ σ, v ∈ R.vertices := fun σ hσ v hv =>
    R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  obtain ⟨Bv, hBvR, hBvL, -, -, hB0, hBpos⟩ := exists_admissibleVertexMap_of_adaptedChart D
    hproper hmapC ec ℓ hVec (hsys.chartC i₀) (hsys.chartBd i₀) Rc Lc Ac R hRsfin hsub hRdom hRV
    hLspace one_pos
  obtain ⟨U, hU⟩ : ∃ U : Finset (EuclideanSpace ℝ (Fin 2)), U = hvfin.toFinset := ⟨_, rfl⟩
  have hmemU : ∀ v, v ∈ U ↔ v ∈ R.vertices := fun v => by
    rw [hU]
    exact hvfin.mem_toFinset
  obtain ⟨Vf, hVfdef⟩ : ∃ Vf : Finset (EuclideanSpace ℝ (Fin 2)),
      Vf = U.filter fun v => v ∉ Ac.space := ⟨_, rfl⟩
  have hVf : ∀ u, u ∈ Vf ↔ u ∈ U ∧ u ∉ Ac.space := fun u => by
    rw [hVfdef, Finset.mem_filter]
  have hφ₀ : ∀ u ∈ U, (ℓ (ec (D u)) = 0 ↔ u ∈ Bv) ∧ 0 ≤ ℓ (ec (D u)) := by
    intro u hu
    have huR := (hmemU u).mp hu
    by_cases huB : u ∈ Bv
    · exact ⟨⟨fun _ => huB, fun _ => hB0 u huR huB⟩, (hB0 u huR huB).ge⟩
    · exact ⟨⟨fun h => absurd h (hBpos u huR huB).ne', fun h => absurd h huB⟩,
        (hBpos u huR huB).le⟩
  have hAc : ∀ c : Finset Ea, ∃ A : Ea →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3), c ∈ Q.faces →
      wallSystemCell ρ c ⊆ Eb' i₀ → ∀ x ∈ wallSystemCell ρ c, ec x = A (ρ x) := by
    intro c
    by_cases h : c ∈ Q.faces ∧ wallSystemCell ρ c ⊆ Eb' i₀
    · obtain ⟨A, hA⟩ := hsys.chartAffine i₀ c h.1 h.2
      exact ⟨A, fun _ _ => hA⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Af hAf using hAc
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨SS, hSS⟩ : ∃ SS : Set (Finset Ea × Ea × Ea),
      SS = {q | q.1 ∈ Q.faces ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1} := ⟨_, rfl⟩
  have hSSfin : SS.Finite := by
    rw [hSS]
    refine (hsys.finiteFaces.prod ((hsys.finiteFaces.biUnion fun c _ => c.finite_toSet).prod
      (hsys.finiteFaces.biUnion fun c _ => c.finite_toSet))).subset fun q hq => ?_
    exact ⟨hq.1, mem_biUnion hq.1 hq.2.1, mem_biUnion hq.1 hq.2.2⟩
  have : Finite SS := hSSfin.to_subtype
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3), dv = fun a b => if b = a then e₀ else b - a := ⟨_, rfl⟩
  have hdvne : ∀ a b, dv a b ≠ 0 := by
    intro a b
    rw [hdv]
    dsimp only
    split_ifs with h
    · exact he₀
    · exact sub_ne_zero.mpr h
  have hdvmem : ∀ a b, b -ᵥ a ∈ ℝ ∙ dv a b := by
    intro a b
    rw [hdv]
    dsimp only
    split_ifs with h
    · rw [h, vsub_self]
      exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  obtain ⟨S, hSdef⟩ : ∃ S : SS → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      S = fun q => AffineSubspace.mk' (Af q.1.1 q.1.2.1)
        (ℝ ∙ dv (Af q.1.1 q.1.2.1) (Af q.1.1 q.1.2.2)) := ⟨_, rfl⟩
  have hS : ∀ j, Module.finrank ℝ (S j).direction = 1 := fun j => by
    rw [hSdef]
    dsimp only
    rw [AffineSubspace.direction_mk']
    exact finrank_span_singleton (hdvne _ _)
  obtain ⟨SP, hSP⟩ : ∃ SP : Set (Finset Ea × Finset Ea),
      SP = {q | q.1 ∈ Q.faces ∧ q.2 ∈ Q.faces ∧ q.2 ⊆ q.1 ∧ q.2.card = 3} := ⟨_, rfl⟩
  have hSPfin : SP.Finite := by
    rw [hSP]
    exact (hsys.finiteFaces.prod hsys.finiteFaces).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have : Finite SP := hSPfin.to_subtype
  obtain ⟨P, hPdef⟩ : ∃ P : SP → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      P = fun q => affineSpan ℝ (Af q.1.1 '' ↑q.1.2) := ⟨_, rfl⟩
  have hmemSP : ∀ q, q ∈ SP → q.2.card = 3 := fun q hq => by
    rw [hSP] at hq
    exact hq.2.2.2
  have hP : ∀ j, Module.finrank ℝ (P j).direction ≤ 2 := fun j => by
    have h := finrank_direction_affineSpan_image_le_card_sub_one j.1.2 (Af j.1.1)
    have h3 : j.1.2.card = 3 := hmemSP j.1 j.2
    rw [hPdef]
    dsimp only
    omega
  have hRcomp : IsCompact Rc.space := by
    rw [← hsub.space_eq]
    exact hRsfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKc : IsCompact ((fun x => ec (D x)) '' Rc.space) :=
    hRcomp.image_of_continuousOn (ec.continuousOn.comp (D.continuousOn.mono hRdom)
      fun x hx => hVec (hRV hx))
  have hOopen : IsOpen (ec '' (interior (Eb i₀) ∩ ec.source)) :=
    ec.isOpen_image_of_subset_source (isOpen_interior.inter ec.open_source) inter_subset_right
  have hKO : (fun x => ec (D x)) '' Rc.space ⊆ ec '' (interior (Eb i₀) ∩ ec.source) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨D x, ⟨hVE (subset_closure (hRV hx)), hVec (hRV hx)⟩, rfl⟩
  obtain ⟨δ, hδ, hδO⟩ := hKc.exists_cthickening_subset_open hOopen hKO
  obtain ⟨φ, hfix, hclose, hlay, hguard, hplane, hskel, hfold, hcross⟩ :=
    exists_small_vertexMap_generic_lines_planes_in_halfSpace U Vf Bv Ac.space hVf ℓ hℓ
      (fun v => ec (D v)) hφ₀ S hS P hP (lt_min hτ hδ)
  have hℓv : ∀ v ∈ R.vertices, (v ∈ Bv → ℓ (φ v) = 0) ∧ (v ∉ Bv → 0 < ℓ (φ v)) := by
    intro v hv
    by_cases hvV : v ∈ Vf
    · exact hlay v hvV
    · rw [hfix hvV]
      exact ⟨hB0 v hv, hBpos v hv⟩
  have hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ :=
    ⟨hBvR, hBvL, fun v _ => lt_of_lt_of_le (hclose v) (min_le_left _ _),
      fun v _ hvA => hfix fun h => ((hVf v).mp h).2 hvA, fun v hv hvB => (hℓv v hv).1 hvB,
      fun v hv hvB => (hℓv v hv).2 hvB⟩
  have hguardleaf : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))) := by
    intro s hs h4 h3 hind
    exact hguard s (fun v hv => (hmemU v).mpr (hs hv)) h4 (by rw [hker2] at h3; exact h3) hind
  have htri : ∀ σ ∈ R.faces, σ.card = 3 → ¬σ ⊆ Bv := fun σ hσ h3 => by
    obtain ⟨A, hA⟩ := hlinear σ hσ
    exact not_subset_boundary_of_card_eq_three_of_eqOn_affineMap D ec ℓ hproper hVec
      (hsys.chartBd i₀) hsub hRdom hRV hB0 hσ h3 hA
  have hp₀ : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := by
    intro x hx
    have hxR : x ∈ R.space := by
      rw [hsub.space_eq]
      exact hx
    obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxR
    obtain ⟨A, hA⟩ := hlinear s hs
    exact simplicialMap_eq_of_eqOn_affineMap R _ hs hA hxs
  have hgR : ∀ x ∈ Rc.space, regionGluedMap D ec R φ Rc x ∈ Eb i₀ ∧
      regionGluedMap D ec R φ Rc x ∈ ec.source ∧
        ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x := by
    intro x hx
    have hxR : x ∈ R.space := by
      rw [hsub.space_eq]
      exact hx
    have hd := dist_simplicialMap_lt_of_dist_vertices_lt R (φ := φ) (ψ := fun v => ec (D v))
      (fun v _ => lt_of_lt_of_le (hclose v) (min_le_right _ _)) hxR
    rw [hp₀ x hx] at hd
    obtain ⟨q, ⟨hqE, hqs⟩, hq⟩ := hδO (mem_cthickening_of_dist_le _ (ec (D x)) δ _
      ⟨x, hx, rfl⟩ hd.le)
    rw [regionGluedMap_of_mem D ec R φ hx, ← hq, ec.left_inv hqs]
    exact ⟨interior_subset hqE, hqs, rfl⟩
  have hsubVf : ∀ σ ∈ R.faces, (∀ v ∈ σ, v ∉ Ac.space) → σ ⊆ Vf := fun σ hσ hfr v hv =>
    (hVf v).mpr ⟨(hmemU v).mpr (hvert σ hσ v hv), hfr v hv⟩
  have hSk : ∀ y ∈ Eb i₀, y ∈ wallSystemSkeleton Q ρ → ∃ j, ec y ∈ S j := by
    intro y hyE hyskel
    unfold wallSystemSkeleton at hyskel
    obtain ⟨e, ⟨he, he2⟩, hye⟩ := mem_iUnion₂.mp hyskel
    obtain ⟨c, hc, hec⟩ := hsys.memCell e he
    have hyc : y ∈ wallSystemCell ρ c := convexHull_mono (Finset.coe_subset.mpr hec) hye
    have hcE : wallSystemCell ρ c ⊆ Eb' i₀ := hsys.starLayer i₀ c hc ⟨y, hyc, hyE⟩
    have hecy : ec y = Af c (ρ y) := hAf c hc.1 hcE y hyc
    have hene : e.Nonempty := Q.nonempty_of_mem_faces he
    obtain ⟨e0, e1, he0, he1, hesub⟩ : ∃ e0 e1, e0 ∈ e ∧ e1 ∈ e ∧ e ⊆ {e0, e1} := by
      obtain ⟨a, ha⟩ := hene
      by_cases hsub1 : e ⊆ {a}
      · exact ⟨a, a, ha, ha, fun v hv => Finset.mem_insert_of_mem (hsub1 hv)⟩
      · obtain ⟨b, hb, hba⟩ := Finset.not_subset.mp hsub1
        have hab : b ≠ a := fun h => hba (by rw [h]; exact Finset.mem_singleton_self a)
        refine ⟨a, b, ha, hb, fun u hu => ?_⟩
        by_contra hu'
        have hsub3 : ({a, b, u} : Finset Ea) ⊆ e := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hu
        have hcard : ({a, b, u} : Finset Ea).card = 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'
          rw [Finset.card_insert_of_notMem (by simp [hab.symm, Ne.symm hu'.1]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hu'.2]), Finset.card_singleton]
        have := Finset.card_le_card hsub3
        omega
    have hq : ((c, e0, e1) : Finset Ea × Ea × Ea) ∈ SS := by
      rw [hSS]
      exact ⟨hc.1, hec he0, hec he1⟩
    refine ⟨⟨_, hq⟩, ?_⟩
    rw [hecy, hSdef]
    dsimp only
    have hρ : ρ y ∈ convexHull ℝ ({e0, e1} : Set Ea) := by
      refine convexHull_mono ?_ hye
      rw [← Finset.coe_pair]
      exact Finset.coe_subset.mpr hesub
    have himg := mem_image_of_mem (Af c) hρ
    rw [AffineMap.image_convexHull, image_pair] at himg
    refine convexHull_min ?_ (AffineSubspace.convex _) himg
    rintro _ (rfl | rfl)
    · exact AffineSubspace.self_mem_mk' _ _
    · exact AffineSubspace.mem_mk'.mpr (hdvmem _ _)
  have hPw : ∀ y ∈ Eb i₀, ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
      ∃ j, ∀ x ∈ wallSystemCell ρ w, ec x ∈ P j := by
    intro y hyE w hw hyw
    obtain ⟨c, hc, hwc⟩ := hsys.memCell w hw.1
    have hyc : y ∈ wallSystemCell ρ c := convexHull_mono (Finset.coe_subset.mpr hwc) hyw
    have hcE : wallSystemCell ρ c ⊆ Eb' i₀ := hsys.starLayer i₀ c hc ⟨y, hyc, hyE⟩
    have hq : ((c, w) : Finset Ea × Finset Ea) ∈ SP := by
      rw [hSP]
      exact ⟨hc.1, hw.1, hwc, hw.2⟩
    refine ⟨⟨_, hq⟩, fun x hx => ?_⟩
    rw [hAf c hc.1 hcE x (convexHull_mono (Finset.coe_subset.mpr hwc) hx), hPdef]
    dsimp only
    refine convexHull_subset_affineSpan _ ?_
    rw [← AffineMap.image_convexHull]
    exact mem_image_of_mem _ hx
  have hskelgen := notMem_wallSystemSkeleton_of_generic D ec ℓ hℓ hsub hguardleaf htri hsubVf
    (fun x hx => ⟨(hgR x hx).1, (hgR x hx).2.2⟩) S hSk hskel
  exact ⟨Bv, φ, hadm, hguardleaf, hskelgen,
    notMem_wallSystemCell_of_generic_edge D ec ℓ hℓ hker2 (hsys.chartBd i₀) hsub hRdom
      hguardleaf htri hℓv hsubVf hgR P hP hPw hfold,
    exists_wallSystemCells_of_generic_crossing D ecf ℓf Eb Eb' i₀ hsys hker2 hsub hRdom
      hguardleaf htri hℓv hsubVf hgR P hP hPw hplane hcross hskelgen⟩

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/WallGenericVertexMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/EdgeCrossingBlock.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem exists_wallProductBlock_of_edge_crossing {BdM C : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hgc : ContinuousOn g S)
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hgR : ∀ z ∈ Rc.space, g z ∈ (ecf i₀).source ∧ ecf i₀ (g z) = simplicialMap R φ z)
    {y : M} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) (hgx₁ : g x₁ = y)
    (hgx₂ : g x₂ = y) (hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂)
    (hRnb₁ : R.space ∈ 𝓝[S] x₁)
    (hfree₁ : ∀ σ ∈ R.faces, x₁ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (h2₁ : σ₁.card = 2) (h3₂ : σ₂.card = 3) (hdisj : Disjoint σ₁ σ₂)
    (hfr₂ : ∀ v ∈ σ₂, v ∉ Ac.space)
    (hx₁ : x₁ ∈ openSimplex σ₁) (hx₂ : x₂ ∈ openSimplex σ₂)
    (hyE : y ∈ interior (Eb i₀)) (hnowall : ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
      WallProductBlock g S (ecf i₀) (ℓf i₀) BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
        chartBlock (ecf i₀) A r tlo ⊆ Eb i₀ ∧ A (ecf i₀ y) = 0 ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓf i₀ q)) := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ0 : ℓ ≠ 0 := hsys.normalNe i₀
  have : Finite R.faces := hRsfin.to_subtype
  have hhull : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hσ z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hvert : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hint : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces → σ.card = 3 →
      interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = openSimplex σ :=
    fun hσ h3 => interior_convexHull_eq_openSimplex (R.indep hσ)
      (by rw [h3, finrank_euclideanSpace_fin])
  have hvσ : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ v ∈ σ, A v = φ v := by
    intro σ A hσ hA v hv
    rw [← hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hAform : ∀ (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x z : EuclideanSpace ℝ (Fin 2)), A z = A x + A.linear (z - x) := by
    intro A x z
    have h := A.linearMap_vsub z x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [h]
    abel
  have hinjA : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
      {x : EuclideanSpace ℝ (Fin 2)}, σ ∈ R.faces → σ.card = 3 → (∀ v ∈ σ, v ∉ Ac.space) →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      x ∈ openSimplex σ → Function.Injective A.linear := by
    intro σ A x hσ h3 hfr hA hx
    have hind : AffineIndependent ℝ (fun v : σ => φ (v : EuclideanSpace ℝ (Fin 2))) :=
      affineIndependent_of_wallGuard hℓ0 hguard (hvert hσ) (by omega)
        ((Finset.card_le_card Finset.inter_subset_left).trans h3.le) hfr
    have hind' : AffineIndependent ℝ
        (fun v : (σ ∪ σ : Finset _) => φ (v : EuclideanSpace ℝ (Fin 2))) := by
      rw [Finset.union_self]
      exact hind
    refine linear_injective_of_injOn_of_interior_nonempty
      (C := convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) ?_
      ⟨x, by rw [hint hσ h3]; exact hx⟩
    intro z hz z' hz' h
    exact eq_of_simplicialMap_eq_of_affineIndependent R φ hσ hσ hz hz' hind'
      (by rw [hA hz, hA hz', h])
  have hguard4 : ∀ {v : EuclideanSpace ℝ (Fin 2)} {τ : Finset (EuclideanSpace ℝ (Fin 2))},
      τ ∈ R.faces → τ.card = 3 → v ∉ τ → {v} ∈ R.faces → (∀ u ∈ insert v τ, u ∉ Ac.space) →
      ¬ (insert v τ ⊆ Bv) →
      AffineIndependent ℝ
        (fun u : (insert v τ : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
    intro v τ hτ h3 hvτ hv hfr hB
    obtain ⟨u, hu, huB⟩ := Finset.not_subset.mp hB
    refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ hfr
    · rw [Finset.coe_insert]
      exact insert_subset hv (hvert hτ)
    · rw [Finset.card_insert_of_notMem hvτ, h3]
    · have hlt : (insert v τ ∩ Bv).card < (insert v τ).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun h => huB ?_⟩)
        have hmem : u ∈ insert v τ ∩ Bv := by
          rw [h]
          exact hu
        exact (Finset.mem_inter.mp hmem).2
      rw [Finset.card_insert_of_notMem hvτ, h3] at hlt
      omega
  have hfarpt : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)},
      IsClosed H → x ∉ H → ∃ ε > 0, Disjoint H (ball x ε) := by
    intro H x hcl hxn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hxn
    exact ⟨ε, hε, Set.disjoint_left.mpr fun z hz hzb => hball hzb hz⟩
  have hclosed : ∀ σ : Finset (EuclideanSpace ℝ (Fin 2)),
      IsClosed (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨A₂, hA₂⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₂
  have hL₂ := hinjA hσ₂ h3₂ hfr₂ hA₂ hx₂
  have hx₁h := openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := openSimplex_subset_convexHull σ₂ hx₂
  have hRx₁ : x₁ ∈ Rc.space := hhull hσ₁ x₁ hx₁h
  have hRx₂ : x₂ ∈ Rc.space := hhull hσ₂ x₂ hx₂h
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hy'₂ : A₂ x₂ = ec y := by rw [← hA₂ hx₂h, ← (hgR x₂ hRx₂).2, hgx₂]
  have hec₂ : ∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₂.linear (z - x₂) := fun z hz => by
    rw [(hgR z (hhull hσ₂ z hz)).2, hA₂ hz, hAform A₂ x₂ z, hy'₂]
  have hx₂int : x₂ ∈ interior S :=
    interior_mono (fun z hz => hRS (hhull hσ₂ z hz)) (by rw [hint hσ₂ h3₂]; exact hx₂)
  have hℓy : ℓ (ec y) ≠ 0 := by
    intro h0
    rw [← hgx₂, (hgR x₂ hRx₂).2] at h0
    have hL := (hpzero x₂ hRx₂).mp h0
    rw [hLspace] at hL
    exact hL.2.2 hx₂int
  have hyB : y ∉ BdM := fun hyB => hℓy ((hsys.chartBd i₀ y hysrc).mp hyB)
  have hx₁int : x₁ ∈ interior S := by
    by_contra hni
    have hL : x₁ ∈ Lc.space := by
      rw [hLspace]
      exact ⟨hRx₁, subset_closure (hRS hRx₁), hni⟩
    have h0 := (hpzero x₁ hRx₁).mpr hL
    rw [← (hgR x₁ hRx₁).2, hgx₁] at h0
    exact hℓy h0
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2₁
  obtain ⟨cp, hcp, hτp⟩ := exists_insert_mem_faces_of_mem_closure_interior R hσ₁ h2₁ hx₁ hRnb₁
    (subset_closure hx₁int)
  obtain ⟨G, θ, -, -, hxθ, hG, hdec, hker, hGa, hGb, hGc⟩ :=
    exists_edgeSideCoordinates R hab hx₁ hcp hτp
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp G.toLinearMap
  have hf : ∀ ζ, f ζ = (G ζ).2 := fun _ => rfl
  have hfσ : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), f (v - x₁) = 0 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hGa
    · rw [Finset.mem_singleton.mp hv]
      exact hGb
  have hfhull : ∀ z ∈ convexHull ℝ ((({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))), f (z - x₁) = 0 := by
    have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | f (q - x₁) = 0} := by
      have h : {q : EuclideanSpace ℝ (Fin 2) | f (q - x₁) = 0} =
          (f.toAffineMap.comp ((AffineEquiv.vaddConst ℝ x₁).symm.toAffineMap)) ⁻¹' {0} := by
        ext q
        simp [vsub_eq_sub]
      rw [h]
      exact (convex_singleton (0 : ℝ)).affine_preimage _
    exact fun z hz => convexHull_min (fun v hv => hfσ v (Finset.mem_coe.mp hv)) hconv hz
  have hfcp : f (cp - x₁) = 1 := hGc
  obtain ⟨cm, hcm, hτm, hfcm⟩ : ∃ c', c' ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      insert c' ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces ∧ f (c' - x₁) < 0 := by
    obtain ⟨U₁, hU₁, hU₁R⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hRnb₁
    have hN := Filter.inter_mem (Filter.inter_mem (isOpen_interior.mem_nhds hx₁int) hU₁)
      (eventually_mem_space_iff_mem_coface R hσ₁ hx₁)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
    set n : EuclideanSpace ℝ (Fin 2) := cp - x₁ with hn
    set t : ℝ := ε / (2 * (‖n‖ + 1)) with ht
    have hden : 0 < 2 * (‖n‖ + 1) := by positivity
    have htpos : 0 < t := div_pos hε hden
    have hz₀ : x₁ - t • n ∈ ball x₁ ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      have h1 : t * ‖n‖ ≤ t * (‖n‖ + 1) := by nlinarith [norm_nonneg n]
      have h2 : t * (‖n‖ + 1) = ε / 2 := by
        rw [ht]
        field_simp
      linarith
    obtain ⟨⟨hzint, hzU⟩, hzev⟩ := hball hz₀
    have hzR : x₁ - t • n ∈ R.space := hU₁R ⟨hzU, interior_subset hzint⟩
    obtain ⟨u, hu, hσu, hzu⟩ := hzev.mp hzR
    have hfz : f (x₁ - t • n - x₁) = -t := by
      rw [sub_sub_cancel_left, map_neg, map_smul, hfcp, smul_eq_mul, mul_one]
    have hune : u ≠ {a, b} := by
      intro h
      rw [h] at hzu
      have := hfhull _ hzu
      rw [hfz] at this
      linarith
    obtain ⟨c', hc', hu'⟩ := exists_eq_insert_of_ssubset_of_card_eq_two R h2₁ hu hσu hune
    rw [hu'] at hzu hu
    obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hc' f hfσ hzu
    refine ⟨c', hc', hu, ?_⟩
    rw [hfz] at hfr
    by_contra hge
    push Not at hge
    nlinarith
  have hcpcm : cp ≠ cm := by
    intro h
    rw [h] at hfcp
    linarith
  have hcard : ∀ {c : EuclideanSpace ℝ (Fin 2)},
      c ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) →
        (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    intro c hc
    rw [Finset.card_insert_of_notMem hc, Finset.card_pair hab]
  have hx₁τ : ∀ c : EuclideanSpace ℝ (Fin 2), x₁ ∈ convexHull ℝ
      (((insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    fun c => convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₁h
  have hfrp := hfree₁ _ hτp (hx₁τ cp)
  have hfrm := hfree₁ _ hτm (hx₁τ cm)
  obtain ⟨Ap, hAp⟩ := exists_affineMap_eqOn_simplicialMap R φ hτp
  obtain ⟨Am, hAm⟩ := exists_affineMap_eqOn_simplicialMap R φ hτm
  have hLm : Function.Injective Am.linear := hinjA hτm (hcard hcm) hfrm hAm
    (centroid_mem_openSimplex (R.nonempty_of_mem_faces hτm))
  have hApx : Ap x₁ = ec y := by rw [← hAp (hx₁τ cp), ← (hgR x₁ hRx₁).2, hgx₁]
  have hAmx : Am x₁ = ec y := by rw [← hAm (hx₁τ cm), ← (hgR x₁ hRx₁).2, hgx₁]
  have hmemτ : ∀ {c v : EuclideanSpace ℝ (Fin 2)}, v ∈ ({a, b} : Finset _) →
      v ∈ insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun hv => Finset.mem_insert_of_mem hv
  have hLe : Ap.linear (b - a) = Am.linear (b - a) := by
    have h1 := Ap.linearMap_vsub b a
    have h2 := Am.linearMap_vsub b a
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    rw [h1, h2, hvσ hτp hAp b (hmemτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))),
      hvσ hτp hAp a (hmemτ (Finset.mem_insert_self a {b})),
      hvσ hτm hAm b (hmemτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))),
      hvσ hτm hAm a (hmemτ (Finset.mem_insert_self a {b}))]
  set w : EuclideanSpace ℝ (Fin 3) := Ap.linear (cp - x₁) - Am.linear (cp - x₁) with hw
  have hdecomp : ∀ (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (ζ : EuclideanSpace ℝ (Fin 2)),
      A'.linear ζ = (G ζ).1 • A'.linear (b - a) + (G ζ).2 • A'.linear (cp - x₁) := by
    intro A' ζ
    have h := congrArg A'.linear (hdec ζ)
    rw [map_add, map_smul, map_smul] at h
    exact h
  have hD : ∀ z, Ap z = Am z + f (z - x₁) • w := by
    intro z
    rw [hAform Ap x₁ z, hAform Am x₁ z, hApx, hAmx, hdecomp Ap (z - x₁), hdecomp Am (z - x₁),
      hLe, hf, hw]
    module
  have hAmz : ∀ z, Am z = ec y + ((G (z - x₁)).1 • Am.linear (b - a) +
      (G (z - x₁)).2 • Am.linear (cp - x₁)) := by
    intro z
    rw [hAform Am x₁ z, hAmx, hdecomp Am (z - x₁)]
  have hbent : ∀ z ∈ convexHull ℝ ((insert cp ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪ convexHull ℝ ((insert cm ({a, b} :
      Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + ((G (z - x₁)).1 • Am.linear (b - a) +
        (G (z - x₁)).2 • Am.linear (cp - x₁) + max (G (z - x₁)).2 0 • w) := by
    rintro z (hz | hz)
    · obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hcp f hfσ hz
      rw [hfcp, mul_one] at hfr
      have hmax : max (G (z - x₁)).2 0 = (G (z - x₁)).2 := by
        rw [← hf, hfr]
        exact max_eq_left hr
      rw [(hgR z (hhull hτp z hz)).2, hAp hz, hD z, hAmz z, hmax, hf]
      abel
    · obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hcm f hfσ hz
      have hmax : max (G (z - x₁)).2 0 = 0 := by
        rw [← hf, hfr]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr hfcm.le)
      rw [(hgR z (hhull hτm z hz)).2, hAm hz, hAmz z, hmax, zero_smul, add_zero]
  have hen : ∀ α β : ℝ, α • (b - a) + β • (cp - x₁) = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 := hG α β
    rw [h, map_zero] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  have hcpτm : cp ∉ insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hcpcm, hcp⟩
  have hwr : w ∉ LinearMap.range Am.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ cp = Am (cp + ζ) := by
      rw [← hvσ hτp hAp cp (Finset.mem_insert_self cp _), hD cp, hfcp, one_smul, ← hζ,
        hAform Am cp (cp + ζ), add_sub_cancel_left]
    have hsub' : insert cp ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) :=
      Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    have hnotB : ¬ (insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) ⊆ Bv) :=
      fun h => not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hτp
        (hcard hcp) (hsub'.trans h)
    have hfr4 : ∀ u ∈ insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))),
        u ∉ Ac.space := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfrp _ (Finset.mem_insert_self _ _)
      · exact hfrm u hu
    exact not_affineIndependent_insert_of_mem_range (R.indep hτm)
      (by rw [hcard hcm, finrank_euclideanSpace_fin]) (hvσ hτm hAm) hcpτm hφ
      (hguard4 hτm (hcard hcm) hcpτm (hvert hτp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        hfr4 hnotB)
  have haσ₂ : a ∉ σ₂ := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b}) h
  have her : Am.linear (b - a) ∉ LinearMap.range A₂.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ a = A₂ (x₂ + (-θ) • ζ) := by
      rw [← hvσ hτm hAm a (hmemτ (Finset.mem_insert_self a {b})), hAform Am x₁ a, hAmx,
        hAform A₂ x₂ (x₂ + (-θ) • ζ), hy'₂, add_sub_cancel_left, map_smul, hζ, ← map_smul]
      congr 2
      rw [hxθ]
      module
    have hnotB : ¬ (insert a σ₂ ⊆ Bv) :=
      fun h => not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hσ₂ h3₂
        ((Finset.subset_insert _ _).trans h)
    have hfr4 : ∀ u ∈ insert a σ₂, u ∉ Ac.space := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfree₁ _ hσ₁ hx₁h _ (Finset.mem_insert_self _ _)
      · exact hfr₂ u hu
    exact not_affineIndependent_insert_of_mem_range (R.indep hσ₂)
      (by rw [h3₂, finrank_euclideanSpace_fin]) (hvσ hσ₂ hA₂) haσ₂ hφ
      (hguard4 hσ₂ h3₂ haσ₂ (hvert hσ₁ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) hfr4
        hnotB)
  obtain ⟨A, μ, μ', F₂, hAb, hA2⟩ := exists_affineEquiv_bentSheet finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin hLm hL₂ hen hwr her (ec y)
  have hA0 : A (ec y) = 0 := by
    have h := hA2 0
    simp only [map_zero, add_zero] at h
    rw [h]
    rfl
  obtain ⟨εp, hεp, hbp⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτp) hx₁ hcp
    f hker (by rw [hfcp]; norm_num)
  obtain ⟨εm, hεm, hbm⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτm) hx₁ hcm
    f hker hfcm.ne
  set H₁ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ((insert cp ({a, b} :
    Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪
    convexHull ℝ ((insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) :
    Set (EuclideanSpace ℝ (Fin 2))) with hH₁
  have hballH : ∀ z ∈ ball x₁ (min εp εm), z ∈ H₁ := by
    intro z hz
    rcases le_or_gt 0 (f (z - x₁)) with h | h
    · exact Or.inl (hbp z (ball_subset_ball (min_le_left _ _) hz) (by rw [hfcp, mul_one]; exact h))
    · exact Or.inr (hbm z (ball_subset_ball (min_le_right _ _) hz) (by nlinarith))
  have hH₁R : ∀ z ∈ H₁, z ∈ Rc.space := by
    rintro z (hz | hz)
    · exact hhull hτp z hz
    · exact hhull hτm z hz
  have hx₂H₁ : x₂ ∉ H₁ := by
    have hnot : ∀ {c : EuclideanSpace ℝ (Fin 2)},
        insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces →
        x₂ ∉ convexHull ℝ ((insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
          Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro c hτ h
      have hs := face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hτ hx₂ h
      have h3 : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card ≤ 3 := by
        have hh := (R.indep hτ).card_le_finrank_succ
        have h2' := Submodule.finrank_le
          (vectorSpan ℝ (Set.range ((↑) : (insert c ({a, b} : Finset _) : Finset _) →
            EuclideanSpace ℝ (Fin 2))))
        rw [Fintype.card_coe] at hh
        rw [finrank_euclideanSpace_fin] at h2'
        omega
      have heq := Finset.eq_of_subset_of_card_le hs (by rw [h3₂]; exact h3)
      exact haσ₂ (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a {b}))
    rintro (h | h)
    · exact hnot hτp h
    · exact hnot hτm h
  have hx₁σ₂ : x₁ ∉ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    have hs := face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hσ₂ hx₁ h
    exact haσ₂ (hs (Finset.mem_insert_self a {b}))
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (by rw [hint hσ₂ h3₂]; exact hx₂))
  obtain ⟨ε₃, hε₃, hfar₃⟩ := hfarpt ((hclosed _).union (hclosed _)) hx₂H₁
  obtain ⟨ε₄, hε₄, hfar₄⟩ := hfarpt (hclosed σ₂) hx₁σ₂
  have hd12 : 0 < dist x₁ x₂ := dist_pos.mpr hne
  obtain ⟨ρ', hρ'pos, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ min εp εm ∧
      ρ' ≤ ε₂ ∧ ρ' ≤ ε₃ ∧ ρ' ≤ ε₄ ∧ ρ' ≤ dist x₁ x₂ / 2 :=
    ⟨min (min (min εp εm) ε₂) (min (min ε₃ ε₄) (dist x₁ x₂ / 2)),
      lt_min (lt_min (lt_min hεp hεm) hε₂) (lt_min (lt_min hε₃ hε₄) (half_pos hd12)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hballs : Disjoint (ball x₁ ρ') (ball x₂ ρ') := Metric.ball_disjoint_ball (by linarith)
  obtain ⟨Osep, hOsep, hyOsep, hsep⟩ :=
    exists_isOpen_inter_preimage_subset_ball_union hS hgc hfib hρ'pos
  have hycell : ∃ c ∈ wallSystemCells Q, y ∈ wallSystemCellInt ρ c := by
    have hcov := iUnion_wallSystemCell_eq_univ hsys.rangeEq hsys.memCell
    have hy : y ∈ ⋃ c ∈ wallSystemCells Q, wallSystemCell ρ c := by
      rw [hcov]
      exact mem_univ y
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hy
    refine ⟨c, hc, ?_⟩
    by_contra hni
    obtain ⟨w', hw', hyw'⟩ :=
      mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall hc ⟨hyc, hni⟩)
    exact hnowall w' hw' hyw'
  obtain ⟨c, hc, hyc⟩ := hycell
  have hcint : IsOpen (wallSystemCellInt ρ c) :=
    isOpen_wallSystemCellInt hsys.finiteFaces hsys.continuous hsys.rangeEq hsys.dimLe hc
  have hBdc : IsClosed BdM := hsys.isClosed_physicalBoundary
  set O : Set M := wallSystemCellInt ρ c ∩ interior (Eb i₀) ∩ BdMᶜ with hO
  have hOo : IsOpen O := (hcint.inter isOpen_interior).inter hBdc.isOpen_compl
  obtain ⟨r, hr, hsmall⟩ := exists_pos_chartBlock_subset_of_isOpen ec A hysrc hA0
    (hOo.inter hOsep) ⟨⟨⟨hyc, hyE⟩, hyB⟩, hyOsep⟩
  obtain ⟨hbox, hcpt, hsrcl, -⟩ := hsmall r (-r) hr le_rfl le_rfl
  obtain ⟨ΦG, hΦG⟩ := exists_homeomorph_apply_eq_sub G x₁
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_kinkShear μ μ'
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_apply_eq_sub F₂ x₂
  have hr0 : -r ≠ 0 := neg_ne_zero.mpr hr.ne'
  have hpoly : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      IsHPolytope (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun hσ => isHPolytope_convexHull_of_affineIndependent _ (R.indep hσ)
  have hpa0 : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  have hpam : IsPiecewiseAffineOn (fun q : ℝ × ℝ => max q.2 0) univ :=
    (isPiecewiseAffineOn_add_mul_max (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ))
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap 1).congr fun q _ => by simp
  have hAbent : ∀ z ∈ H₁, A (ec (g z)) = (max (G (z - x₁)).2 0,
      (G (z - x₁)).1 - μ' * (G (z - x₁)).2 - μ * max (G (z - x₁)).2 0, (G (z - x₁)).2) := by
    intro z hz
    rw [hbent z hz, hAb]
  have hpl₁ : IsPiecewiseAffineOn (fun z => A (ec (g z))) H₁ := by
    refine IsPiecewiseAffineOn.union_of_isClosed ?_ ?_ (hclosed _) (hclosed _)
    · refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp Ap)
        (hpoly hτp)).congr fun z hz => ?_
      simp only [AffineMap.comp_apply]
      rw [(hgR z (hhull hτp z hz)).2, hAp hz]
      rfl
    · refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp Am)
        (hpoly hτm)).congr fun z hz => ?_
      simp only [AffineMap.comp_apply]
      rw [(hgR z (hhull hτm z hz)).2, hAm hz]
      rfl
  have hpl₂ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₂)
      (hpoly hσ₂)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hσ₂ z hz)).2, hA₂ hz]
    rfl
  have hgraph₁ : ∀ z ∈ H₁, (A (ec (g z))).1 =
      (fun q : ℝ × ℝ => max q.2 0) ((A (ec (g z))).2.1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hAbent z hz]
  have hgraph₂ : ∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).2.1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₂ z hz, hA2]
  have hΦ₁ : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ H₁, blockSheetProjA ec A g z = Φ z) ∧
        ∀ z ∈ ball x₁ ρ', (z ∈ S ↔ (-r = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨ΦG.trans Ψ, fun z hz => ?_, fun z hz => ⟨fun _ h => absurd h hr0,
      fun _ => hRS (hH₁R z (hballH z (ball_subset_ball hρ1 hz)))⟩⟩
    simp only [blockSheetProjA, Homeomorph.trans_apply]
    rw [hAbent z hz, hΦG, hΨ]
  have hΦ₂' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjB ec A g z = Φ z) ∧
        ∀ z ∈ ball x₂ ρ', (z ∈ S ↔ (-r = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₂, fun z hz => ?_, fun z hz => ⟨fun _ h => absurd h hr0,
      fun _ => hRS (hhull hσ₂ z (hb₂ (ball_subset_ball hρ2 hz)))⟩⟩
    simp only [blockSheetProjB]
    rw [hec₂ z hz, hA2, hΦ₂]
  have hblk := isStableCrossingBlock_of_sheets (ℓ := ℓ) (BdM := BdM) hr one_pos le_rfl le_rfl
    (by norm_num) hcpt hsrcl
    (Or.inl ⟨rfl, Set.disjoint_of_subset_left (hbox.trans inter_subset_left)
      (Set.disjoint_left.mpr fun z hz hzB => hz.2 hzB)⟩)
    (fun h => absurd h hr0) hgc hbox (fun z hz => hsep ⟨hz.1, hz.2.2⟩) hballs
    (fun z hz => hRS (hH₁R z hz)) (fun z hz => hRS (hhull hσ₂ z hz))
    (fun z hz => hballH z (ball_subset_ball hρ1 hz.2))
    (fun z hz => hb₂ (ball_subset_ball hρ2 hz.2))
    (hfar₃.mono_right (ball_subset_ball hρ3)) (hfar₄.mono_right (ball_subset_ball hρ4))
    ((hpoly hτp).isPolyhedron.union (hpoly hτm).isPolyhedron) (hpoly hσ₂).isPolyhedron
    (fun z hz => (hgR z (hH₁R z hz)).1) (fun z hz => (hgR z (hhull hσ₂ z hz)).1) hpl₁ hpl₂
    hgraph₁ hgraph₂ hΦ₁ hΦ₂' (fun _ _ _ => by simp) (fun _ _ _ => by simp) hpam hpa0
  have hbc : chartBlock ec A r (-r) ⊆ wallSystemCellInt ρ c := fun z hz => (hbox hz).1.1.1
  exact ⟨A, r, -r, _, _, _, _, 0, 0, ⟨hblk, Set.disjoint_of_subset_left hbc
    (disjoint_wallSystemCellInt_wallSystemSkeleton hc), Or.inl ⟨c, hc, rfl, hbc⟩⟩,
    fun z hz => interior_subset (hbox hz).1.1.2, hA0, Or.inl rfl⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/EdgeCrossingBlock.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksOfWallGenericity.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem wallProductBlocks_of_wallGenericity (D : SingularTwoCell M) {BdM C W V Kt : Set M}
    {ι : Type} (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {ε κ : ℝ} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hκ : 0 < κ)
    (hVopen : IsOpen V) (hVec : closure V ⊆ (ecf i₀).source) (hWV : closure W ⊆ V)
    (hWE : closure W ⊆ interior (Eb i₀))
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hRfin : Rc.faces.Finite) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hε : 0 < ε)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < ε)
    (hpnonneg : ∀ x ∈ Rc.space, 0 ≤ ℓf i₀ (simplicialMap R φ x))
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hfrozen : EqOn (simplicialMap R φ) (fun x => ecf i₀ (D x)) Ac.space)
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑(ecf i₀) '' V))
    (hD'K : regionGluedMap D (ecf i₀) R φ Rc '' Rc.space ⊆ Kt) (hKV : Kt ⊆ V)
    (hinj' : UniformInjectivityScale D.domain (regionGluedMap D (ecf i₀) R φ Rc) κ)
    (hgcont : ContinuousOn (regionGluedMap D (ecf i₀) R φ Rc) D.domain)
    (hgfiber : ∀ y,
      (D.domain ∩ regionGluedMap D (ecf i₀) R φ Rc ⁻¹' {y}).encard ≤ 2)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hfree : ∀ y ∈ closure W,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y)
    (hgenskel : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ)
    (hgenfold : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ σ ∈ R.faces, σ.card ≤ 2 →
          y ∈ regionGluedMap D (ecf i₀) R φ Rc ''
              (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
            ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w)
    (hgencross : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
          ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
            y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
            ∀ U ∈ 𝓝 y,
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cm).Nonempty ∧
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cp).Nonempty) :
    ∃ η' : ℝ, 0 < η' ∧
      HasWallProductBlocks (regionGluedMap D (ecf i₀) R φ Rc) D.domain ecf ℓf Eb BdM C
        Q ρ (closure W) η' := by
  let _ := hfiber
  let _ := hproper
  let _ := hVopen
  let _ := hWV
  let _ := hRfin
  let _ := hRV
  let _ := hε
  let _ := hsmall
  let _ := hfrozen
  let _ := hD'K
  let _ := hKV
  set g := regionGluedMap D (ecf i₀) R φ Rc with hgdef
  set S := D.domain with hSdef
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hS : IsCompact S := D.isPLBall_domain.isPolyhedron.isCompact
  have hSball : closure (interior S) = S := D.isPLBall_domain.closure_interior
  have hRS : Rc.space ⊆ S := hRdom
  have hgR : ∀ z ∈ Rc.space, g z ∈ ec.source ∧ ec (g z) = simplicialMap R φ z := by
    intro z hz
    obtain ⟨v, hvV, hv⟩ := hmaps hz
    have hvs : v ∈ ec.source := hVec (subset_closure hvV)
    have ht : simplicialMap R φ z ∈ ec.target := hv ▸ ec.map_source hvs
    rw [hgdef, regionGluedMap_of_mem D ec R φ hz]
    exact ⟨ec.map_target ht, ec.right_inv ht⟩
  have hgC : MapsTo g S C := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · obtain ⟨hs, he⟩ := hgR x hxR
      exact (hsys.chartC i₀ (g x) hs).mpr (by rw [he]; exact hpnonneg x hxR)
    · have hgx : g x = D x := by
        rw [hgdef]
        simp only [regionGluedMap, ite_eq_right hxR]
      rw [hgx]
      exact hmapC hx
  have hpinj : ∀ x ∈ Rc.space, ∀ z ∈ Rc.space, dist x z < κ →
      simplicialMap R φ x = simplicialMap R φ z → x = z := by
    intro x hx z hz hd hp
    refine hinj' x (hRS hx) z (hRS hz) hd ?_
    rw [hgdef, regionGluedMap_of_mem D ec R φ hx, regionGluedMap_of_mem D ec R φ hz, hp]
  have hint3 : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces → σ.card = 3 →
      interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = openSimplex σ :=
    fun hσ h3 => interior_convexHull_eq_openSimplex (R.indep hσ)
      (by rw [h3, finrank_euclideanSpace_fin])
  have key : ∀ y ∈ doublePointSet g S ∩ closure W,
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧ A (ec y) = 0 ∧
            (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro y ⟨hyd, hyW⟩
    obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ := hyd
    have hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂ := fun x hx hgx =>
      eq_or_eq_of_encard_le_two (hgfiber y) ⟨hx₁S, hgx₁⟩ ⟨hx₂S, hgx₂⟩ ⟨hx, hgx⟩ hne
    have hfr := hfree y hyW
    have hG₁ := hfr x₁ ⟨hx₁S, hgx₁⟩
    have hG₂ := hfr x₂ ⟨hx₂S, hgx₂⟩
    have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
    have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
    have hRx₁ : x₁ ∈ Rc.space := hsub.space_eq ▸ hx₁R
    have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
    have hσ₁ := carrierFace_mem hx₁R
    have hσ₂ := carrierFace_mem hx₂R
    have hx₁o := mem_openSimplex_carrierFace hx₁R
    have hx₂o := mem_openSimplex_carrierFace hx₂R
    have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
    have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
    have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
      rw [← (hgR x₁ hRx₁).2, ← (hgR x₂ hRx₂).2, hgx₁, hgx₂]
    have hyd : y ∈ doublePointSet g S := ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩
    obtain ⟨hdisj, hcases⟩ := faces_cases_of_simplicialMap_eq (hsys.normalNe i₀) hsub hRdom
      hLspace hBvL hpzero hguard hκ hpinj hσ₁ hσ₂ hfr₁ hfr₂ hx₁o hx₂o hne hpeq
    have hyskel : y ∉ wallSystemSkeleton Q ρ := hgenskel y hyd hfr
    have hyE : y ∈ interior (Eb i₀) := hWE hyW
    have hyB_of : ∀ {x : EuclideanSpace ℝ (Fin 2)} {σ : Finset (EuclideanSpace ℝ (Fin 2))},
        σ ∈ R.faces → σ.card = 3 → x ∈ openSimplex σ → x ∈ Rc.space → g x = y → y ∉ BdM := by
      intro x σ hσ h3 hx hxR hgx hyB
      have hxint : x ∈ interior S :=
        interior_mono (fun z hz => hRS (hsub.space_eq ▸ R.convexHull_subset_space hσ hz))
          (by rw [hint3 hσ h3]; exact hx)
      have h0 : ℓ (ec y) = 0 := (hsys.chartBd i₀ y (hgx ▸ (hgR x hxR).1)).mp hyB
      rw [← hgx, (hgR x hxR).2] at h0
      have hL := (hpzero x hxR).mp h0
      rw [hLspace] at hL
      exact hL.2.2 hxint
    rcases hcases with ⟨h3₁, h3₂⟩ | ⟨h2₁, h3₂⟩ | ⟨h3₁, h2₂⟩ | ⟨h2₁, h2₂, hB⟩
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hinter : IsFreeInteriorDoubleGerm R Ac g S BdM y := by
        refine ⟨⟨hyB, hfr⟩, fun x hx => ?_⟩
        rcases hfib x hx.1 hx.2 with rfl | rfl
        · exact ⟨_, hσ₁, h3₁, by rw [hint3 hσ₁ h3₁]; exact hx₁o⟩
        · exact ⟨_, hσ₂, h3₂, by rw [hint3 hσ₂ h3₂]; exact hx₂o⟩
      exact exists_wallProductBlock_of_triangle_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRS
        hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hσ₁ hσ₂ h3₁ h3₂ hdisj hfr₁ hfr₂ hx₁o
        hx₂o hyE hyskel (hgencross y hyd hinter)
    · have hyB := hyB_of hσ₂ h3₂ hx₂o hRx₂ hgx₂
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₁ h2₁.le
        ⟨x₁, ⟨hRx₁, mem_convexHull_carrierFace hx₁R⟩, hgx₁⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₁.2 hσ₁ hσ₂ h2₁ h3₂ hdisj
        hfr₂ hx₁o hx₂o hyE hnowall
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₂ h2₂.le
        ⟨x₂, ⟨hRx₂, mem_convexHull_carrierFace hx₂R⟩, hgx₂⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne.symm hgx₂ hgx₁
        (fun x hx hgx => (hfib x hx hgx).symm) hG₂.1 hG₂.2 hσ₂ hσ₁ h2₂ h3₁ hdisj.symm hfr₁ hx₂o
        hx₁o hyE hnowall
    · exact exists_wallProductBlock_of_boundary_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hgC
        hSball hsub hRsfin hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₂.1 hG₁.2
        hG₂.2 hσ₁ hσ₂ h2₁ h2₂ hdisj hB hx₁o hx₂o hyE hyskel
  have hloc : IsLocallyInjective (S.domRestrict g) := by
    intro x
    refine ⟨ball x (κ / 2), isOpen_ball, mem_ball_self (half_pos hκ), ?_⟩
    intro x₁ hx₁ x₂ hx₂ heq
    apply Subtype.ext
    refine hinj' x₁ x₁.2 x₂ x₂.2 ?_ heq
    have h1 : dist x₁ x₂ < κ := by
      calc dist x₁ x₂ ≤ dist x₁ x + dist x x₂ := dist_triangle _ _ _
        _ < κ / 2 + κ / 2 := by
          rw [dist_comm x x₂]
          exact add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)
        _ = κ := by ring
    exact h1
  have hDPc : IsCompact (doublePointSet g S) :=
    isCompact_doublePointSet_of_isLocallyInjective hS hgcont hloc
  have hK : IsCompact (doublePointSet g S ∩ closure W) := hDPc.inter_right isClosed_closure
  have key' : ∀ y : ↥(doublePointSet g S ∩ closure W),
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧
          (y : M) ∈ ec.source ∩ (fun z => A (ec z)) ⁻¹'
            {w | |w.1| < r / 2 ∧ |w.2.1| < r / 2 ∧ |w.2.2| < r / 2} ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro ⟨y, hy⟩
    obtain ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, hA0, htlo⟩ := key y hy
    have hr : 0 < r := hwp.1.1
    have hysrc : y ∈ ec.source :=
      hsys.layerSource i₀ (hsys.layerSubset i₀ (interior_subset (hWE hy.2)))
    refine ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, ⟨hysrc, ?_⟩, htlo⟩
    change |(A (ec y)).1| < r / 2 ∧ |(A (ec y)).2.1| < r / 2 ∧ |(A (ec y)).2.2| < r / 2
    rw [hA0]
    simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]
    exact ⟨half_pos hr, half_pos hr, half_pos hr⟩
  choose A r tlo SA SB a b La Lb hwp hEb hmem htlo using key'
  let Wy : ↥(doublePointSet g S ∩ closure W) → Set M := fun y => ec.source ∩
    (fun z => A y (ec z)) ⁻¹' {w | |w.1| < r y / 2 ∧ |w.2.1| < r y / 2 ∧ |w.2.2| < r y / 2}
  have hWo : ∀ y, IsOpen (Wy y) := by
    intro y
    have hc : ContinuousOn (fun z => A y (ec z)) ec.source :=
      (A y).toAffineMap.continuous_of_finiteDimensional.comp_continuousOn ec.continuousOn
    exact hc.isOpen_inter_preimage ec.open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const)))
  have hWin : ∀ y, ∀ z ∈ doublePointSet g S ∩ Wy y,
      z ∈ innerChartBlock ec (A y) (r y) (tlo y) := by
    intro y z ⟨hzd, hzs, hz1, hz2, hz3⟩
    refine ⟨hzs, ?_⟩
    change |(A y (ec z)).1| ≤ r y / 2 ∧ |(A y (ec z)).2.1| ≤ r y / 2 ∧
      tlo y / 2 ≤ (A y (ec z)).2.2 ∧ (A y (ec z)).2.2 ≤ r y / 2
    rw [abs_lt] at hz3
    refine ⟨hz1.le, hz2.le, ?_, hz3.2.le⟩
    rcases htlo y with ht | ⟨ht, hAℓ⟩
    · rw [ht]
      linarith [hz3.1]
    · rw [ht, zero_div, hAℓ]
      obtain ⟨x, hx, -, -, -, hgx, -⟩ := hzd
      have hzC : z ∈ C := hgx ▸ hgC hx
      exact (hsys.chartC i₀ z hzs).mp hzC
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Wy hWo fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem _⟩
  let p : Fin t.card → ↥(doublePointSet g S ∩ closure W) := fun i => (t.equivFin.symm i : ↥t)
  refine ⟨1, one_pos, one_pos, (⋃ y ∈ t, Wy y) ∪ (doublePointSet g S)ᶜ, t.card, fun _ => i₀,
    fun i => A (p i), fun i => r (p i), fun i => tlo (p i), fun i => SA (p i), fun i => SB (p i),
    fun i => a (p i), fun i => b (p i), fun i => La (p i), fun i => Lb (p i),
    (isOpen_biUnion fun y _ => hWo y).union hDPc.isClosed.isOpen_compl, ?_, ?_,
    fun i => hEb (p i), fun i => hwp (p i)⟩
  · intro z hz
    by_cases hzd : z ∈ doublePointSet g S
    · exact Or.inl (ht ⟨hzd, hz⟩)
    · exact Or.inr hzd
  · rintro z ⟨hzd, hzN | hzc⟩
    · obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp hzN
      refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
      have hp : p (t.equivFin ⟨y, hyt⟩) = y := by
        change ((t.equivFin.symm (t.equivFin ⟨y, hyt⟩) : ↥t) :
          ↥(doublePointSet g S ∩ closure W)) = y
        rw [Equiv.symm_apply_apply]
      change z ∈ innerChartBlock ec (A (p (t.equivFin ⟨y, hyt⟩)))
        (r (p (t.equivFin ⟨y, hyt⟩))) (tlo (p (t.equivFin ⟨y, hyt⟩)))
      rw [hp]
      exact hWin y z ⟨hzd, hzy⟩
    · exact absurd hzd hzc

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/WallProductBlocksOfWallGenericity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/NormalizationPreparation.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_uniformInjectivityScale_and_fiber_encard_le_two_of_close {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (f : E → F)
    (hf : ContinuousOn f K.space) (hcard : ∀ y : F, (K.space ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧ ∀ g : E → F, (∀ x ∈ K.space, dist (g x) (f x) < ε) →
      StarInj K g → UniformInjectivityScale K.space g κ ∧
        ∀ y : F, (K.space ∩ g ⁻¹' {y}).encard ≤ 2 := by
  have : CompactSpace K.space := isCompact_iff_compactSpace.mp (isPolyhedron_space K).isCompact
  obtain ⟨η, hη, hηinj⟩ := exists_pos_eq_of_dist_lt_of_injOn_starComplex (F := F) K
  let C : Set (K.space × K.space × K.space) := {p |
    η ≤ dist p.1 p.2.1 ∧ η ≤ dist p.1 p.2.2 ∧ η ≤ dist p.2.1 p.2.2}
  have hC : IsClosed C :=
    (isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd))).inter
      ((isClosed_le continuous_const (continuous_fst.dist (continuous_snd.comp
        continuous_snd))).inter
        (isClosed_le continuous_const
          ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))))
  let f₀ : K.space → F := K.space.domRestrict f
  have hf₀ : Continuous f₀ := hf.comp_continuous continuous_subtype_val (fun x => x.property)
  let r : K.space × K.space × K.space → ℝ := fun p =>
    dist (f₀ p.1) (f₀ p.2.1) + dist (f₀ p.1) (f₀ p.2.2)
  have hr : Continuous r :=
    ((hf₀.comp continuous_fst).dist (hf₀.comp (continuous_fst.comp continuous_snd))).add
      ((hf₀.comp continuous_fst).dist (hf₀.comp (continuous_snd.comp continuous_snd)))
  have hrpos : ∀ p ∈ C, 0 < r p := by
    rintro ⟨x, y, z⟩ hp
    have hxy : (x : E) ≠ y := by
      intro heq
      have h := hp.1
      change η ≤ dist (x : E) y at h
      rw [heq, dist_self] at h
      exact (not_le_of_gt hη) h
    have hxz : (x : E) ≠ z := by
      intro heq
      have h := hp.2.1
      change η ≤ dist (x : E) z at h
      rw [heq, dist_self] at h
      exact (not_le_of_gt hη) h
    have hyz : (y : E) ≠ z := by
      intro heq
      have h := hp.2.2
      change η ≤ dist (y : E) z at h
      rw [heq, dist_self] at h
      exact (not_le_of_gt hη) h
    by_contra hpos
    have hle : dist (f x) (f y) + dist (f x) (f z) ≤ 0 := le_of_not_gt hpos
    have hxy0 : 0 ≤ dist (f x) (f y) := dist_nonneg
    have hxz0 : 0 ≤ dist (f x) (f z) := dist_nonneg
    have hxyf : f x = f y := dist_eq_zero.mp (by linarith)
    have hxzf : f x = f z := dist_eq_zero.mp (by linarith)
    have hsub : ({(x : E), (y : E), (z : E)} : Set E) ⊆ K.space ∩ f ⁻¹' {f x} := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨x.property, rfl⟩
      · exact ⟨y.property, hxyf.symm⟩
      · exact ⟨z.property, hxzf.symm⟩
    have hbound := (encard_mono hsub).trans (hcard (f x))
    rw [encard_insert_of_notMem (by simp [hxy, hxz]), encard_pair hyz] at hbound
    norm_num at hbound
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ C, m ≤ r p := by
    by_cases hne : C.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hC.isCompact.exists_isMinOn hne hr.continuousOn
      exact ⟨r p, hrpos p hp, fun q hq => hmin hq⟩
    · exact ⟨1, zero_lt_one, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
  refine ⟨η, m / 4, hη, by positivity, fun g hclose hstar => ⟨?_, fun y => ?_⟩⟩
  · exact fun x hx y hy hdist hxy => hηinj g hstar x hx y hy hdist hxy
  let A := K.space ∩ g ⁻¹' {y}
  by_cases hsub : A.Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hsub).trans (by norm_num)
  obtain ⟨x, hx, z, hz, hxz⟩ := Set.not_subsingleton_iff.mp hsub
  have hsubset : A ⊆ {x, z} := by
    intro w hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    by_cases hwz : w = z
    · exact Or.inr hwz
    have hgxz : g x = g z := hx.2.trans hz.2.symm
    have hgxw : g x = g w := hx.2.trans hw.2.symm
    have hp : (⟨x, hx.1⟩, ⟨z, hz.1⟩, ⟨w, hw.1⟩) ∈ C := by
      refine ⟨le_of_not_gt ?_, le_of_not_gt ?_, le_of_not_gt ?_⟩
      · intro hdist
        exact hxz (hηinj g hstar x hx.1 z hz.1 hdist hgxz)
      · intro hdist
        exact hwx (hηinj g hstar x hx.1 w hw.1 hdist hgxw).symm
      · intro hdist
        exact hwz (hηinj g hstar z hz.1 w hw.1 hdist (hz.2.trans hw.2.symm)).symm
    have hdist : ∀ a ∈ K.space, ∀ b ∈ K.space, g a = g b → dist (f a) (f b) < m / 2 := by
      intro a ha b hb hab
      have htriangle := dist_triangle (f a) (g a) (f b)
      rw [dist_comm (f a) (g a), hab] at htriangle
      have ha' := hclose a ha
      have hb' := hclose b hb
      rw [hab] at ha'
      linarith
    have hbound := hmin _ hp
    change m ≤ dist (f x) (f z) + dist (f x) (f w) at hbound
    have h1 := hdist x hx.1 z hz.1 hgxz
    have h2 := hdist x hx.1 w hw.1 hgxw
    linarith
  exact (encard_mono hsubset).trans_eq (encard_pair hxz)

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_normalizationPreparation_on_prescribedRegion [CompactSpace M]
    (D : SingularTwoCell M) {BdM B W V : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hVopen : IsOpen V) (hWV : closure W ⊆ V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hRfin : Rc.faces.Finite) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hAfree : Disjoint Ac.space (⇑D ⁻¹' closure W)) :
    ∃ (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (κ δ ε : ℝ),
      0 < κ ∧ 0 < δ ∧ 0 < ε ∧ T.faces.Finite ∧ T.space = D.domain ∧ StarInj T (⇑D) ∧
        (∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
          StarInj T g → UniformInjectivityScale D.domain g κ ∧
            ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < δ) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space) ∧
        ∀ x ∈ Rc.space ∩ frontier D.domain, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ BdM → B ∈ 𝓝[BdM] (ec.symm z) := by
  let _ := ‹CompactSpace M›
  let _ := hWV
  obtain ⟨T₀, hT₀fin, hT₀sp⟩ := D.isPLBall_domain.isPolyhedron.exists_simplicialComplex
  have : Finite T₀.faces := hT₀fin.to_subtype
  have hloc₀ : IsLocallyInjective (T₀.space.domRestrict ⇑D) := by
    rw [hT₀sp]
    exact Covering.isLocallyInjective_domRestrict_iff.mpr hloc
  obtain ⟨T, hT, hTfin, hTstar⟩ := exists_isSubdivision_injOn_starComplex T₀ (⇑D) hloc₀
  have : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = D.domain := hT.space_eq.trans hT₀sp
  obtain ⟨κ, δ, hκ, hδ, hcert⟩ := exists_uniformInjectivityScale_and_fiber_encard_le_two_of_close
    T (⇑D) (by rw [hTsp]; exact D.continuousOn) (by rw [hTsp]; exact hfiber)
  have : Finite Rc.faces := hRfin.to_subtype
  have : Finite Ac.faces := (hRfin.subset hAR).to_subtype
  have hRc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  have hAc : IsCompact Ac.space := (isPolyhedron_space Ac).isCompact
  have hAR' : Ac.space ⊆ Rc.space := space_mono_of_faces_subset hAR
  have hDR : ContinuousOn (⇑D) Rc.space := D.continuousOn.mono hRdom
  have hKA : IsCompact (⇑D '' Ac.space) := hAc.image_of_continuousOn (hDR.mono hAR')
  obtain ⟨d₀, hd₀, hd₀sub⟩ := hKA.exists_thickening_subset_open isClosed_closure.isOpen_compl
    (by
      rintro _ ⟨x, hx, rfl⟩ hxW
      exact Set.disjoint_left.mp hAfree hx hxW)
  let G : Set M := ⋃ O ∈ {O : Set M | IsOpen O ∧ O ∩ BdM ⊆ B}, O
  have hG : IsOpen G := isOpen_biUnion fun O hO => hO.1
  have hGB : ∀ m ∈ G, B ∈ 𝓝[BdM] m := by
    intro m hm
    obtain ⟨O, hO, hmO⟩ := mem_iUnion₂.mp hm
    exact mem_nhdsWithin.mpr ⟨O, hO.1, hmO, hO.2⟩
  have hKF : IsCompact (⇑D '' (Rc.space ∩ frontier D.domain)) :=
    (hRc.inter_right isClosed_frontier).image_of_continuousOn (hDR.mono inter_subset_left)
  obtain ⟨d₁, hd₁, hd₁sub⟩ := hKF.exists_thickening_subset_open hG
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp
        (hbuffer (D x) ⟨⟨x, hx.2⟩, D.boundary_apply ⟨x, hx.2⟩⟩)
      exact mem_iUnion₂.mpr ⟨O, ⟨hO, hOB⟩, hxO⟩)
  have hKR : IsCompact (⇑D '' Rc.space) := hRc.image_of_continuousOn hDR
  have hKRV : ⇑D '' Rc.space ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRV hx
  have hKe : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    hKR.image_of_continuousOn (ec.continuousOn.mono (hKRV.trans hVec))
  have hVe : IsOpen (⇑ec '' V) := ec.isOpen_image_of_subset_source hVopen hVec
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := hKe.exists_cthickening_subset_open hVe (image_mono hKRV)
  have hLc : IsCompact (cthickening ε₁ (⇑ec '' (⇑D '' Rc.space))) := hKe.cthickening
  have hLt : cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) ⊆ ec.target := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := hε₁sub hz
    exact ec.map_source (hVec hm)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hLc.uniformContinuousOn_of_continuous (ec.continuousOn_symm.mono hLt))
  obtain ⟨ε₂, hε₂, hε₂uc⟩ := huc (min δ (min d₀ d₁)) (lt_min hδ (lt_min hd₀ hd₁))
  have hclose : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < min ε₁ ε₂ →
        z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < min δ (min d₀ d₁) := by
    intro x hx z hz
    have hmem : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) := ⟨D x, ⟨x, hx, rfl⟩, rfl⟩
    have hzL : z ∈ cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) :=
      mem_cthickening_of_dist_le z (ec (D x)) ε₁ _ hmem (hz.trans_le (min_le_left _ _)).le
    have hdist := hε₂uc z hzL (ec (D x)) (self_subset_cthickening _ hmem)
      (hz.trans_le (min_le_right _ _))
    rw [ec.left_inv (hVec (hRV hx))] at hdist
    exact ⟨hε₁sub hzL, hdist⟩
  refine ⟨T, κ, δ, min ε₁ ε₂, hκ, hδ, lt_min hε₁ hε₂, hTfin, hTsp, hTstar, ?_, ?_, ?_, ?_⟩
  · intro g hg hstar
    rw [← hTsp] at hg ⊢
    exact hcert g hg hstar
  · intro x hx z hz
    obtain ⟨hzV, hdist⟩ := hclose x hx z hz
    exact ⟨hzV, hdist.trans_le (min_le_left _ _)⟩
  · intro x hx z hz hzW
    refine ⟨hx, fun hxA => ?_⟩
    have hdist := (hclose x hx z hz).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hd₀sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hxA, rfl⟩, hdist⟩) hzW
  · intro x hx z hz _
    have hdist := (hclose x hx.1 z hz).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hGB _ (hd₁sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hx, rfl⟩, hdist⟩))

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/NormalizationPreparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CutOutPieceOfClosureSubset.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_convexHull_subset_face_of_mem_derivedNeighborhood [DecidableEq E]
    {K L : Geometry.SimplicialComplex ℝ E} {u : Finset E}
    (hu : u ∈ (derivedNeighborhood K L).faces) :
    ∃ σ ∈ K.faces, ∃ τ ∈ L.faces, τ.centroid ℝ id ∈ convexHull ℝ (σ : Set E) ∧
      convexHull ℝ (u : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  obtain ⟨d, hd, hne, hL, rfl⟩ := (mem_derivedNeighborhood_faces_iff K L).mp hu
  obtain ⟨e, he, htop⟩ := hd.exists_top hne
  obtain ⟨τ, hτ, hτe⟩ := hL e he
  obtain ⟨σ, hσ, heσ⟩ :=
    (barycentricSubdivision_isSubdivision K).exists_face_subset (hd.mem_faces he)
  exact ⟨σ, hσ, τ, hτ, heσ (subset_convexHull ℝ (e : Set E) (Finset.mem_coe.mpr hτe)),
    (convexHull_image_subset (barycentricSubdivision K)
      (centroid_mem_openSimplex_of_mem_faces _) hd htop).trans heσ⟩

end Carrier

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem SingularTwoCell.exists_cutOutPiece_of_closure_subset [T2Space M] (D : SingularTwoCell M)
    {V₀ V : Set M} (hV : IsOpen V) (hV₀ : closure V₀ ⊆ V) :
    ∃ (Rc Lc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (Ω Nb : Set (EuclideanSpace ℝ (Fin 2))),
      Rc.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 Rc ∧
        Lc.faces ⊆ Rc.faces ∧ Ac.faces ⊆ Rc.faces ∧
        Rc.space ⊆ D.domain ∧ Rc.space ⊆ ⇑D ⁻¹' V ∧
        Lc.space = Rc.space ∩ frontier D.domain ∧
        IsOpen Ω ∧ D.domain ∩ ⇑D ⁻¹' closure V₀ ⊆ Ω ∧ D.domain ∩ Ω ⊆ Rc.space ∧
        IsOpen Nb ∧ Rc.space \ Ω ⊆ Nb ∧ Rc.space ∩ Nb ⊆ Ac.space ∧
        Disjoint Ac.space (⇑D ⁻¹' closure V₀) := by
  let _ := ‹T2Space M›
  let : DecidableEq (EuclideanSpace ℝ (Fin 2)) := fun a b => Classical.propDecidable (a = b)
  have hPc : IsCompact D.domain := D.isPLBall_domain.isPolyhedron.isCompact
  have hK₀c : IsCompact (D.domain ∩ ⇑D ⁻¹' closure V₀) :=
    hPc.of_isClosed_subset
      (D.continuousOn.preimage_isClosed_of_isClosed hPc.isClosed isClosed_closure)
      inter_subset_left
  have hBc : IsCompact (D.domain ∩ ⇑D ⁻¹' Vᶜ) :=
    hPc.of_isClosed_subset
      (D.continuousOn.preimage_isClosed_of_isClosed hPc.isClosed hV.isClosed_compl)
      inter_subset_left
  obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open hBc.isClosed.isOpen_compl
    (fun x hx hxB => hxB.2 (hV₀ hx.2))
  obtain ⟨T₀, hT₀fin, hT₀sp⟩ := D.isPLBall_domain.isPolyhedron.exists_simplicialComplex
  have : Finite T₀.faces := hT₀fin.to_subtype
  obtain ⟨T, hT, hTfin, -, hTdiam⟩ := exists_isSubdivision_diam_lt T₀
    (fun s hs => card_le_finrank_succ_of_mem_faces T₀ hs) (half_pos hδ)
  have : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = D.domain := hT.space_eq.trans hT₀sp
  have hTman : IsCombinatorialManifoldWithBoundary (1 + 1) T :=
    IsPLBall.isCombinatorialManifoldWithBoundary (by rw [hTsp]; exact D.isPLBall_domain)
  obtain ⟨B, hBT, hBsp⟩ : ∃ B : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)),
      B.faces ⊆ T.faces ∧ frontier D.domain = B.space := by
    have hfr := frontier_space_eq_boundaryComplex_space hTman
    rw [hTsp] at hfr
    refine ⟨_, ?_, hfr⟩
    exact fun s hs => hs.1
  let K₀ := D.domain ∩ ⇑D ⁻¹' closure V₀
  let L := subcomplexGeneratedBy T {σ | (convexHull ℝ (σ : Set _) ∩ K₀).Nonempty}
  have hLT : L.faces ⊆ T.faces := subcomplexGeneratedBy_faces_subset T _
  have hK₀L : K₀ ⊆ L.space := by
    intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := T.mem_space_iff.mp (hTsp ▸ hx.1)
    rw [subcomplexGeneratedBy_space]
    exact mem_iUnion₂.mpr ⟨σ, ⟨hσ, x, hxσ, hx⟩, hxσ⟩
  let Rc := derivedNeighborhood T L
  let Ω := interior (Rc.space ∪ D.domainᶜ)
  have hLΩ : L.space ⊆ Ω := by
    intro x hx
    have h := derivedNeighborhood_mem_nhdsWithin hLT hx
    rw [hTsp] at h
    obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp h
    refine mem_interior.mpr ⟨O, fun y hy => ?_, hO, hxO⟩
    by_cases hyP : y ∈ D.domain
    · exact Or.inl (hOsub ⟨hy, hyP⟩)
    · exact Or.inr hyP
  have hRcP : Rc.space ⊆ D.domain := fun x hx => hTsp ▸ derivedNeighborhood_space_subset T L hx
  have hRcV : Rc.space ⊆ ⇑D ⁻¹' V := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Rc.mem_space_iff.mp hx
    obtain ⟨σ, hσ, τ, hτ, hτσ, huσ⟩ := exists_convexHull_subset_face_of_mem_derivedNeighborhood hu
    obtain ⟨σ', ⟨hσ'T, q, hqσ', hqK₀⟩, hτσ', hτne⟩ := hτ
    have hcτ : τ.centroid ℝ id ∈ convexHull ℝ (σ' : Set _) :=
      convexHull_mono (Finset.coe_subset.mpr hτσ')
        (openSimplex_subset_convexHull τ (centroid_mem_openSimplex hτne))
    have hd₁ : dist x (τ.centroid ℝ id) < δ / 2 :=
      (Metric.dist_le_diam_of_mem (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded (huσ hxu)
        hτσ).trans_lt (hTdiam σ hσ)
    have hd₂ : dist (τ.centroid ℝ id) q < δ / 2 :=
      (Metric.dist_le_diam_of_mem (σ'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded hcτ
        hqσ').trans_lt (hTdiam σ' hσ'T)
    have hxt : x ∈ Metric.thickening δ K₀ :=
      Metric.mem_thickening_iff.mpr
        ⟨q, hqK₀, by linarith [dist_triangle x (τ.centroid ℝ id) q]⟩
    by_contra hxV
    exact hδsub hxt ⟨hRcP hx, hxV⟩
  let F := Rc.space \ Ω
  let Lc := subcomplexGeneratedBy Rc {u | convexHull ℝ (u : Set _) ⊆ frontier D.domain}
  let Ac := subcomplexGeneratedBy Rc {u | (convexHull ℝ (u : Set _) ∩ F).Nonempty}
  let Nb := (⋃ u ∈ Rc.faces ∩ {u | ¬ (convexHull ℝ (u : Set _) ∩ F).Nonempty},
    convexHull ℝ (u : Set (EuclideanSpace ℝ (Fin 2))))ᶜ
  have hLc : Lc.space = Rc.space ∩ frontier D.domain := by
    rw [subcomplexGeneratedBy_space]
    apply Subset.antisymm
    · intro x hx
      obtain ⟨u, ⟨hu, hfu⟩, hxu⟩ := mem_iUnion₂.mp hx
      exact ⟨Rc.convexHull_subset_space hu hxu, hfu hxu⟩
    · rintro x ⟨hxR, hxF⟩
      obtain ⟨u, hu, hxu⟩ := Rc.mem_space_iff.mp hxR
      have hu₂ : u ∈ (secondDerived T).faces := derivedNeighborhood_faces_subset T L hu
      obtain ⟨u₀, hu₀, hxu₀⟩ := exists_face_mem_openSimplex (secondDerived T)
        ((secondDerived T).convexHull_subset_space hu₂ hxu)
      have hu₀u : u₀ ⊆ u :=
        face_subset_of_mem_openSimplex_of_mem_convexHull _ hu₀ hu₂ hxu₀ hxu
      have hu₀R : u₀ ∈ Rc.faces :=
        Rc.down_closed hu hu₀u ((secondDerived T).nonempty_of_mem_faces hu₀)
      have hxB : x ∈ (secondDerived B).space := by
        rw [(secondDerived_isSubdivision B).space_eq, ← hBsp]
        exact hxF
      have hu₀B : u₀ ∈ (secondDerived B).faces :=
        mem_faces_of_mem_openSimplex_of_mem_space (secondDerived_faces_subset hBT) hu₀ hxu₀ hxB
      refine mem_iUnion₂.mpr ⟨u₀, ⟨hu₀R, ?_⟩, openSimplex_subset_convexHull u₀ hxu₀⟩
      rw [hBsp, ← (secondDerived_isSubdivision B).space_eq]
      exact (secondDerived B).convexHull_subset_space hu₀B
  refine ⟨Rc, Lc, Ac, Ω, Nb, derivedNeighborhood_faces_finite T L,
    hTman.derivedNeighborhood L, subcomplexGeneratedBy_faces_subset Rc _,
    subcomplexGeneratedBy_faces_subset Rc _, hRcP, hRcV, hLc, isOpen_interior,
    hK₀L.trans hLΩ, fun x hx => (interior_subset hx.2).resolve_right fun h => h hx.1, ?_, ?_,
    ?_, ?_⟩
  · refine isOpen_compl_iff.mpr (Set.Finite.isClosed_biUnion
      ((derivedNeighborhood_faces_finite T L).subset inter_subset_left) fun u _ => ?_)
    exact (u.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  · intro x hxF hxU
    obtain ⟨u, ⟨-, hne⟩, hxu⟩ := mem_iUnion₂.mp hxU
    exact hne ⟨x, hxu, hxF⟩
  · rintro x ⟨hxR, hxN⟩
    obtain ⟨u, hu, hxu⟩ := Rc.mem_space_iff.mp hxR
    by_cases h : (convexHull ℝ (u : Set _) ∩ F).Nonempty
    · rw [subcomplexGeneratedBy_space]
      exact mem_iUnion₂.mpr ⟨u, ⟨hu, h⟩, hxu⟩
    · exact absurd (mem_iUnion₂.mpr ⟨u, ⟨hu, h⟩, hxu⟩) hxN
  · rw [Set.disjoint_left]
    intro x hxA hxV₀
    rw [subcomplexGeneratedBy_space] at hxA
    obtain ⟨u, ⟨hu, y, hyu, hyF⟩, hxu⟩ := mem_iUnion₂.mp hxA
    obtain ⟨σ, hσ, -, -, -, huσ⟩ := exists_convexHull_subset_face_of_mem_derivedNeighborhood hu
    have hσL : σ ∈ L.faces :=
      ⟨σ, ⟨hσ, x, huσ hxu, hTsp ▸ T.convexHull_subset_space hσ (huσ hxu), hxV₀⟩,
        Finset.Subset.rfl, T.nonempty_of_mem_faces hσ⟩
    exact hyF.2 (hLΩ (L.convexHull_subset_space hσL (huσ hyu)))

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CutOutPieceOfClosureSubset.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GluedCellInAdaptedChart.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_gluedCell_of_vertexMap_in_adaptedChart {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (D : SingularTwoCell M)
    {V : Set M} (hVopen : IsOpen V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRman : IsCombinatorialManifoldWithBoundary 2 Rc)
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hsub : IsSubdivision Rs Rc) (hRsfin : Rs.faces.Finite)
    (hfrozen : EqOn (simplicialMap Rs φ) (fun x => ec (D x)) Ac.space)
    (hpl : IsPiecewiseAffineOn (simplicialMap Rs φ) Rc.space)
    (hmaps : MapsTo (simplicialMap Rs φ) Rc.space (⇑ec '' V)) :
    ∃ D' : SingularTwoCell M, D'.domain = D.domain ∧
      EqOn (⇑D') (fun x => ec.symm (simplicialMap Rs φ x)) Rc.space ∧
      EqOn (⇑D') (⇑D) Rc.spaceᶜ := by
  let _ := hVopen
  let _ := hRman
  let _ := hAR
  let _ := hsub
  let _ := hRsfin
  let h := simplicialMap Rs φ
  let g : EuclideanSpace ℝ (Fin 2) → M :=
    fun x => if x ∈ Rc.space then ec.symm (h x) else D x
  have _ : Finite Rc.faces := hRfin.to_subtype
  have hRclosed : IsClosed Rc.space := (isPolyhedron_space Rc).isCompact.isClosed
  have hVtarget : ⇑ec '' V ⊆ ec.target :=
    image_subset_iff.mpr (fun x hx => ec.map_source (hVec hx))
  have hhtarget : MapsTo h Rc.space ec.target := hmaps.mono_right hVtarget
  have hU1_eq : D.domain ∩ Ω = Rc.space ∩ Ω := by
    ext x
    exact ⟨fun hx => ⟨hΩR hx, hx.2⟩, fun hx => ⟨hRdom hx.1, hx.2⟩⟩
  have hU1_eq' : Ω ∩ D.domain = Rc.space ∩ Ω := by
    rw [inter_comm, hU1_eq]
  have hg_eq_D_on_Nb : ∀ x ∈ Rc.space ∩ Nb, g x = D x := by
    intro x hx
    have hxAc : x ∈ Ac.space := hNbA hx
    have hxV : D x ∈ V := hRV hx.1
    have hxsrc : D x ∈ ec.source := hVec hxV
    simp only [g, ite_eq_left hx.1]
    have h_hx : h x = simplicialMap Rs φ x := rfl
    rw [h_hx, hfrozen hxAc, ec.left_inv hxsrc]
  let W₂ := Rc.spaceᶜ ∪ Nb
  have hW₂open : IsOpen W₂ := hRclosed.isOpen_compl.union hNb
  let U₂ := W₂ ∩ D.domain
  have hg_eq_D_on_U₂ : EqOn g D U₂ := by
    rintro x ⟨hxW₂, hxD⟩
    rcases hxW₂ with hxRcompl | hxNb
    · simp only [g, ite_eq_right hxRcompl]
    · by_cases hxR : x ∈ Rc.space
      · exact hg_eq_D_on_Nb x ⟨hxR, hxNb⟩
      · simp only [g, ite_eq_right hxR]
  have hcover : D.domain ⊆ (Ω ∩ D.domain) ∪ U₂ := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · by_cases hxΩ : x ∈ Ω
      · exact Or.inl ⟨hxΩ, hx⟩
      · have hxNb : x ∈ Nb := hNbfr ⟨hxR, hxΩ⟩
        exact Or.inr ⟨Or.inr hxNb, hx⟩
    · exact Or.inr ⟨Or.inl hxR, hx⟩
  have hg_pl : IsPLOn 2 3 g D.domain := by
    intro x hx
    rcases hcover hx with ⟨hxΩ, -⟩ | hxU₂
    · have hU1_nhds : (Ω ∩ D.domain) ∈ 𝓝[D.domain] x :=
        mem_nhdsWithin.mpr ⟨Ω, hΩ, hxΩ, subset_rfl⟩
      have hxR : x ∈ Rc.space := hΩR ⟨hx, hxΩ⟩
      have hxhtgt : h x ∈ ec.target := hhtarget hxR
      have hgx_src : g x ∈ ec.source := by
        simp only [g, ite_eq_left hxR]
        exact ec.map_target hxhtgt
      have hProp := piecewiseAffineProperty_localInvariantProp (n := 2) (m := 3)
      have hlift := hProp.liftPropWithinAt_indep_chart_target
        (s := Ω ∩ D.domain) (x := x) hec hgx_src
      have hgh : EqOn (ec ∘ g) h (Ω ∩ D.domain) := by
        intro y hy
        have hyR : y ∈ Rc.space := hΩR ⟨hy.2, hy.1⟩
        have hytgt : h y ∈ ec.target := hhtarget hyR
        simp only [Function.comp_apply, g, ite_eq_left hyR]
        exact ec.right_inv hytgt
      have hxnhds : Ω ∈ 𝓝 x := hΩ.mem_nhds hxΩ
      have hpa_x : IsPiecewiseAffineWithinAt h (Rc.space ∩ Ω) x :=
        (hpl x hxR).inter_of_mem_nhds hxnhds
      have hpa_U1 : IsPiecewiseAffineWithinAt h (Ω ∩ D.domain) x :=
        hU1_eq'.symm ▸ hpa_x
      have hpa_ecg : IsPiecewiseAffineWithinAt (ec ∘ g) (Ω ∩ D.domain) x :=
        hpa_U1.congr hgh
      have hlift_ecg : ChartedSpace.LiftPropWithinAt (piecewiseAffineProperty 2 3)
          (ec ∘ g) (Ω ∩ D.domain) x :=
        StructureGroupoid.liftPropWithinAt_self.mpr ⟨hpa_ecg.continuousWithinAt, hpa_ecg⟩
      have hcont_g : ContinuousWithinAt g (Ω ∩ D.domain) x := by
        have hcont_h : ContinuousWithinAt h (Ω ∩ D.domain) x := hpa_U1.continuousWithinAt
        have hmap_h : MapsTo h (Ω ∩ D.domain) ec.target := fun y hy =>
          hhtarget (hΩR ⟨hy.2, hy.1⟩)
        have hcont_comp : ContinuousWithinAt (ec.symm ∘ h) (Ω ∩ D.domain) x :=
          ec.continuousOn_symm.continuousWithinAt hxhtgt |>.comp hcont_h hmap_h
        refine hcont_comp.congr (fun y hy => ?_)
          (by simp only [Function.comp_apply, g, ite_eq_left hxR])
        simp only [Function.comp_apply, g, ite_eq_left (hΩR ⟨hy.2, hy.1⟩)]
      have hPL_U1 : IsPLWithinAt 2 3 g (Ω ∩ D.domain) x :=
        hlift.mpr ⟨hcont_g, hlift_ecg⟩
      have h_inter := hProp.liftPropWithinAt_inter' (g := g) (s := D.domain) hU1_nhds
      rw [inter_eq_right.mpr inter_subset_right] at h_inter
      exact h_inter.mp hPL_U1
    · have hU2_nhds : U₂ ∈ 𝓝[D.domain] x :=
        mem_nhdsWithin.mpr ⟨W₂, hW₂open, hxU₂.1, subset_rfl⟩
      have hD_x : IsPLWithinAt 2 3 D D.domain x := D.isPLOn x hx
      have hD_U2 : IsPLWithinAt 2 3 D U₂ x :=
        IsPLWithinAt.mono_of_mem_nhdsWithin hD_x inter_subset_right hU2_nhds
      have hProp := piecewiseAffineProperty_localInvariantProp (n := 2) (m := 3)
      have hg_U2 : IsPLWithinAt 2 3 g U₂ x :=
        hProp.liftPropWithinAt_congr_of_mem hD_U2 hg_eq_D_on_U₂ hxU₂
      have h_inter := hProp.liftPropWithinAt_inter' (g := g) (s := D.domain) hU2_nhds
      rw [inter_eq_right.mpr inter_subset_right] at h_inter
      exact h_inter.mp hg_U2
  let D' : SingularTwoCell M :=
    { domain := D.domain
      isPLBall_domain := D.isPLBall_domain
      toFun := g
      isPLOn := hg_pl }
  refine ⟨D', rfl, ?_, ?_⟩
  · intro x hx
    simp only [D', g, ite_eq_left hx]
    rfl
  · intro x hx
    simp only [D', g, ite_eq_right hx]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GluedCellInAdaptedChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TransitionSubdivisionOnOverlap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_transitionSubdivisionOnOverlap
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (ec ec' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M) (hec' : ec' ∈ (plGroupoid 3).maximalAtlas M)
    (N : Set M) (hN : IsCompact N) (hNec : N ⊆ ec.source) (hNec' : N ⊆ ec'.source) :
    ∃ Q : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      Q.faces.Finite ∧ ⇑ec '' N ⊆ interior Q.space ∧
        Q.space ⊆ ⇑ec '' (ec.source ∩ ec'.source) ∧
        ∀ s ∈ Q.faces, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
          EqOn (fun z => ec' (ec.symm z)) A
            (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let W := ec.source ∩ ec'.source
  have hWopen : IsOpen W := ec.open_source.inter ec'.open_source
  have hNW : N ⊆ W := subset_inter hNec hNec'
  have hUopen : IsOpen (ec '' W) := ec.isOpen_image_of_subset_source hWopen inter_subset_left
  have hCcomp : IsCompact (ec '' N) := hN.image_of_continuousOn (ec.continuousOn.mono hNec)
  have hCU : ec '' N ⊆ ec '' W := fun _ ⟨x, hx, heq⟩ => ⟨x, hNW hx, heq⟩
  obtain ⟨P, hPpoly, hCP, hPU⟩ := exists_isPolyhedron_neighborhood hCcomp hUopen hCU
  obtain ⟨K, hKfin, hKspace⟩ := hPpoly.exists_simplicialComplex
  have _ : Finite K.faces := hKfin.to_subtype
  have htrans : ec.symm.trans ec' ∈ plGroupoid 3 :=
    StructureGroupoid.compatible_of_mem_maximalAtlas hec hec'
  have htrans_pa : IsPiecewiseAffineOn (ec.symm.trans ec') (ec.symm.trans ec').source :=
    (mem_plGroupoid_iff.mp htrans).1
  have htrans_src : (ec.symm.trans ec').source = ec '' W := by
    ext z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hz_target, hz_source⟩
      exact ⟨ec.symm z, ⟨ec.map_target hz_target, hz_source⟩, ec.right_inv hz_target⟩
    · rintro ⟨x, ⟨hx_ec, hx_ec'⟩, rfl⟩
      exact ⟨ec.map_source hx_ec, by simpa only [ec.left_inv hx_ec] using hx_ec'⟩
  have htrans_pa' : IsPiecewiseAffineOn (ec.symm.trans ec') (ec '' W) :=
    htrans_src ▸ htrans_pa
  have hf_pa : IsPiecewiseAffineOn (fun z => ec' (ec.symm z)) (ec '' W) :=
    htrans_pa'.congr (fun z _ => (OpenPartialHomeomorph.trans_apply ec.symm ec').symm)
  have hKU : K.space ⊆ ec '' W := hKspace.symm ▸ hPU
  have hfK : IsPiecewiseAffineOn (fun z => ec' (ec.symm z)) K.space :=
    hf_pa.mono_of_isPolyhedron (isPolyhedron_space K) hKU
  obtain ⟨Q, hQsub, hQfin, haff⟩ := hfK.exists_isSubdivision_affineOn_faces K
  refine ⟨Q, hQfin, ?_, ?_, haff⟩
  · rw [hQsub.space_eq, hKspace]
    exact hCP
  · rw [hQsub.space_eq, hKspace]
    exact hPU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TransitionSubdivisionOnOverlap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCell.lean ======
section


open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u
section Restrict
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
def PLPieceIn.restrictOfSpaceSubset {Y : Set X} (T : PLPieceIn E n X Y)
    (L : Geometry.SimplicialComplex ℝ E) (hfin : L.faces.Finite)
    (hsub : L.space ⊆ T.complex.space) : PLPieceIn E n X (T.map '' L.space) := by
  have : Finite L.faces := hfin.to_subtype
  have hbij : BijOn T.map L.space (T.map '' L.space) :=
    (T.bijOn.injOn.mono hsub).bijOn_image
  refine ⟨L, hfin, T.map, hbij, T.continuousOn.mono hsub, fun e he => ?_, fun e he => ?_⟩
  · have h := (T.isPiecewiseAffineOn_chart e he).inter_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (T.complex.space ∩ T.map ⁻¹' e.source) ∩ L.space =
        L.space ∩ T.map ⁻¹' e.source := by
      ext x
      exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩⟩
    rwa [heq] at h
  · have h := (T.isPiecewiseAffineOn_chart_symm e he).inter_preimage_of_isPolyhedron
      (PiecewiseLinear.isPolyhedron_space L)
    have heq : (e.target ∩ e.symm ⁻¹' Y) ∩
        (Function.invFunOn T.map T.complex.space ∘ e.symm) ⁻¹' L.space =
        e.target ∩ e.symm ⁻¹' (T.map '' L.space) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyY⟩, hyL⟩
        exact ⟨hy, Function.invFunOn T.map T.complex.space (e.symm y), hyL,
          T.bijOn.invOn_invFunOn.2 hyY⟩
      · rintro ⟨hy, z, hz, hzy⟩
        refine ⟨⟨hy, ?_⟩, ?_⟩
        · change e.symm y ∈ Y
          rw [← hzy]
          exact T.bijOn.mapsTo (hsub hz)
        · change Function.invFunOn T.map T.complex.space (e.symm y) ∈ L.space
          rw [← hzy, T.bijOn.invOn_invFunOn.1 (hsub hz)]
          exact hz
    rw [heq] at h
    refine h.congr fun y hy => ?_
    have hmem := hbij.surjOn.mapsTo_invFunOn hy.2
    have hY := (image_mono hsub).trans T.bijOn.mapsTo.image_subset hy.2
    exact T.bijOn.injOn (hsub hmem) (T.bijOn.surjOn.mapsTo_invFunOn hY)
      ((hbij.invOn_invFunOn.2 hy.2).trans (T.bijOn.invOn_invFunOn.2 hY).symm)
open Classical in
theorem PLPieceIn.exists_transport_isPLHomeomorphOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Y : Set X} (T : PLPieceIn E n X Y)
    (L : E ≃ₗ[ℝ] F) :
    ∃ T' : PLPieceIn F n X Y, IsPLHomeomorphOn (L : E → F) T.complex.space T'.complex.space ∧
      ∀ x ∈ T.complex.space, T'.map (L x) = T.map x := by
  classical
  have : Finite T.complex.faces := T.finite_faces.to_subtype
  obtain ⟨T', hfaces, htrans⟩ := T.exists_transport L
  have hind : ∀ s ∈ T.complex.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ s.image (L : E → F)} → F) := fun _ hs =>
    affineIndependent_image_of_injOn_convexHull (L : E →ₗ[ℝ] F).toAffineMap (T.complex.indep hs)
      L.injective.injOn
  have hmapeq : EqOn (simplicialMap T.complex (L : E → F)) (L : E → F) T.complex.space :=
    simplicialMap_eq_of_forall_affineOn T.complex (L : E → F) fun _ _ =>
      ⟨(L : E →ₗ[ℝ] F).toAffineMap, fun _ _ => rfl⟩
  have hinjmap : InjOn (simplicialMap T.complex (L : E → F)) T.complex.space :=
    fun x hx y hy hxy => L.injective ((hmapeq hx).symm.trans (hxy.trans (hmapeq hy)))
  have hspaceim : T'.complex.space
      = (simplicialImage T.complex (L : E → F) hind hinjmap).space := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := T'.complex.mem_space_iff.mp hz
      refine (simplicialImage T.complex (L : E → F) hind hinjmap).mem_space_iff.mpr
        ⟨s, ?_, hzs⟩
      rw [hfaces] at hs
      exact hs
    · intro hz
      obtain ⟨s, hs, hzs⟩ :=
        (simplicialImage T.complex (L : E → F) hind hinjmap).mem_space_iff.mp hz
      refine T'.complex.mem_space_iff.mpr ⟨s, ?_, hzs⟩
      rw [hfaces]
      exact hs
  refine ⟨T', ?_, htrans⟩
  rw [hspaceim]
  exact (isPLHomeomorphOn_simplicialImage T.complex (L : E → F) hind hinjmap).congr hmapeq.symm
end Restrict
section Subdivision
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_isSubdivision_singleton_mem_of_finset (K : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] (t : Finset E) (hsub : (t : Set E) ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, IsSubdivision K' K ∧ K'.faces.Finite ∧
      ∀ x ∈ t, ({x} : Finset E) ∈ K'.faces := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨K, IsSubdivision.refl K, Set.toFinite _, by simp⟩
  | insert a s ha ih =>
      obtain ⟨K₁, hK₁sub, hK₁fin, hK₁vert⟩ := ih
        (subset_trans (by simp) hsub)
      have _ : Finite K₁.faces := hK₁fin.to_subtype
      have haK₁ : a ∈ K₁.space := by
        rw [hK₁sub.space_eq]
        exact hsub (by simp)
      obtain ⟨K₂, hK₂sub, hK₂fin, haK₂⟩ := exists_isSubdivision_singleton_mem K₁ haK₁
      refine ⟨K₂, hK₂sub.trans hK₁sub, hK₂fin, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact haK₂
      · exact hK₂sub.singleton_mem (hK₁vert x hxs)
end Subdivision
section Recognition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
theorem SingularTwoCell.exists_triangulation_image_doublePointSet
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : SingularTwoCell K.space) (BdM : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      ∃ G : Geometry.SimplicialComplex ℝ E, G.faces.Finite ∧
        G.space = Subtype.val '' doublePointSet D D.domain ∧
          IsCombinatorialManifoldWithBoundary 1 G ∧
            (boundaryComplex 1 G).space =
              Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM hloc himage hcross
  have hpoly : IsPolyhedron (Subtype.val '' doublePointSet D D.domain) :=
    SingularTwoCell.isPolyhedron_image_doublePointSet K hK D hloc
  obtain ⟨G₀, hG₀fin, hG₀space⟩ := hpoly.exists_simplicialComplex
  have _ : Finite G₀.faces := hG₀fin.to_subtype
  have hbdfinite : (Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM).Finite :=
    SingularTwoCell.finite_image_doublePointSet_inter_boundary K hK D BdM hloc himage hcross
  obtain ⟨G, hsubG, hGfin, hGvert⟩ :=
    exists_isSubdivision_singleton_mem_of_finset G₀ hbdfinite.toFinset (by
      rw [hbdfinite.coe_toFinset, hG₀space]
      exact inter_subset_left)
  have _ : Finite G.faces := hGfin.to_subtype
  have hGspace : G.space = Subtype.val '' doublePointSet D D.domain := by
    rw [hsubG.space_eq, hG₀space]
  have hGcard : ∀ s ∈ G.faces, s.card ≤ 2 :=
    SingularTwoCell.card_le_two_of_space_eq_image_doublePointSet K hK D BdM G himage hcross
      hGspace
  have hmodel :=
    SingularTwoCell.exists_local_arc_model_image_doublePointSet K hK D BdM himage hcross
  have hev : ∀ x ∈ Subtype.val '' doublePointSet D D.domain,
      ∀ (H : Geometry.SimplicialComplex ℝ E) (N : Set E), IsOpen N → x ∈ N →
        (∀ z ∈ N, (z ∈ Subtype.val '' doublePointSet D D.domain ↔ z ∈ H.space)) →
          ∀ᶠ z in 𝓝 x, (z ∈ G.space ↔ z ∈ H.space) := by
    intro x _ H N hNopen hxN hgerm
    filter_upwards [hNopen.mem_nhds hxN] with z hz
    rw [hGspace]
    exact hgerm z hz
  have hGman : IsCombinatorialManifoldWithBoundary 1 G := by
    refine isCombinatorialManifoldWithBoundary_one_of_locally_eq G hGcard fun x hx => ?_
    rw [hGspace] at hx
    obtain ⟨H, N, hHfin, hHball, -, hNopen, hxN, hgerm, -, -⟩ := hmodel x hx
    have _ : Finite H.faces := hHfin.to_subtype
    exact ⟨H, hHfin, IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball,
      (hgerm x hxN).mp hx, hev x hx H N hNopen hxN hgerm⟩
  have hGbd : (boundaryComplex 1 G).space =
      Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM := by
    ext x
    constructor
    · intro hxb
      have hxS : x ∈ Subtype.val '' doublePointSet D D.domain := by
        rw [← hGspace]
        exact boundaryComplex_space_subset 1 G hxb
      refine ⟨hxS, ?_⟩
      obtain ⟨H, N, hHfin, hHball, hxH, hNopen, hxN, hgerm, -, hbdiff⟩ := hmodel x hxS
      have _ : Finite H.faces := hHfin.to_subtype
      have hxGf : ({x} : Finset E) ∈ G.faces :=
        ((mem_boundaryComplex_one_space_iff G hGcard).mp hxb).1
      exact hbdiff.mp ((mem_boundaryComplex_one_space_iff_of_eventually_eq G H hGcard
        (IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball) hxGf hxH
        (hev x hxS H N hNopen hxN hgerm)).mp hxb)
    · rintro ⟨hxS, hxB⟩
      obtain ⟨H, N, hHfin, hHball, hxH, hNopen, hxN, hgerm, -, hbdiff⟩ := hmodel x hxS
      have _ : Finite H.faces := hHfin.to_subtype
      have hxGf : ({x} : Finset E) ∈ G.faces :=
        hGvert x (hbdfinite.mem_toFinset.mpr ⟨hxS, hxB⟩)
      exact (mem_boundaryComplex_one_space_iff_of_eventually_eq G H hGcard
        (IsPLBall.isCombinatorialManifoldWithBoundary (n := 0) hHball) hxGf hxH
        (hev x hxS H N hNopen hxN hgerm)).mpr (hbdiff.mpr hxB)
  exact ⟨G, hGfin, hGspace, hGman, hGbd⟩
open Classical in
theorem nonempty_normalSingularSetTriangulation_of_piece {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {D : SingularTwoCell M} {BdM : Set M}
    (T : PLPieceIn E 3 M univ) (G : Geometry.SimplicialComplex ℝ E) (hGfin : G.faces.Finite)
    (hGsub : G.space ⊆ T.complex.space) (hGman : IsCombinatorialManifoldWithBoundary 1 G)
    (hspace : T.map '' G.space = doublePointSet D D.domain)
    (hbd : T.map '' (boundaryComplex 1 G).space = doublePointSet D D.domain ∩ BdM) :
    Nonempty (NormalSingularSetTriangulation D BdM) := by
  have _ : Finite G.faces := hGfin.to_subtype
  obtain ⟨Tres, hTrescomplex, hTresmap⟩ :
      ∃ Tres : PLPieceIn E 3 M (T.map '' G.space), Tres.complex = G ∧ Tres.map = T.map :=
    ⟨T.restrictOfSpaceSubset G hGfin hGsub, rfl, rfl⟩
  obtain ⟨Lin⟩ : Nonempty (E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨(Module.finBasis ℝ E).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm⟩
  obtain ⟨T₂, hPLL, htrans⟩ := Tres.exists_transport_isPLHomeomorphOn Lin
  rw [hTrescomplex] at hPLL
  rw [hTrescomplex, hTresmap] at htrans
  have _ : Finite T₂.complex.faces := T₂.finite_faces.to_subtype
  have hspaceLin : T₂.complex.space = (Lin : E → _) '' G.space := hPLL.bijOn.image_eq.symm
  have hdec : (fun (a b : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    Subsingleton.elim _ _
  have hbdLin : (boundaryComplex 1 T₂.complex).space =
      (Lin : E → _) '' (boundaryComplex 1 G).space := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn (n := 0) G T₂.complex hGman hPLL
    rwa [hdec] at h
  have htransimage : ∀ S : Set E, S ⊆ G.space →
      T₂.map '' ((Lin : E → _) '' S) = T.map '' S := by
    intro S hS
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (htrans z (hS hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Lin z, ⟨z, hz, rfl⟩, htrans z (hS hz)⟩
  have hmapspace : T₂.map '' T₂.complex.space = doublePointSet D D.domain := by
    rw [hspaceLin, htransimage G.space subset_rfl, hspace]
  have hmapbd : T₂.map '' (boundaryComplex 1 T₂.complex).space =
      doublePointSet D D.domain ∩ BdM := by
    rw [hbdLin, htransimage _ (boundaryComplex_space_subset 1 G), hbd]
  have hman : IsCombinatorialManifoldWithBoundary 1 T₂.complex :=
    hGman.of_isPLHomeomorphOn hPLL
  exact ⟨{
    carrier := T.map '' G.space
    piece := ⟨Module.finrank ℝ E, T₂⟩
    complex := T₂.complex
    finite_faces := T₂.finite_faces
    faces_subset := subset_rfl
    isManifoldWithBoundary := hman
    map_space := hmapspace
    map_boundary := hmapbd }⟩
open Classical in
theorem nonempty_normalSingularSetTriangulation_of_triangulation
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : SingularTwoCell K.space) (BdM : Set K.space) (G : Geometry.SimplicialComplex ℝ E),
      G.faces.Finite →
      G.space = Subtype.val '' doublePointSet D D.domain →
      IsCombinatorialManifoldWithBoundary 1 G →
      (boundaryComplex 1 G).space =
        Subtype.val '' doublePointSet D D.domain ∩ Subtype.val '' BdM →
      Nonempty (NormalSingularSetTriangulation D BdM) := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM G hGfin hGspace hGman hGbd
  obtain ⟨p⟩ : Nonempty K.space := ⟨D (0 : EuclideanSpace ℝ (Fin 2))⟩
  obtain ⟨T, hTcomplex, hTmapval⟩ :
      ∃ T : PLPieceIn E 3 K.space univ, T.complex = K ∧ ∀ q : K.space, T.map (q : E) = q :=
    ⟨combinatorialPLPieceIn K hK p, rfl, fun q => Subtype.ext (by
      simp only [combinatorialPLPieceIn, dite_eq_left q.2])⟩
  have hTimage : ∀ S : Set K.space, T.map '' (Subtype.val '' S) = S := by
    intro S
    ext w
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [hTmapval q]
      exact hq
    · intro hw
      exact ⟨(w : E), ⟨w, hw, rfl⟩, hTmapval w⟩
  refine nonempty_normalSingularSetTriangulation_of_piece T G hGfin ?_ hGman ?_ ?_
  · rw [hTcomplex, hGspace]
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  · rw [hGspace, hTimage]
  · rw [hGbd, ← Set.image_inter Subtype.val_injective, hTimage]
open Classical in
theorem SingularTwoCell.nonempty_normalSingularSetTriangulation_of_crossing
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : SingularTwoCell K.space) (BdM : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      Nonempty (NormalSingularSetTriangulation D BdM) := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM hloc himage hcross
  obtain ⟨G, hGfin, hGspace, hGman, hGbd⟩ :=
    SingularTwoCell.exists_triangulation_image_doublePointSet K hK D BdM hloc himage hcross
  exact nonempty_normalSingularSetTriangulation_of_triangulation K hK D BdM G hGfin hGspace
    hGman hGbd
open Classical in
theorem SingularTwoCell.nonempty_normalSingularCellData_of_fields
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsCombinatorialManifold 3 K) :
    letI := combinatorialChartedSpace K hK
    ∀ (D : SingularTwoCell K.space) (BdM B : Set K.space),
      (∀ x ∈ D.domain, ∃ V ∈ 𝓝[D.domain] x, Set.InjOn D V) →
      (∀ y, (D.domain ∩ D ⁻¹' {y}).encard ≤ 2) →
      Set.range D.boundary ⊆ B →
      D '' D.domain ∩ BdM = Set.range D.boundary →
      (∀ y ∈ doublePointSet D D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) K.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ D ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      Nonempty (NormalSingularCellData D BdM B) := by
  let _ := combinatorialChartedSpace K hK
  intro D BdM B hloc hfiber hbsub himage hcross
  obtain ⟨T⟩ := SingularTwoCell.nonempty_normalSingularSetTriangulation_of_crossing K hK D BdM
    hloc himage hcross
  exact ⟨{
    locallyInjective := hloc
    fiber_le_two := hfiber
    boundary_image_subset := hbsub
    image_inter_boundary := himage
    singularSet := T
    crossing := hcross }⟩
end Recognition
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/SingularSetOfCell.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/GeneralPositionInDoubleAssembly.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_boundary_loop_of_buffered_homotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : NormalSystem E) (K : Geometry.SimplicialComplex ℝ E)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) (double 3 K).space]
    [PathConnectedSpace S.boundaryNeighborhoodSpace]
    (G A : SingularTwoCell (double 3 K).space)
    (β : ContinuousMap loopCircle (frontier G.domain))
    (γ : freeLoop S.boundaryNeighborhoodSpace)
    (hdom : A.domain = G.domain)
    (hmap : MapsTo A A.domain
      (((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
        ((simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)) '' K.space)))
    (hparam : ∀ θ, ((G (β θ) : (double 3 K).space) : E × E × ℝ) =
      simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id) (γ θ))
    (havoid : ¬loopClassMeets γ S.basepoint S.normalSubgroup)
    (hsurj : Function.Surjective β)
    (H : ContinuousMap (unitInterval × frontier G.domain) (double 3 K).space)
    (hzero : ∀ x, H (0, x) = G x)
    (hone : ∀ x, H (1, x) = A x)
    (hB : ∀ t x, H (t, x) ∈
      (((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
        ((simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)) ''
          S.boundaryNeighborhood.space)))
    (hBsub : S.boundaryNeighborhood.space ⊆ K.space) :
    ∃ (c : loopCircle ≃ₜ frontier A.domain) (δ : freeLoop S.boundaryNeighborhoodSpace),
      (∀ θ, ((A (c θ) : (double 3 K).space) : E × E × ℝ) =
        simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id) (δ θ)) ∧
        ¬loopClassMeets δ S.basepoint S.normalSubgroup := by
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let π : (double 3 K).space → E := fun x => glueSnd E E (x : E × E × ℝ)
  have hπi (x : E) (hx : x ∈ K.space) : glueSnd E E (ι x) = x :=
    glueSnd_simplicialMap K (PiecewiseLinear.boundaryComplex 3 K) id hx
  have hπmem (t : unitInterval) (θ : loopCircle) :
      π (H (t, β θ)) ∈ S.boundaryNeighborhood.space := by
    have hmem := hB t (β θ)
    change ((H (t, β θ) : (double 3 K).space) : E × E × ℝ) ∈
      ι '' S.boundaryNeighborhood.space at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    have hxK : x ∈ K.space := hBsub hx
    have hπeq : π (H (t, β θ)) = x := by
      change glueSnd E E ((H (t, β θ) : (double 3 K).space) : E × E × ℝ) = x
      rw [← hxeq, hπi x hxK]
    exact hπeq ▸ hx
  have hπparam (θ : loopCircle) : π (H (0, β θ)) = (γ θ : E) := by
    rw [hzero (β θ)]
    change glueSnd E E ((G (β θ) : (double 3 K).space) : E × E × ℝ) = _
    rw [hparam θ]
    exact hπi _ (hBsub (γ θ).property)
  let η : freeLoop S.boundaryNeighborhoodSpace :=
    ⟨fun θ => ⟨π (H (1, β θ)), hπmem 1 θ⟩,
      (continuous_glueSnd.comp continuous_subtype_val).comp
        (H.continuous.comp (continuous_const.prodMk β.continuous)) |>.subtype_mk _⟩
  let hom : ContinuousMap.Homotopy γ η :=
    { toFun := fun z => ⟨π (H (z.1, β z.2)), hπmem z.1 z.2⟩
      continuous_toFun :=
        (continuous_glueSnd.comp continuous_subtype_val).comp
          (H.continuous.comp
            (continuous_fst.prodMk (β.continuous.comp continuous_snd))) |>.subtype_mk _
      map_zero_left := fun θ => Subtype.ext (hπparam θ)
      map_one_left := fun θ => rfl }
  have hηavoid : ¬loopClassMeets η S.basepoint S.normalSubgroup := by
    unfold loopClassMeets at havoid ⊢
    rw [(FreeLoop.conjugacyClass_eq_of_homotopic ⟨hom⟩ S.basepoint).symm]
    exact havoid
  obtain ⟨c⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one A.isPLSphere_frontier
  let cG : frontier G.domain ≃ₜ frontier A.domain :=
    Homeomorph.setCongr (congrArg frontier hdom.symm)
  let ρ : C(loopCircle, loopCircle) :=
    ⟨fun θ => c.symm (cG (β θ)),
      c.symm.continuous.comp (cG.continuous.comp β.continuous)⟩
  have hδmem (θ : loopCircle) : π (A (c θ)) ∈ S.boundaryNeighborhood.space := by
    let xG : frontier G.domain :=
      ⟨(c θ : EuclideanSpace ℝ (Fin 2)), by
        rw [← hdom]
        exact (c θ).property⟩
    obtain ⟨ζ, hζ⟩ := hsurj xG
    have hval : (β ζ : EuclideanSpace ℝ (Fin 2)) = (c θ : EuclideanSpace ℝ (Fin 2)) :=
      congrArg Subtype.val hζ
    have hAH : A (c θ) = H (1, β ζ) := by
      rw [hone (β ζ)]
      exact congrArg A hval.symm
    rw [hAH]
    exact hπmem 1 ζ
  let δ : freeLoop S.boundaryNeighborhoodSpace :=
    ⟨fun θ => ⟨π (A (c θ)), hδmem θ⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_glueSnd.comp continuous_subtype_val).comp
        (A.continuousOn.comp_continuous (continuous_subtype_val.comp c.continuous)
          (fun θ => A.frontier_subset_domain (c θ).property))⟩
  have hηfac : η = δ.comp ρ := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    change π (H (1, β θ)) = π (A (c (ρ θ)))
    rw [hone (β θ)]
    congr 2
    have hc := congrArg Subtype.val (c.apply_symm_apply (cG (β θ)))
    exact hc.symm
  have hδavoid : ¬loopClassMeets δ S.basepoint S.normalSubgroup := by
    have := S.normal
    obtain ⟨F, n, hF, hshift⟩ := NormalSystem.exists_real_lift_intShift ρ
    have hpow := FreeLoop.conjugacyClass_comp_of_lift_intShift δ ρ F F.continuous n
      hF hshift S.basepoint
    have hpowAvoid :
        ¬conjugacyClassMeets
          (ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative δ S.basepoint ^ n))
          S.normalSubgroup := by
      rw [← hpow, ← hηfac]
      exact hηavoid
    change ¬conjugacyClassMeets
      (ConjClasses.mk (FreeLoop.fundamentalGroupRepresentative δ S.basepoint))
      S.normalSubgroup
    exact NormalSystem.not_conjugacyClassMeets_of_not_conjugacyClassMeets_zpow
      (FreeLoop.fundamentalGroupRepresentative δ S.basepoint) n S.normalSubgroup hpowAvoid
  refine ⟨c, δ, ?_, hδavoid⟩
  · intro θ
    have hcdom : (c θ : EuclideanSpace ℝ (Fin 2)) ∈ A.domain :=
      A.frontier_subset_domain (c θ).property
    have hιπA : ι (π (A (c θ))) = (A (c θ) : E × E × ℝ) := by
      obtain ⟨x, hx, hxeq⟩ := hmap hcdom
      have hπA : π (A (c θ)) = x := by
        change glueSnd E E ((A (c θ) : (double 3 K).space) : E × E × ℝ) = x
        rw [← hxeq, hπi]
        exact hx
      change ι (π (A (c θ))) = (A (c θ) : E × E × ℝ)
      rw [hπA]
      exact hxeq
    change (A (c θ) : E × E × ℝ) = ι (δ θ)
    exact hιπA.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LoopTheorem/GeneralPositionInDoubleAssembly.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/DoublePointFibreAgreement.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem doublePointSet_sdiff_eq_of_inter_preimage_singleton_eq_off {X Y : Type*}
    {f g : X → Y} {P : Set X} {V : Set Y}
    (h : ∀ z ∉ V, P ∩ g ⁻¹' {z} = P ∩ f ⁻¹' {z}) :
    doublePointSet g P \ V = doublePointSet f P \ V := by
  have key : ∀ u v : X → Y, (∀ z ∉ V, P ∩ u ⁻¹' {z} = P ∩ v ⁻¹' {z}) →
      doublePointSet u P \ V ⊆ doublePointSet v P \ V := by
    rintro u v huv y ⟨⟨a, ha, b, hb, hab, hau, hbu⟩, hyV⟩
    have hfibre : ∀ x ∈ P, u x = y → v x = y := by
      intro x hx hxy
      have hx' : x ∈ P ∩ u ⁻¹' {y} :=
        ⟨hx, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxy)⟩
      rw [huv y hyV] at hx'
      exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp hx'.2)
    exact ⟨⟨a, ha, b, hb, hab, hfibre a ha hau, hfibre b hb hbu⟩, hyV⟩
  exact Set.Subset.antisymm (key g f h) (key f g (fun z hz => (h z hz).symm))

theorem doublePointSet_sdiff_eq_of_preimage_singleton_eq_off {X Y : Type*} {f g : X → Y}
    (P : Set X) {V : Set Y} (h : ∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) :
    doublePointSet g P \ V = doublePointSet f P \ V :=
  doublePointSet_sdiff_eq_of_inter_preimage_singleton_eq_off (fun z hz => by rw [h z hz])

theorem preimage_singleton_eq_off_iff {X Y : Type*} {f g : X → Y} {V : Set Y} :
    (∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) ↔
      (∀ x, f x ∉ V → g x = f x) ∧ ∀ x, f x ∈ V → g x ∈ V := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hmem : x ∈ f ⁻¹' {f x} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
      rw [← h (f x) hx] at hmem
      exact Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)
    · by_contra hgx
      have hmem : x ∈ g ⁻¹' {g x} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr rfl)
      rw [h (g x) hgx] at hmem
      have hfg : f x = g x := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hmem)
      exact hgx (hfg ▸ hx)
  · rintro ⟨hone, htwo⟩ z hz
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hgx
      have hfx : f x ∉ V := fun hf => hz (hgx ▸ htwo x hf)
      exact (hone x hfx).symm.trans hgx
    · intro hfx
      have hfV : f x ∉ V := fun hf => hz (hfx ▸ hf)
      exact (hone x hfV).trans hfx

theorem doublePointSet_subset_of_preimage_singleton_eq_off {X Y : Type*} {f g : X → Y}
    (P : Set X) {U V : Set Y} (h : ∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z})
    (hf : doublePointSet f P ⊆ U) (hVU : V ⊆ U) : doublePointSet g P ⊆ U := by
  intro y hy
  by_cases hyV : y ∈ V
  · exact hVU hyV
  · have hmem : y ∈ doublePointSet g P \ V := ⟨hy, hyV⟩
    rw [doublePointSet_sdiff_eq_of_preimage_singleton_eq_off P h] at hmem
    exact hf hmem.1

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/DoublePointFibreAgreement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionInDouble.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem uniformInjectivityScale_of_injOn {α : Type*} [PseudoMetricSpace α] {β : Type*}
    {S : Set α} {f : α → β} (h : InjOn f S) (η : ℝ) : UniformInjectivityScale S f η :=
  fun _ hx _ hy _ hxy => h hx hy hxy

open Classical in
theorem starInj_of_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Type*}
    {T : Geometry.SimplicialComplex ℝ E} {g : E → β} (h : InjOn g T.space) : StarInj T g := by
  intro v _
  exact Set.InjOn.mono (space_mono_of_faces_subset (starComplex_faces_subset T v)) h

theorem preimage_singleton_eq_of_eqOn_compl_of_image_subset {α β : Type*} {f f' : α → β}
    {R : Set α} {P : Set β} (hoff : EqOn f' f Rᶜ) (hf : f '' R ⊆ P) (hf' : f' '' R ⊆ P)
    {y : β} (hy : y ∉ P) : f' ⁻¹' {y} = f ⁻¹' {y} := by
  ext x
  by_cases hx : x ∈ R
  · simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact absurd (h ▸ hf' (mem_image_of_mem f' hx)) hy
    · intro h
      exact absurd (h ▸ hf (mem_image_of_mem f hx)) hy
  · simp only [mem_preimage, mem_singleton_iff, hoff hx]

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem exists_finiteAdaptedCover_of_compactSpace [T2Space M] [CompactSpace M] (BdM C : Set M)
    (hchart : ∀ (y : M) (U : Set M), U ∈ 𝓝 y →
      ∃ (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
        (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ y ∈ ec.source ∧ ec.source ⊆ U ∧
          (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
          (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)) :
    ∃ (n : ℕ) (W V : ℕ → Set M),
      (∀ j, IsOpen (W j)) ∧ (∀ j, IsOpen (V j)) ∧ (∀ j, closure (W j) ⊆ V j) ∧
        (∀ j, n ≤ j → W j = ∅) ∧ (⋃ j, W j) = univ ∧
        ∀ j < n, ∃ (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
          (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
          ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ closure (V j) ⊆ ec.source ∧
            (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
            (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin 3)) M
  have key : ∀ y : M, ∃ (Wy Vy : Set M)
      (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
      IsOpen Wy ∧ y ∈ Wy ∧ IsOpen Vy ∧ closure Wy ⊆ Vy ∧ closure Vy ⊆ ec.source ∧
        ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧
        (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
        (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) := by
    intro y
    obtain ⟨ec, ℓ, hec, hℓ, hy, -, hC, hBd⟩ := hchart y univ Filter.univ_mem
    obtain ⟨s, hs, hsub, hcomp⟩ := local_compact_nhds (ec.open_source.mem_nhds hy)
    have hVopen : IsOpen (interior s) := isOpen_interior
    have hyV : y ∈ interior s := mem_interior_iff_mem_nhds.2 hs
    have hclV : closure (interior s) ⊆ ec.source :=
      (closure_mono interior_subset).trans (hcomp.isClosed.closure_eq.subset.trans hsub)
    obtain ⟨s', hs', hsub', hcomp'⟩ := local_compact_nhds (hVopen.mem_nhds hyV)
    exact ⟨interior s', interior s, ec, ℓ, isOpen_interior,
      mem_interior_iff_mem_nhds.2 hs', hVopen,
      (closure_mono interior_subset).trans (hcomp'.isClosed.closure_eq.subset.trans hsub'),
      hclV, hec, hℓ, hC, hBd⟩
  choose Wy Vy ecy ℓy hWopen hymem hVyopen hWVy hVycl hecm hℓne hCm hBdm using key
  obtain ⟨t, -, hcover⟩ :=
    isCompact_univ.elim_nhds_subcover Wy fun y _ => (hWopen y).mem_nhds (hymem y)
  let p : ∀ j : ℕ, j < t.card → M := fun j h => ((t.equivFin.symm ⟨j, h⟩ : {x // x ∈ t}) : M)
  refine ⟨t.card, fun j => if h : j < t.card then Wy (p j h) else ∅,
    fun j => if h : j < t.card then Vy (p j h) else ∅, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j < t.card
    · simp only [dite_eq_left h]
      exact hWopen _
    · simp only [dite_eq_right h]
      exact isOpen_empty
  · intro j
    by_cases h : j < t.card
    · simp only [dite_eq_left h]
      exact hVyopen _
    · simp only [dite_eq_right h]
      exact isOpen_empty
  · intro j
    by_cases h : j < t.card
    · simp only [dite_eq_left h]
      exact hWVy _
    · simp only [dite_eq_right h, closure_empty]
      exact Subset.rfl
  · intro j hj
    exact dite_eq_right (not_lt.2 hj)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    refine mem_iUnion.2 ⟨((t.equivFin ⟨y, hy⟩ : Fin t.card) : ℕ), ?_⟩
    rw [dite_eq_left (t.equivFin ⟨y, hy⟩).isLt]
    have hval : p ((t.equivFin ⟨y, hy⟩ : Fin t.card) : ℕ) (t.equivFin ⟨y, hy⟩).isLt = y :=
      congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨y, hy⟩)
    rw [hval]
    exact hxy
  · intro j hj
    refine ⟨ecy (p j hj), ℓy (p j hj), hecm _, hℓne _, ?_, hCm _, hBdm _⟩
    simp only [dite_eq_left hj]
    exact hVycl _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem mem_space_of_freeSourceGerm
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {y : M}
    (h : FreeSourceGerm R Ac g S y) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S ∩ g ⁻¹' {y}) : x ∈ R.space :=
  mem_of_mem_nhdsWithin hx.1 (h x hx).1

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem freeSourceGerm_of_frozenSpace_eq_empty
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {y : M}
    (hAc : Ac.space = ∅) (hnhds : ∀ x ∈ S ∩ g ⁻¹' {y}, R.space ∈ 𝓝[S] x) :
    FreeSourceGerm R Ac g S y := by
  refine fun x hx => ⟨hnhds x hx, fun _ _ _ v _ => ?_⟩
  rw [hAc]
  exact notMem_empty v

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isFreeDoubleGerm_of_frozenSpace_eq_empty
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {BdM : Set M}
    {y : M} (hAc : Ac.space = ∅) (hy : y ∉ BdM)
    (hnhds : ∀ x ∈ S ∩ g ⁻¹' {y}, R.space ∈ 𝓝[S] x) :
    IsFreeDoubleGerm R Ac g S BdM y :=
  ⟨hy, freeSourceGerm_of_frozenSpace_eq_empty hAc hnhds⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isFreeBoundaryDoubleGerm_of_frozenSpace_eq_empty
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {BdM : Set M}
    {y : M} (hAc : Ac.space = ∅) (hy : y ∈ BdM)
    (hnhds : ∀ x ∈ S ∩ g ⁻¹' {y}, R.space ∈ 𝓝[S] x) :
    IsFreeBoundaryDoubleGerm R Ac g S BdM y :=
  ⟨hy, freeSourceGerm_of_frozenSpace_eq_empty hAc hnhds⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isFreeInteriorDoubleGerm_of_frozenSpace_eq_empty
    {R Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} {BdM : Set M}
    {y : M} (hAc : Ac.space = ∅) (hy : y ∉ BdM)
    (hnhds : ∀ x ∈ S ∩ g ⁻¹' {y}, R.space ∈ 𝓝[S] x)
    (hint : ∀ x ∈ S ∩ g ⁻¹' {y}, ∃ σ ∈ R.faces, σ.card = 3 ∧
      x ∈ interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))) :
    IsFreeInteriorDoubleGerm R Ac g S BdM y :=
  ⟨isFreeDoubleGerm_of_frozenSpace_eq_empty hAc hy hnhds, hint⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem HasStableCrossingBlocks.mono {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q Q' : Set M} {η : ℝ}
    (h : HasStableCrossingBlocks f S ec ℓ BdM Q η) (hQ : Q' ⊆ Q) :
    HasStableCrossingBlocks f S ec ℓ BdM Q' η := by
  obtain ⟨hη, m, A, r, tlo, SA, SB, a, b, La, Lb, hcov, hblk⟩ := h
  exact ⟨hη, m, A, r, tlo, SA, SB, a, b, La, Lb,
    (inter_subset_inter Subset.rfl hQ).trans hcov, hblk⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem IsStableCrossingBlock.mono_margin {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η η' : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hη' : 0 < η') (hle : η' ≤ η) :
    IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η' :=
  ⟨h.1, hη', h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (by linarith), h.2.2.2.2.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem HasStableCrossingBlocks.mono_doublePointSet {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q Q' : Set M} {η : ℝ}
    (h : HasStableCrossingBlocks f S ec ℓ BdM Q η)
    (hQ : doublePointSet f S ∩ Q' ⊆ doublePointSet f S ∩ Q) :
    HasStableCrossingBlocks f S ec ℓ BdM Q' η := by
  obtain ⟨hη, m, A, r, tlo, SA, SB, a, b, La, Lb, hcov, hblk⟩ := h
  exact ⟨hη, m, A, r, tlo, SA, SB, a, b, La, Lb, hQ.trans hcov, hblk⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem HasStableCrossingBlocks.union {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q₁ Q₂ : Set M} {η₁ η₂ : ℝ}
    (h₁ : HasStableCrossingBlocks f S ec ℓ BdM Q₁ η₁)
    (h₂ : HasStableCrossingBlocks f S ec ℓ BdM Q₂ η₂) :
    HasStableCrossingBlocks f S ec ℓ BdM (Q₁ ∪ Q₂) (min η₁ η₂) := by
  obtain ⟨hη₁, m₁, A₁, r₁, t₁, SA₁, SB₁, a₁, b₁, La₁, Lb₁, hcov₁, hblk₁⟩ := h₁
  obtain ⟨hη₂, m₂, A₂, r₂, t₂, SA₂, SB₂, a₂, b₂, La₂, Lb₂, hcov₂, hblk₂⟩ := h₂
  refine ⟨lt_min hη₁ hη₂, m₁ + m₂, Fin.addCases A₁ A₂, Fin.addCases r₁ r₂,
    Fin.addCases t₁ t₂, Fin.addCases SA₁ SA₂, Fin.addCases SB₁ SB₂, Fin.addCases a₁ a₂,
    Fin.addCases b₁ b₂, Fin.addCases La₁ La₂, Fin.addCases Lb₁ Lb₂, ?_, ?_⟩
  · rintro y ⟨hy, hQ | hQ⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov₁ ⟨hy, hQ⟩)
      refine mem_iUnion.2 ⟨Fin.castAdd m₂ i, ?_⟩
      simpa only [Fin.addCases_left] using hi
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov₂ ⟨hy, hQ⟩)
      refine mem_iUnion.2 ⟨Fin.natAdd m₁ i, ?_⟩
      simpa only [Fin.addCases_right] using hi
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · simpa only [Fin.addCases_left] using
        (hblk₁ i).mono_margin (lt_min hη₁ hη₂) (min_le_left _ _)
    · simpa only [Fin.addCases_right] using
        (hblk₂ i).mono_margin (lt_min hη₁ hη₂) (min_le_right _ _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem hasStableCrossingBlocks_of_doublePointSet_inter_eq_empty
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q : Set M} {η : ℝ}
    (hQ : doublePointSet f S ∩ Q = ∅) (hη : 0 < η) :
    HasStableCrossingBlocks f S ec ℓ BdM Q η := by
  refine ⟨hη, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, ?_, fun i => i.elim0⟩
  rw [hQ]
  exact empty_subset _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem exists_sheets_of_hasStableCrossingBlocks {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM Q : Set M} {η : ℝ}
    (h : HasStableCrossingBlocks f S ec ℓ BdM Q η) {y : M}
    (hy : y ∈ doublePointSet f S ∩ Q) :
    ∃ SA' SB' : Set (EuclideanSpace ℝ (Fin 2)),
      Disjoint SA' SB' ∧ (SA' ∩ f ⁻¹' {y}).Nonempty ∧ (SB' ∩ f ⁻¹' {y}).Nonempty := by
  obtain ⟨-, m, A, r, tlo, SA, SB, a, b, La, Lb, hcov, hblk⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hy)
  obtain ⟨hr0, -, -, -, -, -, -, hside, -, hdisj, -, -, -, -, -, -, -, -, -, -⟩ := hblk i
  have ht : tlo i ≤ 0 := by
    rcases hside with ⟨h1, -⟩ | ⟨h1, -, -⟩
    · rw [h1]; linarith
    · exact le_of_eq h1
  obtain ⟨hA, hB⟩ := sheets_nonempty_of_isStableCrossingBlock (hblk i) hy.1
    (chartBlock_mono_of_half ec (A i) (le_of_lt hr0) ht hi)
  exact ⟨SA i, SB i, hdisj, hA, hB⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isStableCrossingBlock_of_flatSheets {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} (hr : 0 < r)
    (hcpt : IsCompact (closure (chartBlock ec A r (-r))))
    (hsrc : closure (chartBlock ec A r (-r)) ⊆ ec.source)
    (hBd : Disjoint (chartBlock ec A r (-r)) BdM)
    (hpre : S ∩ f ⁻¹' chartBlock ec A r (-r) = SA ∪ SB) (hdisj : Disjoint SA SB)
    (hA : ∀ x ∈ SA, (A (ec (f x))).1 = 0) (hB : ∀ x ∈ SB, (A (ec (f x))).2.1 = 0)
    (hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB))
    (hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r (-r) → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjA ec A f x))
    (hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r (-r) → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjB ec A f x)) :
    IsStableCrossingBlock f S ec ℓ BdM A r (-r) SA SB (fun _ => 0) (fun _ => 0) 0 0 1 := by
  have hpa : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  refine ⟨hr, one_pos, le_rfl, le_rfl, by norm_num, hcpt, hsrc, Or.inl ⟨rfl, hBd⟩, hpre, hdisj,
    hA, hB, hplA, hplB, hnA, hnB, ?_, ?_, hpa, hpa⟩
  · intro v v' t
    simp
  · intro u u' t
    simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isStableCrossingBlock_of_flatSheets_boundary {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} (hr : 0 < r)
    (hcpt : IsCompact (closure (chartBlock ec A r 0)))
    (hsrc : closure (chartBlock ec A r 0) ⊆ ec.source)
    (hheight : ∀ z, (A z).2.2 = ℓ z)
    (hfront : ∀ x ∈ SA ∪ SB, (x ∈ frontier S ↔ (A (ec (f x))).2.2 = 0))
    (hpre : S ∩ f ⁻¹' chartBlock ec A r 0 = SA ∪ SB) (hdisj : Disjoint SA SB)
    (hA : ∀ x ∈ SA, (A (ec (f x))).1 = 0) (hB : ∀ x ∈ SB, (A (ec (f x))).2.1 = 0)
    (hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB))
    (hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r 0 → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane 0] (blockSheetProjA ec A f x))
    (hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r 0 → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane 0] (blockSheetProjB ec A f x)) :
    IsStableCrossingBlock f S ec ℓ BdM A r 0 SA SB (fun _ => 0) (fun _ => 0) 0 0 1 := by
  have hpa : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  refine ⟨hr, one_pos, le_rfl, le_rfl, by norm_num, hcpt, hsrc,
    Or.inr ⟨rfl, hheight, hfront⟩, hpre, hdisj, hA, hB, hplA, hplB, hnA, hnB, ?_, ?_, hpa, hpa⟩
  · intro v v' t
    simp
  · intro u u' t
    simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isStableCrossingBlock_of_eqOn_sheets {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hgeq : EqOn g f (SA ∪ SB))
    (hpre' : S ∩ g ⁻¹' chartBlock ec A r tlo = SA ∪ SB) :
    IsStableCrossingBlock g S ec ℓ BdM A r tlo SA SB a b La Lb η := by
  obtain ⟨hr, hη, hLa, hLb, hmar, hcpt, hsrc, hside, -, hdisj, hgA, hgB, hplA, hplB,
    hnA, hnB, hLipa, hLipb, hpa, hpb⟩ := h
  have hprojA : EqOn (blockSheetProjA ec A g) (blockSheetProjA ec A f) SA := by
    intro x hx
    simp only [blockSheetProjA, hgeq (Or.inl hx)]
  have hprojB : EqOn (blockSheetProjB ec A g) (blockSheetProjB ec A f) SB := by
    intro x hx
    simp only [blockSheetProjB, hgeq (Or.inr hx)]
  have himA : blockSheetProjA ec A g '' SA = blockSheetProjA ec A f '' SA := image_congr hprojA
  have himB : blockSheetProjB ec A g '' SB = blockSheetProjB ec A f '' SB := image_congr hprojB
  refine ⟨hr, hη, hLa, hLb, hmar, hcpt, hsrc, ?_, hpre', hdisj, ?_, ?_, ?_, ?_, ?_, ?_,
    hLipa, hLipb, hpa, hpb⟩
  · rcases hside with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨h1, h2, fun x hx => ?_⟩
      rw [hgeq hx]
      exact h3 x hx
  · intro x hx
    rw [hgeq (Or.inl hx)]
    exact hgA x hx
  · intro x hx
    rw [hgeq (Or.inr hx)]
    exact hgB x hx
  · rw [himA]
    exact hplA.congr hprojA
  · rw [himB]
    exact hplB.congr hprojB
  · intro x hx hxb
    rw [hgeq (Or.inl hx)] at hxb
    rw [himA, hprojA hx]
    exact hnA x hx hxb
  · intro x hx hxb
    rw [hgeq (Or.inr hx)] at hxb
    rw [himB, hprojB hx]
    exact hnB x hx hxb

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem preimage_chartBlock_eq_of_isStableCrossingBlock {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η) :
    S ∩ f ⁻¹' chartBlock ec A r tlo = SA ∪ SB := by
  obtain ⟨-, -, -, -, -, -, -, -, hpre, -, -, -, -, -, -, -, -, -, -, -⟩ := h
  exact hpre

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isStableCrossingBlock_of_preimage_singleton_eq {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM N : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hN : chartBlock ec A r tlo ⊆ N)
    (hfib : ∀ z ∈ N, S ∩ g ⁻¹' {z} = S ∩ f ⁻¹' {z}) :
    IsStableCrossingBlock g S ec ℓ BdM A r tlo SA SB a b La Lb η := by
  have hpre := preimage_chartBlock_eq_of_isStableCrossingBlock h
  have hgeq : EqOn g f (SA ∪ SB) := by
    intro x hx
    have hxpre : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by rw [hpre]; exact hx
    have hmem : x ∈ S ∩ g ⁻¹' {f x} := by
      rw [hfib (f x) (hN hxpre.2)]
      exact ⟨hxpre.1, rfl⟩
    exact hmem.2
  have hpre' : S ∩ g ⁻¹' chartBlock ec A r tlo = SA ∪ SB := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · have hmem : x ∈ S ∩ f ⁻¹' {g x} := by
        rw [← hfib (g x) (hN hx.2)]
        exact ⟨hx.1, rfl⟩
      have hfx : f x = g x := hmem.2
      rw [← hpre]
      exact ⟨hx.1, by simp only [mem_preimage, hfx]; exact hx.2⟩
    · have hxpre : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by rw [hpre]; exact hx
      exact ⟨hxpre.1, by simp only [mem_preimage, hgeq hx]; exact hxpre.2⟩
  exact isStableCrossingBlock_of_eqOn_sheets h hgeq hpre'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem isStableCrossingBlock_of_eqOn_compl {f g : EuclideanSpace ℝ (Fin 2) → M}
    {S Rgn : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hoff : EqOn g f Rgnᶜ) (hfree : Disjoint Rgn (S ∩ f ⁻¹' chartBlock ec A r tlo))
    (hfree' : Disjoint Rgn (S ∩ g ⁻¹' chartBlock ec A r tlo)) :
    IsStableCrossingBlock g S ec ℓ BdM A r tlo SA SB a b La Lb η := by
  have hpre := preimage_chartBlock_eq_of_isStableCrossingBlock h
  have hgeq : EqOn g f (SA ∪ SB) := by
    intro x hx
    have hxpre : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by rw [hpre]; exact hx
    exact hoff fun hxR => (disjoint_left.mp hfree hxR) hxpre
  have hpre' : S ∩ g ⁻¹' chartBlock ec A r tlo = SA ∪ SB := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · have hxR : x ∉ Rgn := fun hxR => (disjoint_left.mp hfree' hxR) hx
      rw [← hpre]
      exact ⟨hx.1, by simp only [mem_preimage, ← hoff hxR]; exact hx.2⟩
    · have hxpre : x ∈ S ∩ f ⁻¹' chartBlock ec A r tlo := by rw [hpre]; exact hx
      exact ⟨hxpre.1, by simp only [mem_preimage, hgeq hx]; exact hxpre.2⟩
  exact isStableCrossingBlock_of_eqOn_sheets h hgeq hpre'

theorem wallIncidence_simplexBoundary {T : Finset Ea}
    (hT : AffineIndependent ℝ ((↑) : T → Ea)) (hcard : T.card = 5) :
    (simplexBoundary T hT).faces.Finite ∧
      (∀ s ∈ (simplexBoundary T hT).faces, s.card ≤ 4) ∧
      (∀ s ∈ (simplexBoundary T hT).faces,
        ∃ c ∈ wallSystemCells (simplexBoundary T hT), s ⊆ c) ∧
      (wallSystemWalls (simplexBoundary T hT)).Nonempty ∧
      ∀ w ∈ wallSystemWalls (simplexBoundary T hT),
        ∃ cm ∈ wallSystemCells (simplexBoundary T hT),
          ∃ cp ∈ wallSystemCells (simplexBoundary T hT), cm ≠ cp ∧ w ⊆ cm ∧ w ⊆ cp ∧
            ∀ c ∈ wallSystemCells (simplexBoundary T hT), w ⊆ c → c = cm ∨ c = cp := by
  classical
  have hface : ∀ s : Finset Ea,
      s ∈ (simplexBoundary T hT).faces ↔ s ⊆ T ∧ s.Nonempty ∧ s ≠ T :=
    fun _ => mem_simplexBoundary_faces_iff
  have hcardle : ∀ s ∈ (simplexBoundary T hT).faces, s.card ≤ 4 := by
    intro s hs
    obtain ⟨hsT, -, hne⟩ := (hface s).1 hs
    have hle := Finset.card_le_card hsT
    by_contra hlt
    exact hne (Finset.eq_of_subset_of_card_le hsT (by omega))
  have hcell : ∀ z ∈ T, ∀ w : Finset Ea, w ⊆ T → w.card = 3 → z ∉ w →
      insert z w ∈ wallSystemCells (simplexBoundary T hT) := by
    intro z hzT w hwT hw3 hzw
    have hins : (insert z w).card = 4 := by
      rw [Finset.card_insert_of_notMem hzw, hw3]
    refine ⟨(hface _).2 ⟨Finset.insert_subset hzT hwT, Finset.insert_nonempty z w, ?_⟩, hins⟩
    intro hEq
    rw [hEq, hcard] at hins
    omega
  refine ⟨simplexBoundary_faces_finite T hT, hcardle, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨hsT, hsne, -⟩ := (hface s).1 hs
    obtain ⟨c, hsc, hcT, hc4⟩ :=
      Finset.exists_subsuperset_card_eq hsT (hcardle s hs) (by omega)
    refine ⟨c, ⟨(hface c).2 ⟨hcT, Finset.card_pos.mp (by omega), ?_⟩, hc4⟩, hsc⟩
    intro hEq
    rw [hEq, hcard] at hc4
    omega
  · obtain ⟨w, hwT, hw3⟩ := Finset.exists_subset_card_eq (s := T) (n := 3) (by omega)
    refine ⟨w, (hface w).2 ⟨hwT, Finset.card_pos.mp (by omega), ?_⟩, hw3⟩
    intro hEq
    rw [hEq, hcard] at hw3
    omega
  · rintro w ⟨hwf, hw3⟩
    obtain ⟨hwT, -, -⟩ := (hface w).1 hwf
    have hsd : (T \ w).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hwT, hcard, hw3]
    obtain ⟨u, v, huv, huvT⟩ := Finset.card_eq_two.mp hsd
    have huTw : u ∈ T \ w := by rw [huvT]; exact Finset.mem_insert_self u {v}
    have hvTw : v ∈ T \ w := by
      rw [huvT]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    refine ⟨insert u w, hcell u (Finset.mem_sdiff.mp huTw).1 w hwT hw3
        (Finset.mem_sdiff.mp huTw).2, insert v w,
      hcell v (Finset.mem_sdiff.mp hvTw).1 w hwT hw3 (Finset.mem_sdiff.mp hvTw).2, ?_,
      Finset.subset_insert u w, Finset.subset_insert v w, ?_⟩
    · intro hEq
      have hv : v ∈ insert u w := by rw [hEq]; exact Finset.mem_insert_self v w
      rcases Finset.mem_insert.mp hv with h1 | h1
      · exact huv h1.symm
      · exact (Finset.mem_sdiff.mp hvTw).2 h1
    · rintro c ⟨hcf, hc4⟩ hwc
      obtain ⟨hcT, -, -⟩ := (hface c).1 hcf
      have hcw : (c \ w).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hwc, hc4, hw3]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcw
      have hzc : z ∈ c \ w := by rw [hz]; exact Finset.mem_singleton_self z
      have hzmem : z ∈ T \ w :=
        Finset.mem_sdiff.mpr ⟨hcT (Finset.mem_sdiff.mp hzc).1, (Finset.mem_sdiff.mp hzc).2⟩
      have hcz : c = insert z w := by
        have h1 : w ∪ c \ w = c := Finset.union_sdiff_of_subset hwc
        rw [hz] at h1
        rw [← h1]
        ext a
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        tauto
      rw [huvT] at hzmem
      rcases Finset.mem_insert.mp hzmem with rfl | hzv
      · exact Or.inl hcz
      · rw [Finset.mem_singleton.mp hzv] at hcz
        exact Or.inr hcz

theorem exists_wallIncidence_of_fourSimplexBoundary :
    ∃ Q : Geometry.SimplicialComplex ℝ (Fin (3 + 2) → ℝ), Q.faces.Finite ∧
      (∀ s ∈ Q.faces, s.card ≤ 4) ∧ (∀ s ∈ Q.faces, ∃ c ∈ wallSystemCells Q, s ⊆ c) ∧
      (wallSystemWalls Q).Nonempty ∧
      ∀ w ∈ wallSystemWalls Q, ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q,
        cm ≠ cp ∧ w ⊆ cm ∧ w ⊆ cp ∧
          ∀ c ∈ wallSystemCells Q, w ⊆ c → c = cm ∨ c = cp :=
  ⟨simplexBoundary (stdVertices 3) (stdVertices_affineIndependent 3),
    wallIncidence_simplexBoundary (stdVertices_affineIndependent 3) (card_stdVertices 3)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem eqOn_wallPlane_of_eqOn_transition
    {ec ec' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {Km Kp : Set M}
    {A₁ A₂ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ}
    (h₁ : EqOn (fun z => ec' (ec.symm z)) A₁ (⇑ec '' Km))
    (h₂ : EqOn (fun z => ec' (ec.symm z)) A₂ (⇑ec '' Kp))
    (hspan : {z | ψ z = 0} ⊆
      (affineSpan ℝ (⇑ec '' (Km ∩ Kp)) : Set (EuclideanSpace ℝ (Fin 3)))) :
    EqOn A₁ A₂ {z | ψ z = 0} := by
  refine fun z hz => AffineMap.eqOn_affineSpan (fun u hu => ?_) (hspan hz)
  obtain ⟨x, hx, rfl⟩ := hu
  rw [← h₁ ⟨x, hx.1, rfl⟩, ← h₂ ⟨x, hx.2, rfl⟩]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem WallProductBlock.toIsStableCrossingBlock {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ}
    (h : WallProductBlock f S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb η) :
    IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η := h.1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem WallProductBlock.mono_margin {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η η' : ℝ}
    (h : WallProductBlock f S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb η)
    (hη' : 0 < η') (hle : η' ≤ η) :
    WallProductBlock f S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb η' :=
  ⟨h.1.mono_margin hη' hle, h.2.1, h.2.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem wallProductBlock_of_flatSheets_interior {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {c : Finset Ea} (hr : 0 < r)
    (hcpt : IsCompact (closure (chartBlock ec A r (-r))))
    (hsrc : closure (chartBlock ec A r (-r)) ⊆ ec.source)
    (hBd : Disjoint (chartBlock ec A r (-r)) BdM)
    (hpre : S ∩ f ⁻¹' chartBlock ec A r (-r) = SA ∪ SB) (hdisj : Disjoint SA SB)
    (hA : ∀ x ∈ SA, (A (ec (f x))).1 = 0) (hB : ∀ x ∈ SB, (A (ec (f x))).2.1 = 0)
    (hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB))
    (hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r (-r) → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjA ec A f x))
    (hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r (-r) → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjB ec A f x))
    (hc : c ∈ wallSystemCells Q)
    (hcell : chartBlock ec A r (-r) ⊆ wallSystemCellInt ρ c) :
    WallProductBlock f S ec ℓ BdM C Q ρ A r (-r) SA SB (fun _ => 0) (fun _ => 0) 0 0 1 :=
  ⟨isStableCrossingBlock_of_flatSheets hr hcpt hsrc hBd hpre hdisj hA hB hplA hplB hnA hnB,
    Set.disjoint_of_subset_left hcell (disjoint_wallSystemCellInt_wallSystemSkeleton hc),
    Or.inl ⟨c, hc, rfl, hcell⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem wallProductBlock_of_flatSheets_wall {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {w cm cp : Finset Ea} (hr : 0 < r)
    (hcpt : IsCompact (closure (chartBlock ec A r (-r))))
    (hsrc : closure (chartBlock ec A r (-r)) ⊆ ec.source)
    (hBd : Disjoint (chartBlock ec A r (-r)) BdM)
    (hpre : S ∩ f ⁻¹' chartBlock ec A r (-r) = SA ∪ SB) (hdisj : Disjoint SA SB)
    (hA : ∀ x ∈ SA, (A (ec (f x))).1 = 0) (hB : ∀ x ∈ SB, (A (ec (f x))).2.1 = 0)
    (hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB))
    (hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r (-r) → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjA ec A f x))
    (hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r (-r) → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane (-r)] (blockSheetProjB ec A f x))
    (hskel : Disjoint (chartBlock ec A r (-r)) (wallSystemSkeleton Q ρ))
    (hw : w ∈ wallSystemWalls Q) (hcm : cm ∈ wallSystemCells Q)
    (hcp : cp ∈ wallSystemCells Q) (hne : cm ≠ cp) (hwm : w ⊆ cm) (hwp : w ⊆ cp)
    (hcov : chartBlock ec A r (-r) ⊆ wallSystemCell ρ cm ∪ wallSystemCell ρ cp)
    (hmne : (chartBlock ec A r (-r) ∩ wallSystemCellInt ρ cm).Nonempty)
    (hpne : (chartBlock ec A r (-r) ∩ wallSystemCellInt ρ cp).Nonempty)
    (hone : ∀ w' ∈ wallSystemWalls Q,
      chartBlock ec A r (-r) ∩ wallSystemCell ρ w' ⊆ wallSystemCell ρ w)
    (hzero : ∀ x ∈ chartBlock ec A r (-r), x ∈ wallSystemCell ρ w ↔ (A (ec x)).2.2 = 0)
    (hsm : ∀ x ∈ chartBlock ec A r (-r) ∩ wallSystemCell ρ cm, (A (ec x)).2.2 ≤ 0)
    (hsp : ∀ x ∈ chartBlock ec A r (-r) ∩ wallSystemCell ρ cp, 0 ≤ (A (ec x)).2.2) :
    WallProductBlock f S ec ℓ BdM C Q ρ A r (-r) SA SB (fun _ => 0) (fun _ => 0) 0 0 1 :=
  ⟨isStableCrossingBlock_of_flatSheets hr hcpt hsrc hBd hpre hdisj hA hB hplA hplB hnA hnB,
    hskel, Or.inr (Or.inl ⟨w, hw, cm, hcm, cp, hcp, rfl, hne, hwm, hwp, hcov, hmne, hpne,
      hone, hzero, hsm, hsp⟩)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem wallProductBlock_of_flatSheets_physicalBoundary {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {c w : Finset Ea} (hr : 0 < r)
    (hcpt : IsCompact (closure (chartBlock ec A r 0)))
    (hsrc : closure (chartBlock ec A r 0) ⊆ ec.source)
    (hheight : ∀ z, (A z).2.2 = ℓ z)
    (hfront : ∀ x ∈ SA ∪ SB, (x ∈ frontier S ↔ (A (ec (f x))).2.2 = 0))
    (hpre : S ∩ f ⁻¹' chartBlock ec A r 0 = SA ∪ SB) (hdisj : Disjoint SA SB)
    (hA : ∀ x ∈ SA, (A (ec (f x))).1 = 0) (hB : ∀ x ∈ SB, (A (ec (f x))).2.1 = 0)
    (hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB))
    (hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r 0 → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane 0] (blockSheetProjA ec A f x))
    (hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r 0 → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane 0] (blockSheetProjB ec A f x))
    (hskel : Disjoint (chartBlock ec A r 0) (wallSystemSkeleton Q ρ))
    (hc : c ∈ wallSystemCells Q) (hw : w ∈ wallSystemWalls Q) (hwc : w ⊆ c)
    (hcovC : chartBlock ec A r 0 ∩ C ⊆ wallSystemCell ρ c)
    (hcne : (chartBlock ec A r 0 ∩ wallSystemCellInt ρ c).Nonempty)
    (hcovB : chartBlock ec A r 0 ∩ BdM ⊆ wallSystemCell ρ w)
    (hone : ∀ w' ∈ wallSystemWalls Q,
      chartBlock ec A r 0 ∩ wallSystemCell ρ w' ⊆ wallSystemCell ρ w) :
    WallProductBlock f S ec ℓ BdM C Q ρ A r 0 SA SB (fun _ => 0) (fun _ => 0) 0 0 1 :=
  ⟨isStableCrossingBlock_of_flatSheets_boundary hr hcpt hsrc hheight hfront hpre hdisj
      hA hB hplA hplB hnA hnB,
    hskel, Or.inr (Or.inr ⟨c, hc, w, hw, rfl, hwc, hheight, hcovC, hcne, hcovB, hone⟩)⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem hasWallProductBlocks_empty {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ} (hη : 0 < η) :
    HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ ∅ η := by
  refine ⟨hη, ∅, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, isOpen_empty, Subset.rfl, ?_,
    fun i => i.elim0, fun i => i.elim0⟩
  rw [inter_empty]
  exact empty_subset _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem hasWallProductBlocks_of_wallProductBlock {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C N Z : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {SA SB : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ × ℝ → ℝ} {La Lb η : ℝ} {i₀ : ι}
    (h : WallProductBlock f S (ec i₀) (ℓ i₀) BdM C Q ρ A r tlo SA SB a b La Lb η)
    (hN : IsOpen N) (hZN : Z ⊆ N)
    (hcov : doublePointSet f S ∩ N ⊆ innerChartBlock (ec i₀) A r tlo)
    (hE : chartBlock (ec i₀) A r tlo ⊆ Eb i₀) :
    HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z η := by
  refine ⟨h.1.margin_pos, N, 1, fun _ => i₀, fun _ => A, fun _ => r, fun _ => tlo,
    fun _ => SA, fun _ => SB, fun _ => a, fun _ => b, fun _ => La, fun _ => Lb, hN, hZN,
    ?_, fun _ => hE, fun _ => h⟩
  exact hcov.trans (subset_iUnion (fun _ : Fin 1 => innerChartBlock (ec i₀) A r tlo) 0)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem HasWallProductBlocks.mono {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Z Z' : Set M} {η : ℝ}
    (h : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z η) (hZ : Z' ⊆ Z) :
    HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z' η := by
  obtain ⟨hη, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hN, hZN, hcov, hE, hblk⟩ := h
  exact ⟨hη, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hN, hZ.trans hZN, hcov, hE, hblk⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem HasWallProductBlocks.union {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Z₁ Z₂ : Set M} {η₁ η₂ : ℝ}
    (h₁ : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z₁ η₁)
    (h₂ : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z₂ η₂) :
    HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ (Z₁ ∪ Z₂) (min η₁ η₂) := by
  obtain ⟨hη₁, N₁, m₁, j₁, A₁, r₁, t₁, SA₁, SB₁, a₁, b₁, La₁, Lb₁, hN₁, hQ₁, hc₁, hE₁,
    hb₁⟩ := h₁
  obtain ⟨hη₂, N₂, m₂, j₂, A₂, r₂, t₂, SA₂, SB₂, a₂, b₂, La₂, Lb₂, hN₂, hQ₂, hc₂, hE₂,
    hb₂⟩ := h₂
  refine ⟨lt_min hη₁ hη₂, N₁ ∪ N₂, m₁ + m₂, Fin.addCases j₁ j₂, Fin.addCases A₁ A₂,
    Fin.addCases r₁ r₂, Fin.addCases t₁ t₂, Fin.addCases SA₁ SA₂, Fin.addCases SB₁ SB₂,
    Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, Fin.addCases La₁ La₂, Fin.addCases Lb₁ Lb₂,
    hN₁.union hN₂, union_subset_union hQ₁ hQ₂, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hNy | hNy⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hc₁ ⟨hy, hNy⟩)
      refine mem_iUnion.2 ⟨Fin.castAdd m₂ i, ?_⟩
      simpa only [Fin.addCases_left] using hi
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hc₂ ⟨hy, hNy⟩)
      refine mem_iUnion.2 ⟨Fin.natAdd m₁ i, ?_⟩
      simpa only [Fin.addCases_right] using hi
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · simpa only [Fin.addCases_left] using hE₁ i
    · simpa only [Fin.addCases_right] using hE₂ i
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · simpa only [Fin.addCases_left] using
        (hb₁ i).mono_margin (lt_min hη₁ hη₂) (min_le_left _ _)
    · simpa only [Fin.addCases_right] using
        (hb₂ i).mono_margin (lt_min hη₁ hη₂) (min_le_right _ _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem exists_isStableCrossingBlock_of_hasWallProductBlocks {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C Z : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ}
    (h : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z η) {y : M}
    (hy : y ∈ doublePointSet f S ∩ Z) :
    ∃ (i : ι) (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
      IsStableCrossingBlock f S (ec i) (ℓ i) BdM A r tlo SA SB a b La Lb η ∧
        y ∈ innerChartBlock (ec i) A r tlo := by
  obtain ⟨-, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, -, hZN, hcov, -, hblk⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hy.1, hZN hy.2⟩)
  exact ⟨j i, A i, r i, tlo i, SA i, SB i, a i, b i, La i, Lb i, (hblk i).1, hi⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem exists_sheets_of_hasWallProductBlocks {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M} {BdM C Z : Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ}
    (h : HasWallProductBlocks f S ec ℓ Eb BdM C Q ρ Z η) {y : M}
    (hy : y ∈ doublePointSet f S ∩ Z) :
    ∃ SA' SB' : Set (EuclideanSpace ℝ (Fin 2)),
      Disjoint SA' SB' ∧ (SA' ∩ f ⁻¹' {y}).Nonempty ∧ (SB' ∩ f ⁻¹' {y}).Nonempty := by
  obtain ⟨i, A, r, tlo, SA, SB, a, b, La, Lb, hblk, hi⟩ :=
    exists_isStableCrossingBlock_of_hasWallProductBlocks h hy
  obtain ⟨hr0, -, -, -, -, -, -, hside, -, hdisj, -, -, -, -, -, -, -, -, -, -⟩ := id hblk
  have ht : tlo ≤ 0 := by
    rcases hside with ⟨h1, -⟩ | ⟨h1, -, -⟩
    · rw [h1]; linarith
    · exact le_of_eq h1
  obtain ⟨hA, hB⟩ := sheets_nonempty_of_isStableCrossingBlock hblk hy.1
    (chartBlock_mono_of_half (ec i) A (le_of_lt hr0) ht hi)
  exact ⟨SA, SB, hdisj, hA, hB⟩

theorem exists_normalCrossing_of_hasWallProductBlocks [T2Space M] (D : SingularTwoCell M)
    {BdM C Z : Set M} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ}
    (hec : ∀ i, ec i ∈ (plGroupoid 3).maximalAtlas M) (hℓ : ∀ i, ℓ i ≠ 0)
    (hBdchart : ∀ i, ∀ x ∈ (ec i).source, x ∈ BdM ↔ ℓ i (ec i x) = 0)
    (h : HasWallProductBlocks (⇑D) D.domain ec ℓ Eb BdM C Q ρ Z η) :
    ∃ O : Set M, IsOpen O ∧ Z ⊆ O ∧
      ∀ y ∈ doublePointSet (⇑D) D.domain ∩ O,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ ⇑D ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y) := by
  obtain ⟨-, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hN, hZN, hcov, -, hblk⟩ := h
  refine ⟨N, hN, hZN, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hy)
  exact hasPLNormalDoubleCrossingAt_of_isStableCrossingBlock D (ec (j i)) (ℓ (j i))
    (hec (j i)) (hℓ (j i)) (hBdchart (j i)) (hblk i).1 hy.1 hi

end Ambient

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem eq_regionGluedMap_of_eqOn {D D' : SingularTwoCell M}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {Rs Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hglue : EqOn (⇑D') (fun x => ec.symm (simplicialMap Rs φ x)) Rc.space)
    (hglueoff : EqOn (⇑D') (⇑D) Rc.spaceᶜ) :
    ⇑D' = regionGluedMap D ec Rs φ Rc := by
  classical
  funext x
  by_cases hx : x ∈ Rc.space
  · simp only [regionGluedMap, ite_eq_left hx]
    exact hglue hx
  · simp only [regionGluedMap, ite_eq_right hx]
    exact hglueoff hx

open Classical in
theorem freeSourceGerm_of_mem_closure (D : SingularTwoCell M) {W V : Set M} {ε : ℝ}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Rc Ac Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision Rs Rc) (hVec : V ⊆ ec.source) (hΩ : IsOpen Ω)
    (hΩcover : D.domain ∩ ⇑D ⁻¹' closure W ⊆ Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap Rs φ x) (ec (D x)) < ε)
    (hactive : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space)
    (hsep : ∀ σ ∈ Rs.faces, (∃ v ∈ σ, v ∈ Ac.space) →
      Disjoint (simplicialMap Rs φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
        (⇑ec '' closure W))
    (hmaps : MapsTo (simplicialMap Rs φ) Rc.space (⇑ec '' V))
    {y : M} (hy : y ∈ closure W) :
    FreeSourceGerm Rs Ac (regionGluedMap D ec Rs φ Rc) D.domain y := by
  classical
  intro x hx
  have hxdom : x ∈ D.domain := hx.1
  have hxy : regionGluedMap D ec Rs φ Rc x = y := hx.2
  have hxR : x ∈ Rc.space := by
    by_contra hxR
    have hDx : D x = y := by
      rw [← hxy]
      simp only [regionGluedMap, ite_eq_right hxR]
    exact hxR (hΩR ⟨hxdom, hΩcover ⟨hxdom, by simp only [mem_preimage, hDx]; exact hy⟩⟩)
  have hgx : ec.symm (simplicialMap Rs φ x) = y := by
    rw [← hxy]
    simp only [regionGluedMap, ite_eq_left hxR]
  have hxA : x ∈ Rc.space \ Ac.space :=
    hactive x hxR _ (hsmall x hxR) (by rw [hgx]; exact hy)
  have hxΩ : x ∈ Ω := by
    by_contra hxo
    exact hxA.2 (hNbA ⟨hxR, hNbfr ⟨hxR, hxo⟩⟩)
  refine ⟨?_, ?_⟩
  · rw [hsub.space_eq]
    exact mem_nhdsWithin.2 ⟨Ω, hΩ, hxΩ, fun z hz => hΩR ⟨hz.2, hz.1⟩⟩
  · intro σ hσ hxσ v hv hvA
    obtain ⟨w, hwV, hw⟩ := hmaps hxR
    have hecy : ec y = simplicialMap Rs φ x := by
      rw [← hgx, ← hw, ec.left_inv (hVec hwV)]
    exact Set.disjoint_left.mp (hsep σ hσ ⟨v, hv, hvA⟩) ⟨x, hxσ, rfl⟩ ⟨y, hy, hecy⟩

end MetricAmbient

open Classical in
theorem generalPositionInDoubleBuffered : GeneralPositionInDoubleBufferedStatement := by
  classical
  intro E _ _ _ S K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold)
  let _ : CompactSpace (double 3 K).space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space (double 3 K)).isCompact
  let _ : PathConnectedSpace S.boundaryNeighborhoodSpace :=
    S.boundaryNeighborhoodPathConnectedSpace
  intro ι C Bd B G β γ hloc hfiber _ hbuffer _ hmapC hproper hsurj hparam havoid
  have hBspace : S.boundaryNeighborhood.space ⊆ K.space := fun x hx =>
    PiecewiseLinear.boundaryComplex_space_subset 3 K
      (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex hx)
  obtain ⟨n, W, V, hWopen, hVopen, hWV, hWn, huniv, hcharts⟩ :=
    exists_finiteAdaptedCover_of_compactSpace Bd C
      fun y U hU => exists_adaptedHalfSpaceChart_in_double K S.isManifold y U hU
  choose ecf ℓf hecf hℓf hVclf hCf hBdf using hcharts
  obtain ⟨Qc, Cf, Bf, Eb, Eb', hQsub, hVEint, hsys⟩ :=
    exists_commonWallComplex K S.isManifold n (fun i : Fin n => V i.1)
      (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt)
      (fun i : Fin n => hecf i.1 i.isLt) (fun i : Fin n => hℓf i.1 i.isLt)
      (fun i : Fin n => hCf i.1 i.isLt) (fun i : Fin n => hBdf i.1 i.isLt)
      (fun i : Fin n => hVclf i.1 i.isLt)
  have hVW : ∀ j, V j ⊆ ⋃ i, W i := by
    intro j
    rw [huniv]
    exact subset_univ _
  have hdpG : doublePointSet (⇑G) G.domain ⊆ ⋃ j, W j := by
    rw [huniv]
    exact subset_univ _
  have hUW : ⋃ j, W j ⊆ ⋃ j, ⋃ (_ : j < n), closure (W j) := by
    refine iUnion_subset fun j => ?_
    by_cases hj : j < n
    · exact fun x hx => mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, subset_closure hx⟩⟩
    · rw [hWn j (not_lt.mp hj)]
      exact empty_subset _
  have key : ∀ k : ℕ, ∃ (cl : SingularTwoCell (double 3 K).space)
      (bdry : ContinuousMap loopCircle (frontier cl.domain))
      (gl : freeLoop S.boundaryNeighborhoodSpace) (ηk : ℝ),
      cl.domain = G.domain ∧ MapsTo (⇑cl) cl.domain C ∧
        (∀ x ∈ cl.domain, ∃ U ∈ 𝓝[cl.domain] x, InjOn (⇑cl) U) ∧
        (∀ y, (cl.domain ∩ ⇑cl ⁻¹' {y}).encard ≤ 2) ∧
        cl.domain ∩ ⇑cl ⁻¹' Bd = frontier cl.domain ∧
        (∀ z ∈ Set.range cl.boundary, B ∈ 𝓝[Bd] z) ∧
        doublePointSet (⇑cl) cl.domain ⊆ ⋃ j, W j ∧ 0 < ηk ∧
        HasWallProductBlocks (⇑cl) cl.domain (fun i : Fin n => ecf i.1 i.isLt)
          (fun i : Fin n => ℓf i.1 i.isLt) Eb Bd C Qc
          ((↑) : (double 3 K).space → E × E × ℝ)
          (⋃ j, ⋃ (_ : j < k), closure (W j)) ηk ∧
        Function.Surjective bdry ∧
        (∀ θ, ((cl (bdry θ) : (double 3 K).space) : E × E × ℝ) = ι (gl θ)) ∧
        ¬loopClassMeets gl S.basepoint S.normalSubgroup := by
    intro k
    induction k with
    | zero =>
        refine ⟨G, β, γ, 1, rfl, hmapC, hloc, hfiber, hproper, hbuffer, hdpG, one_pos, ?_,
          hsurj, hparam, havoid⟩
        refine HasWallProductBlocks.mono (hasWallProductBlocks_empty one_pos) ?_
        exact iUnion_subset fun j => iUnion_subset fun hj => absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
        obtain ⟨cl, bdry, gl, ηk, hdom, hclC, hclloc, hclfib, hclpr, hclbuf, hcldp, hηk,
          hwp, hbsurj, hbparam, hbavoid⟩ := ih
        have hZsucc : (⋃ j, ⋃ (_ : j < k + 1), closure (W j)) ⊆
            (⋃ j, ⋃ (_ : j < k), closure (W j)) ∪ closure (W k) := by
          refine iUnion_subset fun j => iUnion_subset fun hj => ?_
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
          · exact fun x hx => mem_union_left _ (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hlt, hx⟩⟩)
          · subst heq
            exact fun x hx => mem_union_right _ hx
        by_cases hk : k < n
        · have hZclosed : IsClosed (⋃ j, ⋃ (_ : j < k), closure (W j)) :=
            Set.Finite.isClosed_biUnion (Set.finite_lt_nat k) fun j _ => isClosed_closure
          have hVcl : closure (V k) ⊆ (ecf k hk).source := hVclf k hk
          have hVec : V k ⊆ (ecf k hk).source := subset_closure.trans hVcl
          obtain ⟨Rc, Lc, Ac, Ω, Nb, hRfin, hRman, hLR, hAR, hRdom, hRV, hLspace, hΩ,
            hΩcover, hΩR, hNb, hNbfr, hNbA, hAfree⟩ :=
            cl.exists_cutOutPiece_of_closure_subset (V₀ := W k) (hVopen k) (hWV k)
          obtain ⟨Ok, hOkopen, hOkZ, hOkcross⟩ :=
            exists_normalCrossing_of_hasWallProductBlocks cl
              (fun i : Fin n => hecf i.1 i.isLt) (fun i : Fin n => hℓf i.1 i.isLt)
              (fun i : Fin n => hBdf i.1 i.isLt) hwp
          obtain ⟨T, κ, δ, ε, hκ, hδ, hε, hTfin, hTspace, hTstar, hcert, hconv, hactive,
            hbdbuf⟩ :=
            exists_normalizationPreparation_on_prescribedRegion cl hclloc hclfib hclbuf
              (hVopen k) (hWV k) (ecf k hk) hVec Rc Ac hRfin hAR hRdom hRV hAfree
          have hchartbuf : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
              dist z (ecf k hk (cl x)) < ε → z ∈ ⇑(ecf k hk) '' V k :=
            fun x hx z hz => (hconv x hx z hz).1
          have hinjD : UniformInjectivityScale cl.domain (⇑cl) κ :=
            (hcert (⇑cl) (fun x _ => by rw [dist_self]; exact hδ) hTstar).1
          have hstk : HasStableCrossingBlocks (⇑cl) cl.domain (ecf k hk) (ℓf k hk) Bd
              ((⋃ j, ⋃ (_ : j < k), closure (W j)) ∩ closure (V k \ closure (W k))) ηk :=
            hasStableCrossingBlocks_of_wallProductBlocks hsys hwp
              cl.isPLBall_domain.isPolyhedron.isCompact cl.continuousOn hclC hκ hinjD
              ⟨k, hk⟩ ((hZclosed.inter isClosed_closure).isCompact) inter_subset_left
              fun x hx => hVEint ⟨k, hk⟩ (closure_mono Set.sdiff_subset hx.2)
          obtain ⟨R, τ₀, Kt, hτ₀, hsub, hRsfin, hlinear, hKcpt, hKV, hDKint, hcontrol⟩ :=
            exists_protectedSubdivision_in_adaptedChart cl hclloc hclfib hclpr hclC
              hOkcross hZclosed hOkopen hOkZ (ecf k hk) (ℓf k hk) (hecf k hk) (hℓf k hk)
              (hVopen k) hVcl (hCf k hk) (hBdf k hk) Rc Lc Ac hRfin hRman hLR hAR hRdom
              hRV hLspace hΩ hΩR hNb hNbfr hNbA (hWV k) hAfree hstk T hTfin hTspace hTstar
              hκ hδ hε hcert hconv
          obtain ⟨τ, hτ, hτle, hstab⟩ :=
            wallProductBlocks_stable_on_fixedSubdivision cl
              (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb'
              ⟨k, hk⟩ hsys hclloc hclfib hclpr hclC hZclosed (hVopen k) hVcl
              (hWV k) (hVEint ⟨k, hk⟩) Rc Lc Ac R T hRfin hRdom hRV hLspace hΩ hΩcover
              hΩR hNb hNbfr hNbA hsub hRsfin hκ hδ hε hτ₀ hlinear hcert hconv hactive
              hKcpt hKV hDKint hwp
          obtain ⟨Bv, φ, hadm, hguard, hgenskel, hgenfold, hgencross⟩ :=
            exists_wallGenericVertexMap cl (fun i : Fin n => ecf i.1 i.isLt)
              (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb' ⟨k, hk⟩ hsys hclpr hclC hVec
              (hVEint ⟨k, hk⟩) Rc Lc Ac hLR hAR hRdom hRV hLspace R hsub hRsfin hlinear hτ
          obtain ⟨hpl, hsmall, hfrozen, hpnonneg, hpzero, hsep, hmaps, hgK, hstarG, -, -⟩ :=
            hcontrol Bv φ (hadm.mono hτle)
          obtain ⟨cl', hdom', hglue, hglueoff⟩ :=
            exists_gluedCell_of_vertexMap_in_adaptedChart cl (hVopen k) (ecf k hk)
              (hecf k hk) hVec Rc Ac hRfin hRman hAR hRdom hRV hΩ hΩR hNb hNbfr hNbA R φ
              hsub hRsfin hfrozen hpl hmaps
          have hbridge : ⇑cl' = regionGluedMap cl (ecf k hk) R φ Rc :=
            eq_regionGluedMap_of_eqOn hglue hglueoff
          have hclose : ∀ x ∈ cl.domain, dist (cl' x) (cl x) < δ := by
            intro x _
            by_cases hxR : x ∈ Rc.space
            · rw [hglue hxR]
              exact (hconv x hxR _ (hsmall x hxR)).2
            · rw [hglueoff hxR, dist_self]
              exact hδ
          have hstarcl : StarInj T (⇑cl') := by
            rw [hbridge]
            exact hstarG
          have hinjD' : UniformInjectivityScale cl.domain (⇑cl') κ :=
            (hcert (⇑cl') hclose hstarcl).1
          have hinjG : UniformInjectivityScale cl.domain
              (regionGluedMap cl (ecf k hk) R φ Rc) κ := by
            rw [← hbridge]
            exact hinjD'
          obtain ⟨hC', hfibV, hloc', hcard', hpr', H, hH0, hH1, hHtrack⟩ :=
            exists_globalInvariants_of_gluedCell cl cl' hclpr hclC hclbuf hκ hcert hclose
              hstarcl (ecf k hk) (ℓf k hk) (hVopen k) hVec (hCf k hk) (hBdf k hk) Rc Lc Ac
              hRfin hRman hRdom hRV hLspace hΩ hΩR hNb hNbfr hNbA R φ hsub hsmall hfrozen
              hpnonneg hpzero hchartbuf hbdbuf hdom' hglue hglueoff
          have hgcont : ContinuousOn (regionGluedMap cl (ecf k hk) R φ Rc) cl.domain := by
            rw [← hbridge, ← hdom']
            exact cl'.continuousOn
          have hgfiber : ∀ y, (cl.domain ∩
              regionGluedMap cl (ecf k hk) R φ Rc ⁻¹' {y}).encard ≤ 2 := by
            intro y
            rw [← hbridge, ← hdom']
            exact hcard' y
          have hwpZ := hstab Bv φ hadm hpl hsmall hfrozen hsep hmaps hgK hstarG
          have hfree : ∀ y ∈ closure (W k),
              FreeSourceGerm R Ac (regionGluedMap cl (ecf k hk) R φ Rc) cl.domain y :=
            fun y hy => freeSourceGerm_of_mem_closure cl (ecf k hk) Rc Ac R hsub hVec hΩ
              hΩcover hΩR hNbfr hNbA hsmall hactive hsep hmaps hy
          obtain ⟨ηw, hηw, hwpW⟩ :=
            wallProductBlocks_of_wallGenericity cl (fun i : Fin n => ecf i.1 i.isLt)
              (fun i : Fin n => ℓf i.1 i.isLt) Eb Eb' ⟨k, hk⟩ hsys hclfib hclpr
              hclC hκ (hVopen k) hVcl (hWV k)
              ((hWV k).trans (subset_closure.trans (hVEint ⟨k, hk⟩))) Rc Lc Ac R Bv φ
              hRfin hRdom hRV hLspace hsub hRsfin hε hadm.2.1 hsmall hpnonneg hpzero
              hfrozen hmaps hgK hKV hinjG hgcont hgfiber hguard hfree hgenskel hgenfold
              hgencross
          have hwpNext : HasWallProductBlocks (⇑cl') cl'.domain
              (fun i : Fin n => ecf i.1 i.isLt) (fun i : Fin n => ℓf i.1 i.isLt)
              Eb Bd C Qc ((↑) : (double 3 K).space → E × E × ℝ)
              (⋃ j, ⋃ (_ : j < k + 1), closure (W j)) (min (ηk / 2) ηw) := by
            rw [hdom', hbridge]
            exact (hwpZ.union hwpW).mono hZsucc
          have hbuf' : ∀ z ∈ Set.range cl'.boundary, B ∈ 𝓝[Bd] z := by
            rintro _ ⟨x, rfl⟩
            have hx : (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier cl.domain := by
              rw [← hdom']
              exact x.2
            have h1 := hHtrack 1 ⟨(x : EuclideanSpace ℝ (Fin 2)), hx⟩
            rw [hH1 ⟨(x : EuclideanSpace ℝ (Fin 2)), hx⟩] at h1
            exact h1.2
          have hdpnew : doublePointSet (⇑cl') cl'.domain ⊆ ⋃ j, W j := by
            rw [hdom']
            exact doublePointSet_subset_of_preimage_singleton_eq_off cl.domain hfibV hcldp
              (hVW k)
          have hHB : ∀ (t : unitInterval) (x : frontier cl.domain), H (t, x) ∈ B :=
            fun t x => mem_of_mem_nhdsWithin (hHtrack t x).1 (hHtrack t x).2
          obtain ⟨c, δ₀, hcδ, hδavoid⟩ :=
            exists_boundary_loop_of_buffered_homotopy S K cl cl' bdry gl hdom' hC' hbparam
              hbavoid hbsurj H hH0 hH1 hHB hBspace
          exact ⟨cl', ⟨c, c.continuous⟩, δ₀, min (ηk / 2) ηw, hdom'.trans hdom, hC', hloc',
            hcard', hpr', hbuf', hdpnew, lt_min (by linarith) hηw, hwpNext, c.surjective,
            hcδ, hδavoid⟩
        · refine ⟨cl, bdry, gl, ηk, hdom, hclC, hclloc, hclfib, hclpr, hclbuf, hcldp, hηk,
            hwp.mono ?_, hbsurj, hbparam, hbavoid⟩
          refine iUnion_subset fun j => iUnion_subset fun hj => ?_
          by_cases hjk : j < k
          · exact fun x hx => mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hjk, hx⟩⟩
          · rw [hWn j (by omega), closure_empty]
            exact empty_subset _
  obtain ⟨A, bdry, gl, ηn, hdom, hAC, hAloc, hAfib, hApr, hAbuf, hAdp, -, hAwp, hbsurj,
    hbparam, hbavoid⟩ := key n
  obtain ⟨On, -, hOnZ, hAcross⟩ :=
    exists_normalCrossing_of_hasWallProductBlocks A (fun i : Fin n => hecf i.1 i.isLt)
      (fun i : Fin n => hℓf i.1 i.isLt) (fun i : Fin n => hBdf i.1 i.isLt) hAwp
  have hAcross' : ∀ y ∈ doublePointSet (⇑A) A.domain,
      ∃ e₃ ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 K).space, y ∈ e₃.source ∧
        HasPLNormalDoubleCrossingAt (e₃ ∘ ⇑A) (A.domain ∩ ⇑A ⁻¹' e₃.source)
          (e₃ '' (e₃.source ∩ Bd)) (e₃ y) :=
    fun y hy => hAcross y ⟨hy, hOnZ (hUW (hAdp hy))⟩
  have hAbd : Set.range A.boundary ⊆ B := by
    rintro _ ⟨x, rfl⟩
    have hx : (x : EuclideanSpace ℝ (Fin 2)) ∈ A.domain ∩ ⇑A ⁻¹' Bd := by
      rw [hApr]
      exact x.2
    exact mem_of_mem_nhdsWithin hx.2 (hAbuf _ ⟨x, rfl⟩)
  have hAimage : A '' A.domain ∩ Bd = Set.range A.boundary := by
    rw [← image_inter_preimage, hApr]
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ => ⟨x, x.2, hxy⟩⟩
  obtain ⟨hA⟩ := SingularTwoCell.nonempty_normalSingularCellData_of_fields (double 3 K)
    (isCombinatorialManifold_double_succ_succ K S.isManifold) A Bd B hAloc hAfib hAbd
    hAimage hAcross'
  obtain ⟨c, δ₁, hcδ, hδavoid⟩ :=
    exists_boundary_loop_of_buffered_homotopy S K A A bdry gl rfl hAC hbparam hbavoid
      hbsurj ⟨fun z => A.boundary z.2, A.boundary.continuous.comp continuous_snd⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ x => hAbd (mem_range_self x)) hBspace
  exact ⟨A, hA, hdom, hAC, hAbuf, c, δ₁, hcδ, hδavoid⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/GeneralPositionInDouble.lean ======
