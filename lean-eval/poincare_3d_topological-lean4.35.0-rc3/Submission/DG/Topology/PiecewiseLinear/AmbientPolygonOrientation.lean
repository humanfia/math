-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PolygonNeighborhoodOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/ContractiblePolygonOrientation.lean, DifferentialGeometry/Topology/PiecewiseLinear/AmbientPolygonOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CocycleMonodromy
import Submission.DG.Topology.PiecewiseLinear.OrientationCocycle
import Submission.DG.Topology.SimplicialComplex.EdgeConnectivity
import Submission.DG.Topology.PiecewiseLinear.CocycleWalkLift
import Submission.DG.Topology.PiecewiseLinear.SubcomplexOrientationCocycle

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolygonNeighborhoodOrientation.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {n : ℕ}

local instance finite_faceStarComplex_faces_polygonNeighborhood
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (s : Finset E) :
    Finite (faceStarComplex L s).faces := (faceStarComplex_faces_finite L s).to_subtype

open Classical in
omit [FiniteDimensional ℝ E] in
theorem edgeGraph_barycentricSubdivision_preconnected
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (h : IsPreconnected K.space) :
    (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected := by
  refine edgeGraph_preconnected_of_isPreconnected_space (barycentricSubdivision K) ?_
  rw [(barycentricSubdivision_isSubdivision K).space_eq]
  exact h

open Classical in
theorem isOrientable_of_forall_walkMonodromy_eq_zero
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    (hzero : ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p = 0) :
    IsOrientable n K :=
  (orientationCocycle_isCoboundary_iff hK o).mp
    ((orientationCocycle hK o).isCoboundary_of_preconnected hconn hzero)

open Classical in
theorem walkMonodromy_orientationCocycle_eq_zero_of_isOrientable
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (h : IsOrientable n K) {u : (barycentricSubdivision K).vertices}
    (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u) :
    (orientationCocycle hK o).walkMonodromy p = 0 :=
  (orientationCocycle hK o).walkMonodromy_eq_zero_of_isCoboundary
    ((orientationCocycle_isCoboundary_iff hK o).mpr h) p

open Classical in
theorem isOrientable_iff_forall_walkMonodromy_eq_zero
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected) :
    IsOrientable n K ↔ ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p = 0 :=
  ⟨fun h _ p => walkMonodromy_orientationCocycle_eq_zero_of_isOrientable hK o h p,
    fun hzero => isOrientable_of_forall_walkMonodromy_eq_zero hK o hconn hzero⟩

open Classical in
theorem isOrientable_of_polygon_walkMonodromy_eq_zero
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    {v₀ : (barycentricSubdivision K).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk v₀ v₀)
    (hgen : ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p = 0 ∨
        (orientationCocycle hK o).walkMonodromy p =
          (orientationCocycle hK o).walkMonodromy γ)
    (hγ : (orientationCocycle hK o).walkMonodromy γ = 0) :
    IsOrientable n K :=
  (orientationCocycle_isCoboundary_iff hK o).mp
    ((orientationCocycle hK o).isCoboundary_of_walkMonodromy_generated hconn γ hgen hγ)

open Classical in
theorem exists_walkMonodromy_ne_zero_of_not_isOrientable
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    (h : ¬ IsOrientable n K) :
    ∃ (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
      (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p ≠ 0 := by
  let o (s : Finset E) (hs : s ∈ K.faces) : CoherentOrientation n (faceStarComplex K s) :=
    Classical.choice (isOrientable_faceStarComplex hK hs)
  refine ⟨o, ?_⟩
  by_contra hall
  refine h (isOrientable_of_forall_walkMonodromy_eq_zero hK o hconn fun u p => ?_)
  by_contra hp
  exact hall ⟨u, p, hp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolygonNeighborhoodOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ContractiblePolygonOrientation.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {n : ℕ}

local instance finite_faceStarComplex_faces_contractiblePolygon
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (s : Finset E) :
    Finite (faceStarComplex L s).faces := (faceStarComplex_faces_finite L s).to_subtype

open Classical in
theorem isOrientable_of_nullHomotopic_polygon
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    {v₀ : (barycentricSubdivision K).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk v₀ v₀)
    (hgen : ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (orientationCocycle hK o).walkMonodromy p = 0 ∨
        (orientationCocycle hK o).walkMonodromy p =
          (orientationCocycle hK o).walkMonodromy γ)
    (hnull : (walkPath γ).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K) v₀))) :
    IsOrientable n K :=
  isOrientable_of_polygon_walkMonodromy_eq_zero hK o hconn γ hgen
    ((orientationCocycle hK o).walkMonodromy_eq_zero_of_homotopic_refl γ hnull)

open Classical in
theorem isOrientable_of_forall_nullHomotopic_walk
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Preconnected)
    (hnull : ∀ (u : (barycentricSubdivision K).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision K)).Walk u u),
      (walkPath p).Homotopic (Path.refl (vertexPoint (barycentricSubdivision K) u))) :
    IsOrientable n K :=
  isOrientable_of_forall_walkMonodromy_eq_zero hK o hconn fun u p =>
    (orientationCocycle hK o).walkMonodromy_eq_zero_of_homotopic_refl p (hnull u p)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ContractiblePolygonOrientation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AmbientPolygonOrientation.lean ======
section


namespace DifferentialGeometry.Topology.PiecewiseLinear

open SimpleGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : Geometry.SimplicialComplex ℝ E}

open Classical in
def edgeGraphHom (hLK : L.faces ⊆ K.faces) :
    SimplicialComplex.edgeGraph L →g SimplicialComplex.edgeGraph K where
  toFun v := ⟨(v : E), hLK v.2⟩
  map_rel' h :=
    ⟨fun he => h.1 (Subtype.ext (congrArg (fun z : K.vertices => (z : E)) he)), hLK h.2⟩

open Classical in
theorem edgeGraphHom_apply (hLK : L.faces ⊆ K.faces) (v : L.vertices) :
    ((edgeGraphHom hLK v : K.vertices) : E) = (v : E) := rfl

open Classical in
theorem walkMonodromy_ofLe (ε : SimplicialBoolCocycle K) (hLK : L.faces ⊆ K.faces)
    {u w : L.vertices} (p : (SimplicialComplex.edgeGraph L).Walk u w) :
    (ε.ofLe hLK).walkMonodromy p = ε.walkMonodromy (p.map (edgeGraphHom hLK)) := by
  induction p with
  | nil => rw [Walk.map_nil, (ε.ofLe hLK).walkMonodromy_nil, ε.walkMonodromy_nil]
  | cons h q ih =>
      rw [Walk.map_cons, (ε.ofLe hLK).walkMonodromy_cons, ε.walkMonodromy_cons, ih]
      rfl

variable [FiniteDimensional ℝ E] [Finite K.faces] [Finite L.faces] {n : ℕ}

local instance finite_faceStarComplex_faces_ambientPolygon
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces] (s : Finset E) :
    Finite (faceStarComplex M s).faces := (faceStarComplex_faces_finite M s).to_subtype

open Classical in
theorem isOrientable_of_ambient_nullHomotopic_polygon (hLK : L.faces ⊆ K.faces)
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hL : IsCombinatorialManifoldWithBoundary n L)
    (o : ∀ s ∈ K.faces, CoherentOrientation n (faceStarComplex K s))
    (hconn : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Preconnected)
    {v₀ : (barycentricSubdivision L).vertices}
    (γ : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk v₀ v₀)
    (hgen : ∀ (u : (barycentricSubdivision L).vertices)
      (p : (SimplicialComplex.edgeGraph (barycentricSubdivision L)).Walk u u),
      ((orientationCocycle hK o).ofLe
          (barycentricSubdivision_faces_subset hLK)).walkMonodromy p = 0 ∨
        ((orientationCocycle hK o).ofLe
            (barycentricSubdivision_faces_subset hLK)).walkMonodromy p =
          ((orientationCocycle hK o).ofLe
            (barycentricSubdivision_faces_subset hLK)).walkMonodromy γ)
    (hnull : (walkPath (γ.map (edgeGraphHom (barycentricSubdivision_faces_subset hLK)))).Homotopic
      (Path.refl (vertexPoint (barycentricSubdivision K)
        (edgeGraphHom (barycentricSubdivision_faces_subset hLK) v₀)))) :
    IsOrientable n L := by
  refine isOrientable_of_isCoboundary_ofLe hLK hK hL o ?_
  refine ((orientationCocycle hK o).ofLe
    (barycentricSubdivision_faces_subset hLK)).isCoboundary_of_walkMonodromy_generated
      hconn γ hgen ?_
  rw [walkMonodromy_ofLe]
  exact (orientationCocycle hK o).walkMonodromy_eq_zero_of_homotopic_refl _ hnull

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AmbientPolygonOrientation.lean ======
