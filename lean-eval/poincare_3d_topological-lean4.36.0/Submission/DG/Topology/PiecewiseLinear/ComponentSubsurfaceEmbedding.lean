-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/ComponentSubsurfaceEmbedding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ComponentPartitionEquivalence
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.TorusSubsurfaceEmbedding
import Submission.DG.Topology.PiecewiseLinear.CircleCappingComponentInvariants

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphComponents.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsPLHomeomorphOn.exists_component_equiv
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (Q : Geometry.SimplicialComplex ℝ F) {f : E → F}
    (hf : IsPLHomeomorphOn f K.space Q.space) :
    ∃ e : ConnectedComponents K.space ≃ ConnectedComponents Q.space,
      ∀ c, IsPLHomeomorphOn f (connectedComponentComplex K c).space
        (connectedComponentComplex Q (e c)).space := by
  let _ : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let B := fun c => (connectedComponentComplex K c).space
  have hBsub (c : ConnectedComponents K.space) : B c ⊆ K.space :=
    (subset_iUnion B c).trans (iUnion_connectedComponentComplex_space K).subset
  have hfB (c : ConnectedComponents K.space) : IsPLHomeomorphOn f (B c) (f '' B c) :=
    hf.restrict (isPolyhedron_space (connectedComponentComplex K c)) (hBsub c)
  have hconn (c : ConnectedComponents K.space) : IsConnected (f '' B c) :=
    (isConnected_connectedComponentComplex_space K c).image f
      (hfB c).isPiecewiseAffineOn.continuousOn
  have hclosed (c : ConnectedComponents K.space) : IsClosed (f '' B c) :=
    ((isPolyhedron_space (connectedComponentComplex K c)).image_of_isPiecewiseAffineOn
      (hfB c).isPiecewiseAffineOn (hfB c).bijOn.injOn).isClosed
  have hdis : Pairwise fun c d => Disjoint (f '' B c) (f '' B d) := by
    intro c d hcd
    apply disjoint_left.mpr
    rintro y ⟨z, hz, hzy⟩ ⟨w, hw, hwy⟩
    have hzw := hf.bijOn.injOn (hBsub c hz) (hBsub d hw) (hzy.trans hwy.symm)
    exact disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space K hcd)
      hz (hzw.symm ▸ hw)
  have hcover : Q.space = ⋃ c, f '' B c := by
    calc Q.space = f '' K.space := hf.image_eq.symm
      _ = f '' (⋃ c, B c) := congrArg (fun P : Set E => f '' P)
        (iUnion_connectedComponentComplex_space K).symm
      _ = ⋃ c, f '' B c := by rw [image_iUnion]
  obtain ⟨e, he⟩ := exists_equiv_connectedComponents_of_finite_partition Q
    (fun c => f '' B c) hconn hclosed hdis hcover
  refine ⟨e, fun c => ?_⟩
  rw [he c]
  exact hfB c

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ComponentSubsurfaceEmbedding.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def HasEssentialBoundaryPLEmbeddings [DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) (T : Set E3) : Prop :=
  ∀ (c : ConnectedComponents K.space) (H : Set E3), IsPLSphere 1 H →
    H ⊆ (boundaryComplex 2 (connectedComponentComplex K c)).space → ¬ boundsDiskIn H T →
      HasBoundaryFixedPLEmbedding 2 (connectedComponentComplex K c) T

theorem HasEssentialBoundaryPLEmbeddings.of_subset [DecidableEq E3]
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] {T : Set E3} (hKT : K.space ⊆ T) :
    HasEssentialBoundaryPLEmbeddings K T := by
  intro c _ _ _ _
  let _ : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  apply HasBoundaryFixedPLEmbedding.of_subset 2
  exact ((subset_iUnion (fun d => (connectedComponentComplex K d).space) c).trans
    (iUnion_connectedComponentComplex_space K).subset).trans hKT

theorem HasEssentialBoundaryPLEmbeddings.of_isPLHomeomorphOn [d : DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {T : Set E3}
    (h : HasEssentialBoundaryPLEmbeddings K T) {f : E3 → E3}
    (hf : IsPLHomeomorphOn f K.space Q.space) (hfix : EqOn f id (boundaryComplex 2 K).space) :
    HasEssentialBoundaryPLEmbeddings Q T := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  obtain ⟨e, he⟩ := hf.exists_component_equiv K Q
  intro q H hH hHQ hess
  obtain ⟨c, rfl⟩ := e.surjective q
  have hfixed : EqOn f id (boundaryComplex 2 (connectedComponentComplex K c)).space := by
    rw [boundaryComplex_space_connectedComponentComplex]
    exact hfix.mono inter_subset_left
  have hbd : (boundaryComplex 2 (connectedComponentComplex Q (e c))).space =
      (boundaryComplex 2 (connectedComponentComplex K c)).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn (connectedComponentComplex K c)
      (connectedComponentComplex Q (e c)) (hK.connectedComponentComplex c) (he c)]
    simpa only [image_id] using hfixed.image_eq
  exact (h c H hH (hHQ.trans hbd.subset) hess).of_isPLHomeomorphOn (he c) hbd hfixed

theorem HasEssentialBoundaryPLEmbeddings.of_circle_capping [d : DecidableEq E3]
    (K Q : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite Q.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q) {T Θ : Set E3} (hΘ : IsPLTorus Θ)
    (h : HasEssentialBoundaryPLEmbeddings K Θ)
    (hcap : IsCircleCapping K.space Q.space T (boundaryComplex 2 K).space)
    (hnull : ∀ (c : ConnectedComponents K.space) (G : Set E3),
      G ∈ traceCircles (connectedComponentComplex K c).space T →
        boundsDiskIn G T → boundsDiskIn G Θ) : HasEssentialBoundaryPLEmbeddings Q Θ := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  let _ (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  let _ (c : ConnectedComponents Q.space) : Finite (connectedComponentComplex Q c).faces :=
    (connectedComponentComplex_faces_finite Q c).to_subtype
  obtain ⟨c₀, e, hcap₀, hother, -, -⟩ := hcap.exists_component_capping K Q
  intro q H hH hHQ hess
  obtain ⟨c, rfl⟩ := e.surjective q
  by_cases hc : c = c₀
  · subst c
    have hcapC : IsCircleCapping (connectedComponentComplex K c₀).space
        (connectedComponentComplex Q (e c₀)).space T
        (boundaryComplex 2 (connectedComponentComplex K c₀)).space := by
      rw [boundaryComplex_space_connectedComponentComplex]
      exact hcap₀
    obtain ⟨Δ, r, f, -, -, -, -, -, -, -, hbd⟩ :=
      hcapC.exists_boundary_preserving_map (connectedComponentComplex K c₀)
        (connectedComponentComplex Q (e c₀)) (hK.connectedComponentComplex c₀)
    have hHK : H ⊆ (boundaryComplex 2 (connectedComponentComplex K c₀)).space :=
      fun x hx => (hbd.subset (hHQ hx)).1
    exact (h c₀ H hH hHK hess).of_circle_capping (connectedComponentComplex K c₀)
      (connectedComponentComplex Q (e c₀)) (hK.connectedComponentComplex c₀)
      (isConnected_connectedComponentComplex_space K c₀) (hQ.connectedComponentComplex (e c₀))
      (isConnected_connectedComponentComplex_space Q (e c₀)) hΘ hcapC (hnull c₀) hH hHQ hess
  · obtain ⟨f, hf, hfix⟩ := hother c hc
    have hfixed : EqOn f id (boundaryComplex 2 (connectedComponentComplex K c)).space := by
      rw [boundaryComplex_space_connectedComponentComplex]
      exact hfix
    have hbd : (boundaryComplex 2 (connectedComponentComplex Q (e c))).space =
        (boundaryComplex 2 (connectedComponentComplex K c)).space := by
      rw [boundaryComplex_space_of_isPLHomeomorphOn (connectedComponentComplex K c)
        (connectedComponentComplex Q (e c)) (hK.connectedComponentComplex c) hf]
      simpa only [image_id] using hfixed.image_eq
    exact (h c H hH (hHQ.trans hbd.subset) hess).of_isPLHomeomorphOn hf hbd hfixed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ComponentSubsurfaceEmbedding.lean ======
