-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Attachment/Reparametrization.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapCollaredQuotientGluing.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapCoreTubeGluing.lean, DifferentialGeometry/Topology/ThreeManifold/CoreBandGluing.lean, DifferentialGeometry/Topology/ThreeManifold/CappedCoreBandGluing.lean, DifferentialGeometry/Topology/ThreeManifold/CappedCoreCylinderGluing.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Quotient
import Submission.DG.Topology.Attachment.Basic
import Submission.DG.Topology.ThreeManifold.PartialRealizationAnalytic
import Submission.DG.Topology.ThreeManifold.CutCapUncutCappingRealization
import Submission.DG.Topology.ThreeManifold.PartialRealizationStepQuotient
import Submission.DG.Topology.ThreeManifold.CutCapGraphSumLocalization
import Submission.DG.Topology.ThreeManifold.CutCapMarkedGraphBridge
import Submission.DG.Topology.Attachment.Union
import Submission.DG.Topology.Manifold.Orientation
import Submission.DG.Topology.ThreeManifold.CapBoundaryCylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Attachment/Reparametrization.lean ======
section


set_option autoImplicit false

namespace DifferentialGeometry.Topology

universe u v w t

variable {A : Type u} {A' : Type v} {B : Type w} {X : Type t}

theorem adjunctionRel_comp_equiv (i : A → B) (φ : A → X) (e : A' ≃ A) (x y : B ⊕ X) :
    adjunctionRel (i ∘ e) (φ ∘ e) x y ↔ adjunctionRel i φ x y := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨e a, h⟩
  · rintro ⟨a, h⟩
    refine ⟨e.symm a, ?_⟩
    simpa only [Function.comp_apply, e.apply_symm_apply] using h

variable [TopologicalSpace B] [TopologicalSpace X]

def adjunctionHomeomorphOfBoundaryEquiv (i : A → B) (φ : A → X) (e : A' ≃ A) :
    AdjunctionSpace (i ∘ e) (φ ∘ e) ≃ₜ AdjunctionSpace i φ :=
  Homeomorph.Quot.congrRight (adjunctionRel_comp_equiv i φ e)

@[simp] theorem adjunctionHomeomorphOfBoundaryEquiv_cell
    (i : A → B) (φ : A → X) (e : A' ≃ A) (b : B) :
    adjunctionHomeomorphOfBoundaryEquiv i φ e (adjunctionCell (i ∘ e) (φ ∘ e) b) =
      adjunctionCell i φ b := rfl

@[simp] theorem adjunctionHomeomorphOfBoundaryEquiv_lower
    (i : A → B) (φ : A → X) (e : A' ≃ A) (x : X) :
    adjunctionHomeomorphOfBoundaryEquiv i φ e (adjunctionLower (i := i ∘ e) (φ ∘ e) x) =
      adjunctionLower (i := i) φ x := rfl

variable {B' : Type*} [TopologicalSpace B']

def adjunctionHomeomorphOfCellEquiv (i : A → B) (φ : A → X) (h : B ≃ₜ B') :
    AdjunctionSpace i φ ≃ₜ AdjunctionSpace (h ∘ i) φ :=
  Homeomorph.Quot.congr (h.sumCongr (Homeomorph.refl X)) (fun x y => by
    cases x <;> cases y <;> simp [adjunctionRel, Homeomorph.sumCongr, h.injective.eq_iff])

@[simp] theorem adjunctionHomeomorphOfCellEquiv_cell
    (i : A → B) (φ : A → X) (h : B ≃ₜ B') (b : B) :
    adjunctionHomeomorphOfCellEquiv i φ h (adjunctionCell i φ b) =
      adjunctionCell (h ∘ i) φ (h b) := rfl

@[simp] theorem adjunctionHomeomorphOfCellEquiv_lower
    (i : A → B) (φ : A → X) (h : B ≃ₜ B') (x : X) :
    adjunctionHomeomorphOfCellEquiv i φ h (adjunctionLower (i := i) φ x) =
      adjunctionLower (i := h ∘ i) φ x := rfl

@[simp] theorem adjunctionHomeomorphOfCellEquiv_symm_cell
    (i : A → B) (φ : A → X) (h : B ≃ₜ B') (b : B') :
    (adjunctionHomeomorphOfCellEquiv i φ h).symm (adjunctionCell (h ∘ i) φ b) =
      adjunctionCell i φ (h.symm b) := rfl

@[simp] theorem adjunctionHomeomorphOfCellEquiv_symm_lower
    (i : A → B) (φ : A → X) (h : B ≃ₜ B') (x : X) :
    (adjunctionHomeomorphOfCellEquiv i φ h).symm (adjunctionLower (i := h ∘ i) φ x) =
      adjunctionLower (i := i) φ x := rfl

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Attachment/Reparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapCollaredQuotientGluing.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

structure CutComponentCollaredQuotientRealization : Prop where
  quotient : ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∃ N : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold N.toClosedOrientedManifold)

theorem cutComponentCollaredQuotientRealization_of_self :
    E.CutComponentCollaredQuotientRealization :=
  ⟨fun C _ => ⟨M.component C, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩⟩

theorem cutComponentCollaredQuotientRealization_of_cutComponentGluing :
    E.cutComponentGluing → E.CutComponentCollaredQuotientRealization :=
  fun _ => E.cutComponentCollaredQuotientRealization_of_self

theorem not_collaredQuotientRealization_determines_blockLength :
    ¬ (∀ (N : ConnectedClosedOrientedManifold.{u} 3)
      (K K' : List (ConnectedClosedOrientedManifold.{u} 3)),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        N.toClosedOrientedManifold (finiteConnectedSum K).toClosedOrientedManifold) →
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        N.toClosedOrientedManifold (finiteConnectedSum K').toClosedOrientedManifold) →
      K.length = K'.length) := by
  intro h
  have hlen := h standardThreeSphereLift.{u} [standardThreeSphereLift.{u}] []
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
  simp only [List.length_singleton, List.length_nil] at hlen
  exact absurd hlen (by decide)

structure CutComponentSingleTubeCollaredQuotientGluing : Prop where
  quotient : ∀ (C : ConnectedComponents M.Carrier), (E.cutIndices C).card = 1 →
    ∃ (N : ConnectedClosedOrientedManifold.{u} 3)
      (K : List (ConnectedClosedOrientedManifold.{u} 3)),
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold N.toClosedOrientedManifold) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        N.toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold)

theorem cutComponentSingleTubeGluing_of_cutComponentSingleTubeCollaredQuotientGluing
    (h : E.CutComponentSingleTubeCollaredQuotientGluing) :
    E.cutComponentSingleTubeGluing := by
  intro C hcard
  obtain ⟨N, K, hKfac, ⟨ρ₁⟩, ⟨ρ₂⟩⟩ := h.quotient C hcard
  exact ⟨K, hKfac, ⟨ρ₁.trans ρ₂⟩⟩

structure CutComponentCollaredQuotientGluing : Prop where
  quotient : ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3)), E.CompleteEnumeration C L →
      ∃ (N : ConnectedClosedOrientedManifold.{u} 3)
        (K : List (ConnectedClosedOrientedManifold.{u} 3)),
        (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold N.toClosedOrientedManifold) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          N.toClosedOrientedManifold (finiteConnectedSum (L ++ K)).toClosedOrientedManifold)

theorem cutComponentGluing_of_cutComponentCollaredQuotientGluing
    (h : E.CutComponentCollaredQuotientGluing) : E.cutComponentGluing := by
  intro C hC L hL
  obtain ⟨N, K, hKfac, ⟨ρ₁⟩, ⟨ρ₂⟩⟩ := h.quotient C hC L hL
  exact ⟨K, hKfac, ⟨ρ₁.trans ρ₂⟩⟩

theorem cutComponentCollaredQuotientGluing_of_cutComponentGluing
    (h : E.cutComponentGluing) : E.CutComponentCollaredQuotientGluing := by
  refine ⟨fun C hC L hL => ?_⟩
  obtain ⟨K, hKfac, ⟨ρ⟩⟩ := h C hC L hL
  exact ⟨M.component C, K, hKfac,
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩, ⟨ρ⟩⟩

theorem cutComponentGluing_iff_cutComponentCollaredQuotientGluing :
    E.cutComponentGluing ↔ E.CutComponentCollaredQuotientGluing :=
  ⟨E.cutComponentCollaredQuotientGluing_of_cutComponentGluing,
    E.cutComponentGluing_of_cutComponentCollaredQuotientGluing⟩

theorem cutComponentSingleTubeCollaredQuotientGluing_of_cutComponentCollaredQuotientGluing
    (h : E.CutComponentCollaredQuotientGluing) :
    E.CutComponentSingleTubeCollaredQuotientGluing := by
  refine ⟨fun C hcard => ?_⟩
  have hC : E.cutIndices C ≠ ∅ := by
    rintro h0
    rw [h0] at hcard
    simp at hcard
  exact h.quotient C hC (E.canonicalEnumeration C)
    (E.completeEnumeration_canonicalEnumeration C)

theorem cutComponentSingleTubeCollaredQuotientGluing_of_cutComponentGluing
    (h : E.cutComponentGluing) : E.CutComponentSingleTubeCollaredQuotientGluing :=
  E.cutComponentSingleTubeCollaredQuotientGluing_of_cutComponentCollaredQuotientGluing
    (E.cutComponentCollaredQuotientGluing_of_cutComponentGluing h)

theorem cutComponentGluing_of_cutComponentSingleTubeCollaredQuotientGluing_of_subsingleton_index
    [Subsingleton E.tubes.Index] (h : E.CutComponentSingleTubeCollaredQuotientGluing) :
    E.cutComponentGluing :=
  E.cutComponentGluing_of_cutComponentSingleTubeGluing_of_subsingleton_index
    (E.cutComponentSingleTubeGluing_of_cutComponentSingleTubeCollaredQuotientGluing h)

theorem cutComponentCollaredQuotientGluing_of_isEmpty_index [IsEmpty E.tubes.Index] :
    E.CutComponentCollaredQuotientGluing :=
  E.cutComponentCollaredQuotientGluing_of_cutComponentGluing
    (E.cutComponentGluing_of_forall_cutIndices_eq_empty fun C =>
      E.cutIndices_eq_empty_of_isEmpty_index C)

theorem cutComponentSingleTubeCollaredQuotientGluing_of_isEmpty_index
    [IsEmpty E.tubes.Index] : E.CutComponentSingleTubeCollaredQuotientGluing :=
  E.cutComponentSingleTubeCollaredQuotientGluing_of_cutComponentCollaredQuotientGluing
    E.cutComponentCollaredQuotientGluing_of_isEmpty_index

structure CutComponentCollaredQuotientGluingBridge where
  graph : MarkedManifoldGraph.{u}
  zFactor : ConnectedClosedOrientedManifold.{u} 3
  zFactor_sphere : isSphereTwoTimesCircleFactor zFactor
  realized : PartialRealization graph Finset.univ
  realized_blockInvariant : realized.IsBlockInvariant zFactor
  vertexOf : ConnectedComponents M.Carrier → graph.Vertex
  blockEnumeration : ∀ C : ConnectedComponents M.Carrier,
    E.CompleteEnumeration C (graph.vertexBlockList Finset.univ (vertexOf C))
  componentDiffeo : ∀ (C : ConnectedComponents M.Carrier)
    (y : graph.puncturedCarrier Finset.univ (vertexOf C)),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (realized.realization.component
          (ConnectedComponents.mk (realized.vertexPiece (vertexOf C) y))).toClosedOrientedManifold)

theorem cutComponentCollaredQuotientGluing_of_cutComponentCollaredQuotientGluingBridge
    (h : E.CutComponentCollaredQuotientGluingBridge) :
    E.CutComponentCollaredQuotientGluing := by
  obtain ⟨b, -, hb⟩ := h.realized_blockInvariant.2.1
  refine ⟨fun C _ L hL => ?_⟩
  obtain ⟨y⟩ := MarkedManifoldGraph.nonempty_puncturedCarrier h.graph Finset.univ (h.vertexOf C)
  refine ⟨h.realized.realization.component
      (ConnectedComponents.mk (h.realized.vertexPiece (h.vertexOf C) y)),
    List.replicate (b (h.vertexOf C)) h.zFactor, ?_, h.componentDiffeo C y, ?_⟩
  · intro F hF
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
    exact h.zFactor_sphere
  · obtain ⟨ρ₂⟩ := hb (h.vertexOf C) y
    obtain ⟨ρ₃⟩ := finiteConnectedSum_perm
      ((E.completeEnumeration_perm (h.blockEnumeration C) hL).append_right
        (List.replicate (b (h.vertexOf C)) h.zFactor))
    exact ⟨ρ₂.trans ρ₃⟩

theorem cutComponentGluing_of_cutComponentCollaredQuotientGluingBridge
    (h : E.CutComponentCollaredQuotientGluingBridge) : E.cutComponentGluing :=
  E.cutComponentGluing_of_cutComponentCollaredQuotientGluing
    (E.cutComponentCollaredQuotientGluing_of_cutComponentCollaredQuotientGluingBridge h)

def cutComponentCollaredQuotientGluingBridgeOfSeamEquation
    (graph : MarkedManifoldGraph.{u}) (zFactor : ConnectedClosedOrientedManifold.{u} 3)
    (zFactor_sphere : isSphereTwoTimesCircleFactor zFactor)
    (realized : PartialRealization graph Finset.univ)
    {e : graph.Edge} (he : e ∈ (Finset.univ : Finset graph.Edge))
    (hcover : realized.FlagCovered e) (hseam : realized.SeamEquation e he)
    (hcorr : realized.componentCorrespondence) (hpres : realized.HasBlockPresentation zFactor)
    (vertexOf : ConnectedComponents M.Carrier → graph.Vertex)
    (blockEnumeration : ∀ C : ConnectedComponents M.Carrier,
      E.CompleteEnumeration C (graph.vertexBlockList Finset.univ (vertexOf C)))
    (componentDiffeo : ∀ (C : ConnectedComponents M.Carrier)
      (y : graph.puncturedCarrier Finset.univ (vertexOf C)),
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (realized.realization.component
            (ConnectedComponents.mk (realized.vertexPiece (vertexOf C) y))).toClosedOrientedManifold)) :
    E.CutComponentCollaredQuotientGluingBridge :=
  ⟨graph, zFactor, zFactor_sphere, realized,
    PartialRealization.isBlockInvariant_of_flagCovered_of_seamEquation he hcover hseam hcorr hpres,
    vertexOf, blockEnumeration, componentDiffeo⟩

theorem cutComponentGluing_of_seamData
    (graph : MarkedManifoldGraph.{u}) (zFactor : ConnectedClosedOrientedManifold.{u} 3)
    (zFactor_sphere : isSphereTwoTimesCircleFactor zFactor)
    (realized : PartialRealization graph Finset.univ)
    {e : graph.Edge} (he : e ∈ (Finset.univ : Finset graph.Edge))
    (hcover : realized.FlagCovered e) (hseam : realized.SeamEquation e he)
    (hcorr : realized.componentCorrespondence) (hpres : realized.HasBlockPresentation zFactor)
    (vertexOf : ConnectedComponents M.Carrier → graph.Vertex)
    (blockEnumeration : ∀ C : ConnectedComponents M.Carrier,
      E.CompleteEnumeration C (graph.vertexBlockList Finset.univ (vertexOf C)))
    (componentDiffeo : ∀ (C : ConnectedComponents M.Carrier)
      (y : graph.puncturedCarrier Finset.univ (vertexOf C)),
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (realized.realization.component
            (ConnectedComponents.mk (realized.vertexPiece (vertexOf C) y))).toClosedOrientedManifold)) :
    E.cutComponentGluing :=
  E.cutComponentGluing_of_cutComponentCollaredQuotientGluingBridge
    (E.cutComponentCollaredQuotientGluingBridgeOfSeamEquation graph zFactor zFactor_sphere
      realized he hcover hseam hcorr hpres vertexOf blockEnumeration componentDiffeo)

theorem componentConnectedSumDecomposition_of_cutComponentCollaredQuotientGluingBridge
    (h : E.CutComponentCollaredQuotientGluingBridge) (hcount : E.cutCapSummandCountDetermined) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    E.noTubeRealization (E.cutComponentGluing_of_cutComponentCollaredQuotientGluingBridge h) hcount

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapCollaredQuotientGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapCoreTubeGluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Tube" => S2 × Set.Icc (-2 : ℝ) 2

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

namespace SphericalTubeSystem

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

def tubeImage (a : T.Index) : Set M.Carrier := range (T.tube a)

def tubeRange : Set M.Carrier := ⋃ a, T.tubeImage a

theorem mem_tubeRange {x : M.Carrier} :
    x ∈ T.tubeRange ↔ ∃ (a : T.Index) (z : Tube), T.tube a z = x := by
  simp only [tubeRange, tubeImage, mem_iUnion, mem_range]

theorem removedBand_subset_tubeImage (a : T.Index) : T.removedBand a ⊆ T.tubeImage a := by
  rintro x ⟨z, -, rfl⟩
  exact mem_range_self _

theorem removedBand_subset_tubeRange (a : T.Index) : T.removedBand a ⊆ T.tubeRange :=
  (T.removedBand_subset_tubeImage a).trans (subset_iUnion T.tubeImage a)

theorem core_union_tubeRange : T.core ∪ T.tubeRange = univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ T.core
  · exact Or.inl hx
  · have hx' : x ∈ ⋃ a, T.removedBand a := by
      simpa only [SphericalTubeSystem.core, mem_compl_iff, not_not] using hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
    exact Or.inr (T.removedBand_subset_tubeRange a ha)

theorem one_le_abs_of_notMem_removedBand {a : T.Index} {z : Tube}
    (hz : T.tube a z ∉ T.removedBand a) : 1 ≤ |(z.2 : ℝ)| := by
  by_contra h
  have habs : |(z.2 : ℝ)| < 1 := not_le.mp h
  rw [abs_lt] at habs
  exact hz ⟨z, habs, rfl⟩

theorem abs_lt_one_of_mem_removedBand {a : T.Index} {z : Tube}
    (hz : T.tube a z ∈ T.removedBand a) : |(z.2 : ℝ)| < 1 := by
  obtain ⟨z', hz', heq⟩ := hz
  have hzz : z' = z := (T.smooth a).isEmbedding.injective heq
  subst hzz
  rw [abs_lt]
  exact hz'

theorem mem_core_iff (x : M.Carrier) :
    x ∈ T.core ↔ ∀ (a : T.Index) (z : Tube), T.tube a z = x → 1 ≤ |(z.2 : ℝ)| := by
  constructor
  · intro hx a z hz
    by_contra h
    have habs : |(z.2 : ℝ)| < 1 := not_le.mp h
    rw [abs_lt] at habs
    exact hx (mem_iUnion.mpr ⟨a, ⟨z, habs, hz⟩⟩)
  · intro hx
    rw [SphericalTubeSystem.core, mem_compl_iff, mem_iUnion]
    rintro ⟨a, z, hz, heq⟩
    have h1 := hx a z heq
    have habs : |(z.2 : ℝ)| < 1 := by
      rw [abs_lt]
      exact hz
    linarith

theorem core_inter_tubeImage (a : T.Index) :
    T.core ∩ T.tubeImage a = T.tube a '' {z : Tube | 1 ≤ |(z.2 : ℝ)|} := by
  ext x
  constructor
  · rintro ⟨hx, z, rfl⟩
    exact ⟨z, (T.mem_core_iff _).mp hx a z rfl, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(T.mem_core_iff _).mpr ?_, mem_range_self _⟩
    intro b w hw
    by_cases hb : b = a
    · rw [hb] at hw
      rw [(T.smooth a).isEmbedding.injective hw]
      exact hz
    · exact (Set.disjoint_left.mp (T.disjoint hb) (mem_range_self w)
        (hw ▸ mem_range_self z)).elim

theorem boundaryLevel_abs_one (b : Bool) :
    1 ≤ |((SphericalTubeSystem.boundaryLevel b : Set.Icc (-2 : ℝ) 2) : ℝ)| := by
  cases b <;> norm_num [SphericalTubeSystem.boundaryLevel]

theorem boundaryLevel_mem_band (b : Bool) :
    -1 ≤ ((SphericalTubeSystem.boundaryLevel b : Set.Icc (-2 : ℝ) 2) : ℝ) ∧
      ((SphericalTubeSystem.boundaryLevel b : Set.Icc (-2 : ℝ) 2) : ℝ) ≤ 1 := by
  cases b <;> norm_num [SphericalTubeSystem.boundaryLevel]

theorem boundarySphere_mem_tubeImage (b : T.Boundary) (z : S2) :
    T.boundarySphere b z ∈ T.tubeImage b.1 :=
  mem_range_self _

theorem boundarySphere_subset_core_tubeImage (b : T.Boundary) :
    range (T.boundarySphere b) ⊆ T.core ∩ T.tubeImage b.1 := by
  rintro x ⟨z, rfl⟩
  exact ⟨T.boundarySphere_mem_core b z, T.boundarySphere_mem_tubeImage b z⟩

def band (a : T.Index) : Set M.Carrier :=
  T.tube a '' {z : Tube | -1 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 1}

def bandRange : Set M.Carrier := ⋃ a, T.band a

theorem band_subset_tubeImage (a : T.Index) : T.band a ⊆ T.tubeImage a := by
  rintro x ⟨z, -, rfl⟩
  exact mem_range_self _

theorem removedBand_subset_band (a : T.Index) : T.removedBand a ⊆ T.band a := by
  rintro x ⟨z, hz, rfl⟩
  exact ⟨z, ⟨le_of_lt hz.1, le_of_lt hz.2⟩, rfl⟩

theorem band_subset_tubeRange (a : T.Index) : T.band a ⊆ T.tubeRange :=
  (T.band_subset_tubeImage a).trans (subset_iUnion T.tubeImage a)

theorem core_union_bandRange : T.core ∪ T.bandRange = univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ T.core
  · exact Or.inl hx
  · have hx' : x ∈ ⋃ a, T.removedBand a := by
      simpa only [SphericalTubeSystem.core, mem_compl_iff, not_not] using hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx'
    exact Or.inr (mem_iUnion.mpr ⟨a, T.removedBand_subset_band a ha⟩)

theorem eq_boundaryLevel_of_mem_band_of_mem_core {a : T.Index} {z : Tube}
    (hband : -1 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 1) (hcore : T.tube a z ∈ T.core) :
    (z.2 : ℝ) = -1 ∨ (z.2 : ℝ) = 1 := by
  have h1 : 1 ≤ |(z.2 : ℝ)| := (T.mem_core_iff _).mp hcore a z rfl
  have h2 : |(z.2 : ℝ)| ≤ 1 := abs_le.mpr hband
  have h3 : |(z.2 : ℝ)| = 1 := le_antisymm h2 h1
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h3 with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem boundarySphere_mem_band (a : T.Index) (b : Bool) (z : S2) :
    T.boundarySphere (a, b) z ∈ T.band a :=
  ⟨(z, SphericalTubeSystem.boundaryLevel b),
    SphericalTubeSystem.boundaryLevel_mem_band b,
    rfl⟩

theorem core_inter_band (a : T.Index) :
    T.core ∩ T.band a =
      range (T.boundarySphere (a, false)) ∪ range (T.boundarySphere (a, true)) := by
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    rcases T.eq_boundaryLevel_of_mem_band_of_mem_core hz hx with h | h
    · refine Or.inl ⟨z.1, ?_⟩
      have hzT : z = (z.1, SphericalTubeSystem.boundaryLevel false) :=
        Prod.ext rfl (Subtype.ext (by simpa [SphericalTubeSystem.boundaryLevel] using h))
      rw [SphericalTubeSystem.boundarySphere, ContinuousMap.comp_apply]
      exact (congrArg (T.tube a) hzT).symm
    · refine Or.inr ⟨z.1, ?_⟩
      have hzT : z = (z.1, SphericalTubeSystem.boundaryLevel true) :=
        Prod.ext rfl (Subtype.ext (by simpa [SphericalTubeSystem.boundaryLevel] using h))
      rw [SphericalTubeSystem.boundarySphere, ContinuousMap.comp_apply]
      exact (congrArg (T.tube a) hzT).symm
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨T.boundarySphere_mem_core (a, false) z, T.boundarySphere_mem_band a false z⟩
    · exact ⟨T.boundarySphere_mem_core (a, true) z, T.boundarySphere_mem_band a true z⟩

theorem core_inter_bandRange : T.core ∩ T.bandRange = ⋃ b : T.Boundary, range (T.boundarySphere b) := by
  rw [bandRange, Set.inter_iUnion]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, hx⟩
    rw [core_inter_band] at hx
    rcases hx with hx | hx
    · exact ⟨(a, false), hx⟩
    · exact ⟨(a, true), hx⟩
  · rintro ⟨b, hx⟩
    obtain ⟨a, side⟩ := b
    refine ⟨a, ?_⟩
    rw [core_inter_band]
    cases side
    · exact Or.inl hx
    · exact Or.inr hx

end SphericalTubeSystem

namespace SphericalCapping

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem iUnion_range_cap_eq_iUnion_index :
    (⋃ b : T.Boundary, range (C.cap b)) =
      ⋃ a : T.Index, (range (C.cap (a, false)) ∪ range (C.cap (a, true))) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨⟨a, side⟩, h⟩
    cases side
    · exact ⟨a, Or.inl h⟩
    · exact ⟨a, Or.inr h⟩
  · rintro ⟨a, h | h⟩
    · exact ⟨(a, false), h⟩
    · exact ⟨(a, true), h⟩

theorem capRange_inter_coreRange (b : T.Boundary) :
    range (C.cap b) ∩ range C.coreInclusion =
      range (C.coreInclusion.comp (T.coreBoundarySphere b)) := by
  rw [Set.inter_comm]
  exact C.core_cap_intersection b

theorem capBoundaryRange_eq_coreBoundaryRange (b : T.Boundary) :
    range (fun z : S2 => C.cap b (sphereToClosedCell z)) =
      range (fun z : S2 => C.coreInclusion (T.coreBoundarySphere b z)) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(C.attaching b) z, (C.boundary_eq b z).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨(C.attaching b).symm w, ?_⟩
    change C.cap b (sphereToClosedCell ((C.attaching b).symm w)) =
      C.coreInclusion (T.coreBoundarySphere b w)
    rw [C.boundary_eq b ((C.attaching b).symm w), Diffeomorph.apply_symm_apply]

theorem capRange_subset_coreRange_union_capRange (b : T.Boundary) :
    range (C.cap b) ⊆ range C.coreInclusion ∪ ⋃ b' : T.Boundary, range (C.cap b') :=
  fun _ hx => Or.inr (mem_iUnion.mpr ⟨b, hx⟩)

def openCapRange (b : T.Boundary) : Set N.Carrier := range (C.cap b) \ range C.coreInclusion

theorem openCapRange_subset_capRange (b : T.Boundary) :
    C.openCapRange b ⊆ range (C.cap b) :=
  Set.sdiff_subset

theorem openCapRange_eq_capRange_diff_capBoundaryRange (b : T.Boundary) :
    C.openCapRange b = range (C.cap b) \
      range (fun z : S2 => C.cap b (sphereToClosedCell z)) := by
  have hboundary : range (fun z : S2 => C.cap b (sphereToClosedCell z)) =
      range (fun z : S2 => C.coreInclusion (T.coreBoundarySphere b z)) :=
    C.capBoundaryRange_eq_coreBoundaryRange b
  have hinter : range C.coreInclusion ∩ range (C.cap b) =
      range (fun z : S2 => C.coreInclusion (T.coreBoundarySphere b z)) := by
    simpa only [ContinuousMap.coe_comp, Function.comp_def] using C.core_cap_intersection b
  ext x
  rw [openCapRange, Set.mem_sdiff, Set.mem_sdiff, hboundary, ← hinter, Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 h3.1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 ⟨h3, h1⟩⟩

theorem iUnion_openCapRange_eq_compl_coreRange :
    (⋃ b : T.Boundary, C.openCapRange b) = (range C.coreInclusion)ᶜ := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨b, hb⟩
    rw [openCapRange, Set.mem_sdiff] at hb
    exact hb.2
  · intro hx
    have hxu : x ∈ range C.coreInclusion ∪ ⋃ b : T.Boundary, range (C.cap b) := by
      rw [C.exhaustive]
      trivial
    rcases hxu with h | h
    · exact absurd h hx
    · obtain ⟨b, hb⟩ := mem_iUnion.mp h
      exact ⟨b, by rw [openCapRange, Set.mem_sdiff]; exact ⟨hb, hx⟩⟩

theorem disjoint_coreRange_iUnion_openCapRange :
    Disjoint (range C.coreInclusion) (⋃ b : T.Boundary, C.openCapRange b) := by
  rw [C.iUnion_openCapRange_eq_compl_coreRange]
  exact Set.disjoint_left.mpr fun x hx hx' => hx' hx

theorem coreRange_union_iUnion_openCapRange_eq_univ :
    range C.coreInclusion ∪ (⋃ b : T.Boundary, C.openCapRange b) = univ := by
  rw [C.iUnion_openCapRange_eq_compl_coreRange, Set.union_compl_self]

theorem pairwiseDisjoint_openCapRange : Pairwise (Disjoint on C.openCapRange) := by
  intro b b' hne
  exact (C.cap_disjoint hne).mono (C.openCapRange_subset_capRange b)
    (C.openCapRange_subset_capRange b')

theorem capRange_subset_coreRange_union_openCapRange (b : T.Boundary) :
    range (C.cap b) ⊆ range C.coreInclusion ∪ ⋃ b' : T.Boundary, C.openCapRange b' := by
  rw [C.coreRange_union_iUnion_openCapRange_eq_univ]
  exact subset_univ _

theorem exists_openCapRange_of_notMem_coreRange {x : N.Carrier} (hx : x ∉ range C.coreInclusion) :
    ∃ b : T.Boundary, x ∈ C.openCapRange b := by
  have h : (⋃ b : T.Boundary, C.openCapRange b) = (range C.coreInclusion)ᶜ :=
    C.iUnion_openCapRange_eq_compl_coreRange
  exact mem_iUnion.mp (h ▸ hx)

end SphericalCapping

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

private theorem coe_transport_symm {v v' : ConnectedComponents E.capped.Carrier} (h : v = v')
    (y : (E.capped.component v').Carrier) :
    (h.symm ▸ y : (E.capped.component v).Carrier).val = y.val := by
  cases h
  rfl

private theorem coefficient_val_cutCapMarkedGraph (K : E.CutCapNeighborhoodFamily)
    (e : ULift.{u, 0} E.tubes.Index) (side : Bool) {v : ConnectedComponents E.capped.Carrier}
    (hv : (E.cutCapMarkedGraph K).endpoint e side = v)
    (y : ((E.cutCapMarkedGraph K).vertexManifold v).Carrier) :
    ((hv.symm ▸ y :
        ((E.cutCapMarkedGraph K).vertexManifold
          ((E.cutCapMarkedGraph K).endpoint e side)).Carrier)).val = y.val := by
  cases hv
  rfl

private theorem mem_range_flag_ball_cutCapMarkedGraph (K : E.CutCapNeighborhoodFamily)
    (e : ULift.{u, 0} E.tubes.Index) (side : Bool)
    (z : ((E.cutCapMarkedGraph K).vertexManifold
      ((E.cutCapMarkedGraph K).endpoint e side)).Carrier) :
    z ∈ range ((E.cutCapMarkedGraph K).flag e side).ball ↔
      z.val ∈ range (E.capping.cap (e.down, side)) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [E.cutCapMarkedGraph_flag_ball K e side x]
    exact mem_range_self _
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [E.cutCapMarkedGraph_flag_ball K e side x]
    exact Subtype.ext hx

private theorem mem_range_flag_ball_comp_sphereToClosedCell_cutCapMarkedGraph
    (K : E.CutCapNeighborhoodFamily) (e : ULift.{u, 0} E.tubes.Index) (side : Bool)
    (z : ((E.cutCapMarkedGraph K).vertexManifold
      ((E.cutCapMarkedGraph K).endpoint e side)).Carrier) :
    z ∈ range (((E.cutCapMarkedGraph K).flag e side).ball ∘ sphereToClosedCell) ↔
      z.val ∈ range (fun z' : S2 => E.capping.cap (e.down, side) (sphereToClosedCell z')) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by
      rw [← hx]
      exact (congrArg Subtype.val (E.cutCapMarkedGraph_flag_ball K e side
        (sphereToClosedCell x))).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext (by
      simpa only [Function.comp_apply, E.cutCapMarkedGraph_flag_ball K e side
        (sphereToClosedCell x), Subtype.coe_mk] using hx)⟩

private theorem mem_flagInterior_cutCapMarkedGraph (K : E.CutCapNeighborhoodFamily)
    (e : ULift.{u, 0} E.tubes.Index) (side : Bool)
    (z : ((E.cutCapMarkedGraph K).vertexManifold
      ((E.cutCapMarkedGraph K).endpoint e side)).Carrier) :
    z ∈ range ((E.cutCapMarkedGraph K).flag e side).ball \
        range (((E.cutCapMarkedGraph K).flag e side).ball ∘ sphereToClosedCell) ↔
      z.val ∈ E.capping.openCapRange (e.down, side) := by
  simp only [Set.mem_sdiff, mem_range_flag_ball_cutCapMarkedGraph E K e side z,
    mem_range_flag_ball_comp_sphereToClosedCell_cutCapMarkedGraph E K e side z,
    SphericalCapping.openCapRange_eq_capRange_diff_capBoundaryRange E.capping (e.down, side)]

theorem mem_removedBallSet_cutCapMarkedGraph_iff (K : E.CutCapNeighborhoodFamily)
    (S : Finset (ULift.{u, 0} E.tubes.Index)) (v : (E.cutCapMarkedGraph K).Vertex)
    (y : ((E.cutCapMarkedGraph K).vertexManifold v).Carrier) :
    y ∈ (E.cutCapMarkedGraph K).removedBallSet S v ↔
      ∃ (a : E.tubes.Index) (side : Bool), ULift.up a ∈ S ∧ y.val ∈ E.capping.openCapRange (a, side) := by
  constructor
  · rintro ⟨e, he, side, hv, hmem⟩
    have hmem1 : (hv.symm ▸ y) ∈ range ((E.cutCapMarkedGraph K).flag e side).ball \
        range (((E.cutCapMarkedGraph K).flag e side).ball ∘ sphereToClosedCell) :=
      (MarkedManifoldGraph.mem_flagInterior_cast_iff (E.cutCapMarkedGraph K) e side v hv y).mp hmem
    have hmem2 : ((hv.symm ▸ y) :
        ((E.cutCapMarkedGraph K).vertexManifold
          ((E.cutCapMarkedGraph K).endpoint e side)).Carrier).val ∈
        E.capping.openCapRange (e.down, side) :=
      (mem_flagInterior_cutCapMarkedGraph E K e side (hv.symm ▸ y)).mp hmem1
    exact ⟨e.down, side, he, coefficient_val_cutCapMarkedGraph E K e side hv y ▸ hmem2⟩
  · rintro ⟨a, side, hS, hmem⟩
    have hsub : y.val ∈ ClosedOrientedManifold.componentSet E.capped (E.cutCapVertex a side) :=
      E.capRange_subset_componentSet a side
        (E.capping.openCapRange_subset_capRange (a, side) hmem)
    have hv : E.cutCapVertex a side = v := by
      have hmk : ConnectedComponents.mk y.val = E.cutCapVertex a side := by
        rw [← ClosedOrientedManifold.mem_componentSet]
        exact hsub
      exact hmk.symm.trans y.2
    have hv' : (E.cutCapMarkedGraph K).endpoint (ULift.up a) side = v := by
      rw [E.cutCapMarkedGraph_endpoint]
      exact hv
    refine ⟨ULift.up a, hS, side, hv', ?_⟩
    have hmem' : ((hv'.symm ▸ y) :
        ((E.cutCapMarkedGraph K).vertexManifold
          ((E.cutCapMarkedGraph K).endpoint (ULift.up a) side)).Carrier).val ∈
        E.capping.openCapRange (a, side) :=
      (coefficient_val_cutCapMarkedGraph E K (ULift.up a) side hv' y).symm ▸ hmem
    have hflag : (hv'.symm ▸ y) ∈ range ((E.cutCapMarkedGraph K).flag (ULift.up a) side).ball \
        range (((E.cutCapMarkedGraph K).flag (ULift.up a) side).ball ∘ sphereToClosedCell) :=
      (mem_flagInterior_cutCapMarkedGraph E K (ULift.up a) side (hv'.symm ▸ y)).mpr hmem'
    exact (MarkedManifoldGraph.mem_flagInterior_cast_iff
      (E.cutCapMarkedGraph K) (ULift.up a) side v hv' y).mpr hflag

theorem mem_removedBallSet_singleton_cutCapMarkedGraph (K : E.CutCapNeighborhoodFamily)
    (e : (E.cutCapMarkedGraph K).Edge) (v : (E.cutCapMarkedGraph K).Vertex)
    (y : ((E.cutCapMarkedGraph K).vertexManifold v).Carrier) :
    y ∈ (E.cutCapMarkedGraph K).removedBallSet ({e} : Finset (E.cutCapMarkedGraph K).Edge) v ↔
      y.val ∈ E.capping.openCapRange (e.down, false) ∨
        y.val ∈ E.capping.openCapRange (e.down, true) := by
  constructor
  · intro h
    obtain ⟨a, side, hmem, hx⟩ := (mem_removedBallSet_cutCapMarkedGraph_iff E K {e} v y).mp h
    have ha : a = e.down := ULift.up_injective (by
      rw [Finset.mem_singleton.mp hmem]
      exact (ULift.up_down e).symm)
    subst ha
    rcases side with _ | _
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (h | h)
    · exact (mem_removedBallSet_cutCapMarkedGraph_iff E K {e} v y).mpr
        ⟨e.down, false, Finset.mem_singleton_self _, h⟩
    · exact (mem_removedBallSet_cutCapMarkedGraph_iff E K {e} v y).mpr
        ⟨e.down, true, Finset.mem_singleton_self _, h⟩

theorem notMem_removedBallSet_univ_cutCapMarkedGraph (K : E.CutCapNeighborhoodFamily)
    (v : (E.cutCapMarkedGraph K).Vertex)
    (y : ((E.cutCapMarkedGraph K).vertexManifold v).Carrier) :
    y ∉ (E.cutCapMarkedGraph K).removedBallSet Finset.univ v ↔
      y.val ∈ range E.capping.coreInclusion := by
  have hcompl : y.val ∈ range E.capping.coreInclusion ↔
      y.val ∉ ⋃ b : E.tubes.Boundary, E.capping.openCapRange b := by
    rw [E.capping.iUnion_openCapRange_eq_compl_coreRange, mem_compl_iff, not_not]
  constructor
  · intro hy
    refine hcompl.mpr fun hmem => hy ?_
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨a, side⟩ := b
    exact (mem_removedBallSet_cutCapMarkedGraph_iff E K Finset.univ v y).mpr
      ⟨a, side, Finset.mem_univ _, hb⟩
  · intro hy h
    obtain ⟨a, side, -, hx⟩ :=
      (mem_removedBallSet_cutCapMarkedGraph_iff E K Finset.univ v y).mp h
    exact (hcompl.mp hy) (mem_iUnion.mpr ⟨(a, side), hx⟩)

end SphericalCutCapTransition

namespace SphericalTubeSystem

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

theorem tubeImage_nonempty (a : T.Index) : (T.tubeImage a).Nonempty :=
  ⟨T.tube a (sphereBasePoint, ⟨0, by norm_num⟩), mem_range_self _⟩

theorem band_nonempty (a : T.Index) : (T.band a).Nonempty :=
  ⟨T.tube a (sphereBasePoint, ⟨0, by norm_num⟩),
    ⟨(sphereBasePoint, ⟨0, by norm_num⟩), ⟨by norm_num, by norm_num⟩, rfl⟩⟩

theorem core_nonempty_of_boundary (b : T.Boundary) : T.core.Nonempty :=
  ⟨T.boundarySphere b sphereBasePoint, T.boundarySphere_mem_core b sphereBasePoint⟩

theorem bandRange_eq_empty_of_isEmpty_index [IsEmpty T.Index] : T.bandRange = ∅ := by
  rw [bandRange, Set.iUnion_eq_empty]
  exact fun a => isEmptyElim a

theorem tubeRange_eq_empty_of_isEmpty_index [IsEmpty T.Index] : T.tubeRange = ∅ := by
  rw [tubeRange, Set.iUnion_eq_empty]
  exact fun a => isEmptyElim a

end SphericalTubeSystem

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

structure CutCapTubeGluingStep (K : E.CutCapNeighborhoodFamily)
    (Z : ConnectedClosedOrientedManifold.{u} 3) where
  step : ∀ (S : Finset (ULift.{u, 0} E.tubes.Index))
    (P : PartialRealization (E.cutCapMarkedGraph K) S) (e : ULift.{u, 0} E.tubes.Index),
    e ∉ S → P.IsBlockInvariant Z →
      ∃ D : PartialRealization.StepAssemblyData (E.cutCapMarkedGraph K) S e,
        (D.partialRealization).FlagCovered e ∧
          (D.partialRealization).componentCorrespondence ∧
          (D.partialRealization).HasBlockPresentation Z

theorem collaredQuotientStep_of_cutCapTubeGluingStep (K : E.CutCapNeighborhoodFamily)
    {Z : ConnectedClosedOrientedManifold.{u} 3} (h : E.CutCapTubeGluingStep K Z) :
    CollaredQuotientStep (E.cutCapMarkedGraph K) Z :=
  ⟨fun S P e he hP => by
    obtain ⟨D, hcover, hcorr, hpres⟩ := h.step S P e he hP
    exact ⟨D.partialRealization, hcover, D.partialRealization_seamEquation, hcorr, hpres⟩⟩

theorem hasRealizationStep_of_cutCapTubeGluingStep (K : E.CutCapNeighborhoodFamily)
    {Z : ConnectedClosedOrientedManifold.{u} 3} (h : E.CutCapTubeGluingStep K Z) :
    HasRealizationStep (E.cutCapMarkedGraph K) Z :=
  hasRealizationStep_of_collaredQuotientStep
    (E.collaredQuotientStep_of_cutCapTubeGluingStep K h)

theorem blockStepLaw_of_cutCapTubeGluingStep (K : E.CutCapNeighborhoodFamily)
    {Z : ConnectedClosedOrientedManifold.{u} 3} (h : E.CutCapTubeGluingStep K Z) :
    BlockStepLaw (E.cutCapMarkedGraph K) Z :=
  blockStepLaw_of_collaredQuotientStep_of_initial
    (E.exists_cutCapEmptyRealization_blockInvariant K Z)
    (E.collaredQuotientStep_of_cutCapTubeGluingStep K h)

theorem nonempty_cutCapTubeGluingStep_of_isEmpty_index (K : E.CutCapNeighborhoodFamily)
    (Z : ConnectedClosedOrientedManifold.{u} 3) [IsEmpty E.tubes.Index] :
    Nonempty (E.CutCapTubeGluingStep K Z) := by
  have hEdge : IsEmpty (E.cutCapMarkedGraph K).Edge :=
    ⟨fun e => isEmptyElim (e : ULift.{u, 0} E.tubes.Index).down⟩
  exact ⟨⟨fun S P e _ _ => (hEdge.false e).elim⟩⟩

theorem nonempty_cutCapMarkedGraph_edge_iff (K : E.CutCapNeighborhoodFamily) :
    Nonempty (E.cutCapMarkedGraph K).Edge ↔ Nonempty E.tubes.Index :=
  ⟨fun ⟨e⟩ => ⟨(e : ULift.{u, 0} E.tubes.Index).down⟩, fun ⟨a⟩ => ⟨ULift.up a⟩⟩

theorem core_and_band_nonempty_of_nonempty_index [Nonempty E.tubes.Index] :
    E.tubes.core.Nonempty ∧ ∃ a : E.tubes.Index, (E.tubes.band a).Nonempty := by
  obtain ⟨a⟩ := (inferInstance : Nonempty E.tubes.Index)
  exact ⟨E.tubes.core_nonempty_of_boundary (a, false), a, E.tubes.band_nonempty a⟩

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapCoreTubeGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CoreBandGluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology.SphericalTubeSystem

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Band" => S2 × Icc (-1 : ℝ) 1
local notation "Tube" => S2 × Icc (-2 : ℝ) 2

local instance : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

private def bandInclusion (q : Band) : Tube :=
  (q.1, ⟨q.2.val, by constructor <;> linarith [q.2.property.1, q.2.property.2]⟩)

private theorem bandInclusion_injective : Injective bandInclusion := by
  intro q q' h
  exact Prod.ext (congrArg (fun q : Tube => q.1) h)
    (Subtype.ext (congrArg (fun q : Tube => q.2.val) h))

private theorem continuous_bandInclusion : Continuous bandInclusion :=
  continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

private def bandEndLevel (side : Bool) : Icc (-1 : ℝ) 1 :=
  if side then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

private theorem bandInclusion_end (side : Bool) (z : S2) :
    bandInclusion (z, bandEndLevel side) = (z, boundaryLevel side) := by
  cases side <;> rfl

def coreBandBoundaryInclusion (S : Finset T.Index) :
    (Σ _a : S, Bool × S2) → (Σ _a : S, Band) :=
  fun q => ⟨q.1, q.2.2, bandEndLevel q.2.1⟩

def coreBandAttachingMap (S : Finset T.Index) :
    (Σ _a : S, Bool × S2) → T.core :=
  fun q => T.coreBoundarySphere (q.1.val, q.2.1) q.2.2

def coreBandMap (S : Finset T.Index) : C((Σ _a : S, Band), M.Carrier) where
  toFun q := T.tube q.1.val (bandInclusion q.2)
  continuous_toFun := continuous_sigma fun a =>
    (T.tube a.val).continuous.comp continuous_bandInclusion

theorem coreBandMap_boundary (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    T.coreBandMap S (T.coreBandBoundaryInclusion S q) = (T.coreBandAttachingMap S q).val := by
  change T.tube q.1.val (bandInclusion (q.2.2, bandEndLevel q.2.1)) = _
  rw [bandInclusion_end]
  rfl

theorem coreBandMap_injective (S : Finset T.Index) : Injective (T.coreBandMap S) := by
  rintro ⟨a, q⟩ ⟨a', q'⟩ h
  have haa : a = a' := by
    apply Subtype.ext
    by_contra hne
    exact (Set.disjoint_left.mp (T.disjoint hne) (mem_range_self (bandInclusion q)))
      ⟨bandInclusion q', h.symm⟩
  subst a'
  have hqq : q = q' := bandInclusion_injective ((T.smooth a.val).isEmbedding.injective h)
  cases hqq
  rfl

theorem range_coreBandMap (S : Finset T.Index) :
    range (T.coreBandMap S) = ⋃ a ∈ S, T.band a := by
  ext x
  constructor
  · rintro ⟨⟨a, q⟩, rfl⟩
    exact mem_iUnion.mpr ⟨a.val, mem_iUnion.mpr ⟨a.property,
      ⟨bandInclusion q, q.2.property, rfl⟩⟩⟩
  · intro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨haS, q, hq, rfl⟩ := mem_iUnion.mp ha
    refine ⟨⟨⟨a, haS⟩, q.1, ⟨q.2.val, hq⟩⟩, ?_⟩
    apply congrArg (T.tube a)
    exact Prod.ext rfl (Subtype.ext rfl)

theorem coreBandMap_mem_core_iff (S : Finset T.Index) (q : Σ _a : S, Band) :
    T.coreBandMap S q ∈ T.core ↔ q ∈ range (T.coreBandBoundaryInclusion S) := by
  constructor
  · intro hq
    have hband : -1 ≤ ((bandInclusion q.2).2 : ℝ) ∧
        ((bandInclusion q.2).2 : ℝ) ≤ 1 := q.2.2.property
    rcases T.eq_boundaryLevel_of_mem_band_of_mem_core hband hq with h | h
    · refine ⟨⟨q.1, false, q.2.1⟩, ?_⟩
      exact congrArg (fun t : Icc (-1 : ℝ) 1 =>
        (⟨q.1, q.2.1, t⟩ : Σ _a : S, Band)) (Subtype.ext h.symm)
    · refine ⟨⟨q.1, true, q.2.1⟩, ?_⟩
      exact congrArg (fun t : Icc (-1 : ℝ) 1 =>
        (⟨q.1, q.2.1, t⟩ : Σ _a : S, Band)) (Subtype.ext h.symm)
  · rintro ⟨b, rfl⟩
    rw [T.coreBandMap_boundary]
    exact (T.coreBandAttachingMap S b).property

abbrev CoreBandGluing (S : Finset T.Index) :=
  AdjunctionSpace (T.coreBandBoundaryInclusion S) (T.coreBandAttachingMap S)

noncomputable def coreBandHomeomorph (S : Finset T.Index) :
    T.CoreBandGluing S ≃ₜ (T.core ∪ ⋃ a ∈ S, T.band a : Set M.Carrier) :=
  (adjunctionHomeomorphUnionImage (T.coreBandBoundaryInclusion S)
    (T.coreBandAttachingMap S) (T.coreBandMap S)
    (fun q => (T.coreBandMap_boundary S q).symm)
    (T.coreBandMap_injective S) (T.coreBandMap S).continuous
    (fun q hq => (T.coreBandMap_mem_core_iff S q).mp hq)
    (isOpen_iUnion T.removedBand_isOpen).isClosed_compl).trans
    (Homeomorph.setCongr (by rw [T.range_coreBandMap]))

theorem coreBandHomeomorph_core (S : Finset T.Index) (x : T.core) :
    (T.coreBandHomeomorph S (adjunctionLower (i := T.coreBandBoundaryInclusion S)
      (T.coreBandAttachingMap S) x)).val = x.val := rfl

theorem coreBandHomeomorph_band (S : Finset T.Index) (q : Σ _a : S, Band) :
    (T.coreBandHomeomorph S (adjunctionCell (T.coreBandBoundaryInclusion S)
      (T.coreBandAttachingMap S) q)).val = T.coreBandMap S q := rfl

theorem coreBandGluing_seam (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    adjunctionCell (T.coreBandBoundaryInclusion S) (T.coreBandAttachingMap S)
        (T.coreBandBoundaryInclusion S q) =
      adjunctionLower (i := T.coreBandBoundaryInclusion S) (T.coreBandAttachingMap S)
        (T.coreBandAttachingMap S q) :=
  adjunction_coherence _ _ q

theorem coreBandGluing_seam_insert [DecidableEq T.Index] (S : Finset T.Index)
    (e a : T.Index) (ha : a ∈ S) (b : Bool) (z : S2) :
    adjunctionCell (T.coreBandBoundaryInclusion (insert e S))
        (T.coreBandAttachingMap (insert e S))
        (T.coreBandBoundaryInclusion (insert e S) ⟨⟨a, Finset.mem_insert_of_mem ha⟩, b, z⟩) =
      adjunctionLower (i := T.coreBandBoundaryInclusion (insert e S))
        (T.coreBandAttachingMap (insert e S))
        (T.coreBoundarySphere (a, b) z) :=
  T.coreBandGluing_seam (insert e S) ⟨⟨a, Finset.mem_insert_of_mem ha⟩, b, z⟩

noncomputable def coreBandHomeomorphSource : T.CoreBandGluing Finset.univ ≃ₜ M.Carrier :=
  (T.coreBandHomeomorph Finset.univ).trans
    ((Homeomorph.setCongr (by simpa only [Set.iUnion_true, Finset.mem_univ, bandRange] using T.core_union_bandRange)).trans
      (Homeomorph.Set.univ M.Carrier))

theorem coreBandHomeomorphSource_core (x : T.core) :
    T.coreBandHomeomorphSource (adjunctionLower (i := T.coreBandBoundaryInclusion Finset.univ)
      (T.coreBandAttachingMap Finset.univ) x) = x.val :=
  T.coreBandHomeomorph_core Finset.univ x

theorem coreBandHomeomorphSource_band (q : Σ _a : (Finset.univ : Finset T.Index), Band) :
    T.coreBandHomeomorphSource (adjunctionCell (T.coreBandBoundaryInclusion Finset.univ)
      (T.coreBandAttachingMap Finset.univ) q) = T.coreBandMap Finset.univ q :=
  T.coreBandHomeomorph_band Finset.univ q

end DifferentialGeometry.Topology.SphericalTubeSystem
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CoreBandGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CappedCoreBandGluing.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Band" => S2 × Icc (-1 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def coreImageHomeomorph : T.core ≃ₜ range C.coreInclusion := by
  let _ := C.coreCharts
  exact C.core_embedding.isEmbedding.toHomeomorph

@[simp] theorem coreImageHomeomorph_apply (x : T.core) :
    (C.coreImageHomeomorph x).val = C.coreInclusion x := rfl

def capBandBoundaryEquiv (S : Finset T.Index) : (Σ _a : S, Bool × S2) ≃ (Σ _a : S, Bool × S2) where
  toFun q := ⟨q.1, q.2.1, C.attaching (q.1.val, q.2.1) q.2.2⟩
  invFun q := ⟨q.1, q.2.1, (C.attaching (q.1.val, q.2.1)).symm q.2.2⟩
  left_inv := by rintro ⟨a, b, z⟩; simp
  right_inv := by rintro ⟨a, b, z⟩; simp

def cappedCoreBandBoundaryInclusion (S : Finset T.Index) :
    (Σ _a : S, Bool × S2) → (Σ _a : S, Band) :=
  T.coreBandBoundaryInclusion S ∘ C.capBandBoundaryEquiv S

def cappedCoreBandAttachingMap (S : Finset T.Index) :
    (Σ _a : S, Bool × S2) → range C.coreInclusion :=
  C.coreImageHomeomorph ∘ T.coreBandAttachingMap S ∘ C.capBandBoundaryEquiv S

theorem cappedCoreBandAttachingMap_val (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    (C.cappedCoreBandAttachingMap S q).val =
      C.cap (q.1.val, q.2.1) (sphereToClosedCell q.2.2) :=
  (C.boundary_eq (q.1.val, q.2.1) q.2.2).symm

abbrev CappedCoreBandGluing (S : Finset T.Index) :=
  AdjunctionSpace (C.cappedCoreBandBoundaryInclusion S) (C.cappedCoreBandAttachingMap S)

def cappedCoreBandHomeomorph (S : Finset T.Index) :
    C.CappedCoreBandGluing S ≃ₜ (T.core ∪ ⋃ a ∈ S, T.band a : Set M.Carrier) :=
  ((adjunctionHomeoOfLowerEquiv (C.cappedCoreBandBoundaryInclusion S)
    (T.coreBandAttachingMap S ∘ C.capBandBoundaryEquiv S) C.coreImageHomeomorph).trans
      (adjunctionHomeomorphOfBoundaryEquiv (T.coreBandBoundaryInclusion S)
        (T.coreBandAttachingMap S) (C.capBandBoundaryEquiv S))).trans
    (T.coreBandHomeomorph S)

@[simp] theorem cappedCoreBandHomeomorph_core (S : Finset T.Index) (x : T.core) :
    (C.cappedCoreBandHomeomorph S
      (adjunctionLower (i := C.cappedCoreBandBoundaryInclusion S)
        (C.cappedCoreBandAttachingMap S) (C.coreImageHomeomorph x))).val = x.val := by
  change (T.coreBandHomeomorph S
    (adjunctionLower (i := T.coreBandBoundaryInclusion S) (T.coreBandAttachingMap S)
      (C.coreImageHomeomorph.symm (C.coreImageHomeomorph x)))).val = x.val
  rw [C.coreImageHomeomorph.symm_apply_apply, T.coreBandHomeomorph_core]

@[simp] theorem cappedCoreBandHomeomorph_band (S : Finset T.Index) (q : Σ _a : S, Band) :
    (C.cappedCoreBandHomeomorph S
      (adjunctionCell (C.cappedCoreBandBoundaryInclusion S) (C.cappedCoreBandAttachingMap S) q)).val =
      T.coreBandMap S q := rfl

theorem cappedCoreBandGluing_seam (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    adjunctionCell (C.cappedCoreBandBoundaryInclusion S) (C.cappedCoreBandAttachingMap S)
      (C.cappedCoreBandBoundaryInclusion S q) =
    adjunctionLower (i := C.cappedCoreBandBoundaryInclusion S)
      (C.cappedCoreBandAttachingMap S) (C.cappedCoreBandAttachingMap S q) :=
  adjunction_coherence _ _ q

theorem cappedCoreBandHomeomorph_boundary (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    (C.cappedCoreBandHomeomorph S
      (adjunctionLower (i := C.cappedCoreBandBoundaryInclusion S)
        (C.cappedCoreBandAttachingMap S) (C.cappedCoreBandAttachingMap S q))).val =
      T.boundarySphere (q.1.val, q.2.1) (C.attaching (q.1.val, q.2.1) q.2.2) := by
  change (C.cappedCoreBandHomeomorph S
    (adjunctionLower (i := C.cappedCoreBandBoundaryInclusion S)
      (C.cappedCoreBandAttachingMap S)
      (C.coreImageHomeomorph (T.coreBoundarySphere (q.1.val, q.2.1)
        (C.attaching (q.1.val, q.2.1) q.2.2))))).val = _
  rw [C.cappedCoreBandHomeomorph_core]
  rfl

theorem cappedCoreBandGluing_seam_insert [DecidableEq T.Index] (S : Finset T.Index)
    (e a : T.Index) (ha : a ∈ S) (b : Bool) (z : S2) :
    adjunctionCell (C.cappedCoreBandBoundaryInclusion (insert e S))
        (C.cappedCoreBandAttachingMap (insert e S))
        (C.cappedCoreBandBoundaryInclusion (insert e S) ⟨⟨a, Finset.mem_insert_of_mem ha⟩, b, z⟩) =
      adjunctionLower (i := C.cappedCoreBandBoundaryInclusion (insert e S))
        (C.cappedCoreBandAttachingMap (insert e S))
        (C.cappedCoreBandAttachingMap (insert e S) ⟨⟨a, Finset.mem_insert_of_mem ha⟩, b, z⟩) :=
  C.cappedCoreBandGluing_seam (insert e S) ⟨⟨a, Finset.mem_insert_of_mem ha⟩, b, z⟩

def cappedCoreBandHomeomorphSource : C.CappedCoreBandGluing Finset.univ ≃ₜ M.Carrier :=
  ((adjunctionHomeoOfLowerEquiv (C.cappedCoreBandBoundaryInclusion Finset.univ)
    (T.coreBandAttachingMap Finset.univ ∘ C.capBandBoundaryEquiv Finset.univ) C.coreImageHomeomorph).trans
      (adjunctionHomeomorphOfBoundaryEquiv (T.coreBandBoundaryInclusion Finset.univ)
        (T.coreBandAttachingMap Finset.univ) (C.capBandBoundaryEquiv Finset.univ))).trans
    T.coreBandHomeomorphSource

@[simp] theorem cappedCoreBandHomeomorphSource_core (x : T.core) :
    C.cappedCoreBandHomeomorphSource
      (adjunctionLower (i := C.cappedCoreBandBoundaryInclusion Finset.univ)
        (C.cappedCoreBandAttachingMap Finset.univ) (C.coreImageHomeomorph x)) = x.val := by
  change T.coreBandHomeomorphSource
    (adjunctionLower (i := T.coreBandBoundaryInclusion Finset.univ) (T.coreBandAttachingMap Finset.univ)
      (C.coreImageHomeomorph.symm (C.coreImageHomeomorph x))) = x.val
  rw [C.coreImageHomeomorph.symm_apply_apply, T.coreBandHomeomorphSource_core]

@[simp] theorem cappedCoreBandHomeomorphSource_band
    (q : Σ _a : (Finset.univ : Finset T.Index), Band) :
    C.cappedCoreBandHomeomorphSource
      (adjunctionCell (C.cappedCoreBandBoundaryInclusion Finset.univ)
        (C.cappedCoreBandAttachingMap Finset.univ) q) = T.coreBandMap Finset.univ q := rfl

theorem coreInclusion_inverse_orientation (x : T.core) :
    letI := C.coreCharts
    (𝓡∂ 3).IsInteriorPoint x →
    ∃ hi : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : T.core → M.Carrier) x),
    ∃ hj : Bijective (mfderiv (𝓡∂ 3) (𝓡 3) C.coreInclusion x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) C.coreInclusion x).toLinearMap hj).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
            (Subtype.val : T.core → M.Carrier) x).toLinearMap hi))
        (N.orientation.orientation (C.coreInclusion x)) = M.orientation.orientation x.val := by
  let _ := C.coreCharts
  intro hx
  obtain ⟨hi, hj, h⟩ := C.core_positive x hx
  let A := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
    (Subtype.val : T.core → M.Carrier) x).toLinearMap hi
  let B := LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) C.coreInclusion x).toLinearMap hj
  refine ⟨hi, hj, ?_⟩
  change Orientation.map (Fin 3) (B.symm.trans A) (N.orientation.orientation (C.coreInclusion x)) = _
  rw [← h, DifferentialGeometry.VectorBundle.map_orientation_trans_between]
  have heq : (A.symm.trans B).trans (B.symm.trans A) = LinearEquiv.refl ℝ _ := by ext v; simp
  rw [heq, Orientation.map_refl]
  rfl

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CappedCoreBandGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CappedCoreCylinderGluing.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cylinder" => S2 × unitInterval
local notation "Band" => S2 × Icc (-1 : ℝ) 1
local notation "CI" => ModelWithCorners.prod (𝓡 2) (𝓡∂ 1)

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def _root_.DifferentialGeometry.Topology.SphericalTubeSystem.coreCylinderBoundaryInclusion
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) (S : Finset T.Index) :
    (Σ _a : S, Bool × S2) → (Σ _a : S, Cylinder) :=
  fun q => ⟨q.1, q.2.2, if q.2.1 then 1 else 0⟩

def _root_.DifferentialGeometry.Topology.SphericalTubeSystem.cylinderMap
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) (a : T.Index) :
    C(Cylinder, M.Carrier) where
  toFun q := T.tube a (q.1, ⟨2 * q.2.val - 1, by
    constructor <;> linarith [q.2.property.1, q.2.property.2]⟩)
  continuous_toFun := (T.tube a).continuous.comp
    (continuous_fst.prodMk ((by fun_prop : Continuous (fun q : Cylinder => 2 * q.2.val - 1)).subtype_mk _))

theorem _root_.DifferentialGeometry.Topology.SphericalTubeSystem.contMDiff_cylinderMap
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) (a : T.Index) :
    ContMDiff CI (𝓡 3) ∞ (T.cylinderMap a) := by
  let _ : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  have ht : ContMDiff CI (𝓡∂ 1) ∞ (fun q : Cylinder =>
      (⟨2 * q.2.val - 1, by constructor <;> linarith [q.2.property.1, q.2.property.2]⟩ : Icc (-2 : ℝ) 2)) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    refine ⟨?_, ?_⟩
    · exact (by fun_prop : Continuous (fun q : Cylinder => 2 * q.2.val - 1)).subtype_mk _
    exact (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).sub contMDiff_const
  exact (T.smooth a).contMDiff.comp (contMDiff_fst.prodMk ht)

theorem _root_.DifferentialGeometry.Topology.SphericalTubeSystem.cylinderMap_injective
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) (a : T.Index) :
    Function.Injective (T.cylinderMap a) := by
  let _ : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  intro p q h
  have hh := (T.smooth a).isEmbedding.injective h
  apply Prod.ext
  · exact congrArg (fun q : S2 × Icc (-2 : ℝ) 2 => q.1) hh
  apply Subtype.ext
  have ht := congrArg (fun q : S2 × Icc (-2 : ℝ) 2 => q.2.val) hh
  change 2 * p.2.val - 1 = 2 * q.2.val - 1 at ht
  linarith

abbrev CappedCoreCylinderGluing (S : Finset T.Index) :=
  AdjunctionSpace (T.coreCylinderBoundaryInclusion S) (C.cappedCoreBandAttachingMap S)

private def cylinderBandHomeomorph : Cylinder ≃ₜ Band :=
  (Homeomorph.refl S2).prodCongr ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm)

private theorem cylinderBandHomeomorph_end (b : Bool) (z : S2) :
    cylinderBandHomeomorph (z, if b then 1 else 0) =
      (z, if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩) := by
  apply Prod.ext
  · rfl
  apply Subtype.ext
  cases b <;> norm_num [cylinderBandHomeomorph, Homeomorph.prodCongr,
    iccHomeoI_symm_apply_coe]

private def cylinderBandFamilyHomeomorph (S : Finset T.Index)
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder) :
    (Σ _a : S, Cylinder) ≃ₜ (Σ _a : S, Band) where
  toFun q := ⟨q.1, cylinderBandHomeomorph (Ψ q.1.val q.2)⟩
  invFun q := ⟨q.1, (Ψ q.1.val).symm (cylinderBandHomeomorph.symm q.2)⟩
  left_inv q := by cases q; simp
  right_inv q := by cases q; simp
  continuous_toFun := continuous_sigma fun a =>
    continuous_sigmaMk.comp (cylinderBandHomeomorph.continuous.comp (Ψ a.val).continuous)
  continuous_invFun := continuous_sigma fun a =>
    continuous_sigmaMk.comp ((Ψ a.val).symm.continuous.comp cylinderBandHomeomorph.symm.continuous)

private theorem cylinderBandFamilyHomeomorph_boundary (S : Finset T.Index)
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a b z, Ψ a (z, if b then 1 else 0) = (C.attaching (a, b) z, if b then 1 else 0)) :
    cylinderBandFamilyHomeomorph S Ψ ∘ T.coreCylinderBoundaryInclusion S =
      C.cappedCoreBandBoundaryInclusion S := by
  funext q
  rcases q with ⟨a, b, z⟩
  change (⟨a, cylinderBandHomeomorph (Ψ a.val (z, if b then 1 else 0))⟩ : Σ _a : S, Band) = _
  rw [hΨ, cylinderBandHomeomorph_end]
  cases b <;> rfl

private theorem coreBandMap_cylinderBandFamilyHomeomorph (S : Finset T.Index)
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder) (q : Σ _a : S, Cylinder) :
    T.coreBandMap S (cylinderBandFamilyHomeomorph S Ψ q) = T.cylinderMap q.1.val (Ψ q.1.val q.2) := by
  apply congrArg (T.tube q.1.val)
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (((iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm (Ψ q.1.val q.2).2 : Icc (-1 : ℝ) 1) : ℝ) = _
  rw [iccHomeoI_symm_apply_coe]
  ring

private def cappedCoreCylinderHomeomorphSource
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a b z, Ψ a (z, if b then 1 else 0) = (C.attaching (a, b) z, if b then 1 else 0)) :
    C.CappedCoreCylinderGluing Finset.univ ≃ₜ M.Carrier := by
  let e := cylinderBandFamilyHomeomorph Finset.univ Ψ
  let h : C.CappedCoreCylinderGluing Finset.univ ≃ₜ C.CappedCoreBandGluing Finset.univ :=
    Homeomorph.Quot.congr (e.sumCongr (Homeomorph.refl _)) (fun x y => by
      rw [← cylinderBandFamilyHomeomorph_boundary C Finset.univ Ψ hΨ]
      cases x <;> cases y <;> simp [adjunctionRel, Homeomorph.sumCongr, e.injective.eq_iff, e])
  exact h.trans C.cappedCoreBandHomeomorphSource

private theorem cappedCoreCylinderHomeomorphSource_core
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a b z, Ψ a (z, if b then 1 else 0) = (C.attaching (a, b) z, if b then 1 else 0))
    (x : T.core) :
    C.cappedCoreCylinderHomeomorphSource Ψ hΨ
      (adjunctionLower (i := T.coreCylinderBoundaryInclusion Finset.univ)
        (C.cappedCoreBandAttachingMap Finset.univ) (C.coreImageHomeomorph x)) = x.val := by
  unfold cappedCoreCylinderHomeomorphSource
  simp only [Homeomorph.trans_apply]
  exact C.cappedCoreBandHomeomorphSource_core x

private theorem cappedCoreCylinderHomeomorphSource_cylinder
    (Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder)
    (hΨ : ∀ a b z, Ψ a (z, if b then 1 else 0) = (C.attaching (a, b) z, if b then 1 else 0))
    (q : Σ _a : (Finset.univ : Finset T.Index), Cylinder) :
    C.cappedCoreCylinderHomeomorphSource Ψ hΨ
      (adjunctionCell (T.coreCylinderBoundaryInclusion Finset.univ)
        (C.cappedCoreBandAttachingMap Finset.univ) q) = T.cylinderMap q.1.val (Ψ q.1.val q.2) := by
  unfold cappedCoreCylinderHomeomorphSource
  simp only [Homeomorph.trans_apply]
  exact (C.cappedCoreBandHomeomorphSource_band
    (cylinderBandFamilyHomeomorph Finset.univ Ψ q)).trans
      (coreBandMap_cylinderBandFamilyHomeomorph Finset.univ Ψ q)

theorem exists_cappedCoreCylinder_homeomorph_source :
    ∃ Ψ : T.Index → Cylinder ≃ₘ⟮CI, CI⟯ Cylinder,
      (∀ a p, (Ψ a p).2 = p.2) ∧
      (∀ a (t : unitInterval), t.val ≤ 1 / 3 → ∀ z,
        Ψ a (z, t) = (C.attaching (a, false) z, t)) ∧
      (∀ a (t : unitInterval), 2 / 3 ≤ t.val → ∀ z,
        Ψ a (z, t) = (C.attaching (a, true) z, t)) ∧
      ∃ H : C.CappedCoreCylinderGluing Finset.univ ≃ₜ M.Carrier,
        (∀ x : T.core,
          H (adjunctionLower (i := T.coreCylinderBoundaryInclusion Finset.univ)
            (C.cappedCoreBandAttachingMap Finset.univ) (C.coreImageHomeomorph x)) = x.val) ∧
        ∀ q : Σ _a : (Finset.univ : Finset T.Index), Cylinder,
          H (adjunctionCell (T.coreCylinderBoundaryInclusion Finset.univ)
            (C.cappedCoreBandAttachingMap Finset.univ) q) = T.cylinderMap q.1.val (Ψ q.1.val q.2) := by
  choose Ψ hp hlo hhi using C.exists_cylinder_diffeomorph_attaching
  have hΨ (a : T.Index) (b : Bool) (z : S2) :
      Ψ a (z, if b then 1 else 0) = (C.attaching (a, b) z, if b then 1 else 0) := by
    cases b with
    | false => exact hlo a 0 (by norm_num) z
    | true => exact hhi a 1 (by norm_num) z
  exact ⟨Ψ, hp, hlo, hhi, C.cappedCoreCylinderHomeomorphSource Ψ hΨ,
    C.cappedCoreCylinderHomeomorphSource_core Ψ hΨ,
    C.cappedCoreCylinderHomeomorphSource_cylinder Ψ hΨ⟩

theorem cappedCoreCylinderGluing_seam (S : Finset T.Index) (q : Σ _a : S, Bool × S2) :
    adjunctionCell (T.coreCylinderBoundaryInclusion S) (C.cappedCoreBandAttachingMap S)
      (T.coreCylinderBoundaryInclusion S q) =
    adjunctionLower (i := T.coreCylinderBoundaryInclusion S)
      (C.cappedCoreBandAttachingMap S) (C.cappedCoreBandAttachingMap S q) :=
  adjunction_coherence _ _ q

end DifferentialGeometry.Topology.SphericalCapping
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CappedCoreCylinderGluing.lean ======
