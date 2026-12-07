-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/CutCapGluingPresentation.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapFrontierCanonicalReduction.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapGraphSumLocalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.CutCapNoTubeReduction
import Submission.DG.Topology.ThreeManifold.CutCapGraphSumFrontier

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapGluingPresentation.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutComponentGluing : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3)), E.CompleteEnumeration C L →
      ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
        (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (L ++ K)).toClosedOrientedManifold)

def cutCapSummandCountDetermined : Prop :=
  ∀ (C : ConnectedComponents M.Carrier)
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
    E.CompleteEnumeration C L →
    (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold) →
    K.length = (E.cutIndices C).card + 1 - L.length

theorem cutComponentGluing_of_cutComponentRealization (h : E.cutComponentRealization) :
    E.cutComponentGluing := by
  intro C hC L hL
  obtain ⟨K, -, hKfac, hdiff⟩ := h C hC L hL
  exact ⟨K, hKfac, hdiff⟩

theorem cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.cutComponentRealization := by
  intro C hC L hL
  obtain ⟨K, hKfac, hdiff⟩ := hglue C hC L hL
  exact ⟨K, hcount C L K hL hKfac hdiff, hKfac, hdiff⟩

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : E.NoTubeRealization) (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDetermined) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_iff_noTubeRealization_and_cutComponentRealization.mpr
    ⟨hr, E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
      hglue hcount⟩

theorem incidenceCycleRank_add_length_of_completeEnumeration
    {C : ConnectedComponents M.Carrier}
    {L : List (ConnectedClosedOrientedManifold.{u} 3)} (hL : E.CompleteEnumeration C L) :
    E.incidenceCycleRank C + L.length = (E.cutIndices C).card + 1 := by
  rw [← E.ncard_associatedFactors_eq_length hL]
  exact E.incidenceCycleRank_add_ncard_associatedFactors C

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : ∀ i : Fin T.eventCount, (T.transition i).NoTubeRealization)
    (hglue : ∀ i : Fin T.eventCount, (T.transition i).cutComponentGluing)
    (hcount : ∀ i : Fin T.eventCount, (T.transition i).cutCapSummandCountDetermined) :
    ∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition :=
  fun i => (T.transition i).componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr i) (hglue i) (hcount i)

end FiniteCutCapTrace

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapGluingPresentation.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapFrontierCanonicalReduction.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

private theorem forall₂_replicate_of_forall_mem_of_isSphereTwoTimesCircleFactor
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S) :
    ∀ {K : List (ConnectedClosedOrientedManifold.{u} 3)},
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
      List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          A.toClosedOrientedManifold B.toClosedOrientedManifold)) K
        (List.replicate K.length S)
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons
      (nonempty_orientedDiffeomorph_of_isSphereTwoTimesCircleFactor (h a (by simp)) hS)
      (forall₂_replicate_of_forall_mem_of_isSphereTwoTimesCircleFactor hS
        fun F hF => h F (by simp [hF]))

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutComponentCanonicalGluing : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold)

def cutCapSummandCanonicalCount : Prop :=
  ∀ (C : ConnectedComponents M.Carrier) (K : List (ConnectedClosedOrientedManifold.{u} 3)),
    (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold) →
    K.length = E.incidenceCycleRank C

def sphericalSummandExponentUnique (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier) (b b' : ℕ),
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b S)).toClosedOrientedManifold) →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b' S)).toClosedOrientedManifold) →
    b = b'

def cutCapCanonicalFrontiers : Prop :=
  E.cutComponentCanonicalGluing ∧ E.cutCapSummandCanonicalCount

theorem cutComponentGluing_iff_cutComponentCanonicalGluing :
    E.cutComponentGluing ↔ E.cutComponentCanonicalGluing := by
  constructor
  · intro h C hC
    exact h C hC (E.canonicalEnumeration C) (E.completeEnumeration_canonicalEnumeration C)
  · intro h C hC L hL
    obtain ⟨K, hKfac, hdiff⟩ := h C hC
    have hp := (E.completeEnumeration_perm hL
      (E.completeEnumeration_canonicalEnumeration C)).append_right K
    obtain ⟨σ⟩ := finiteConnectedSum_perm hp
    exact ⟨K, hKfac, hdiff.map fun ρ => ρ.trans σ.symm⟩

theorem cutComponentCanonicalGluing_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentCanonicalGluing :=
  fun C hC => absurd (h C) hC

theorem cutComponentCanonicalGluing_of_componentConnectedSumDecomposition
    (h : E.componentConnectedSumDecomposition) : E.cutComponentCanonicalGluing :=
  E.cutComponentGluing_iff_cutComponentCanonicalGluing.mp
    (E.cutComponentGluing_of_cutComponentRealization
      (E.cutComponentRealization_of_componentConnectedSumDecomposition h))

theorem cutComponentCanonicalGluing_of_sphericalGraphSumRealization
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (h : E.sphericalGraphSumRealization S) : E.cutComponentCanonicalGluing := by
  intro C _
  refine ⟨List.replicate (E.incidenceCycleRank C) S, fun F hF => ?_, h C⟩
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
  exact hS

theorem cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount :
    E.cutCapSummandCountDetermined ↔ E.cutCapSummandCanonicalCount := by
  constructor
  · intro h C K hKfac hdiff
    rw [incidenceCycleRank, ← E.length_canonicalEnumeration C]
    exact h C (E.canonicalEnumeration C) K
      (E.completeEnumeration_canonicalEnumeration C) hKfac hdiff
  · intro h C L K hL hKfac hdiff
    have hp := (E.completeEnumeration_perm hL
      (E.completeEnumeration_canonicalEnumeration C)).append_right K
    obtain ⟨σ⟩ := finiteConnectedSum_perm hp
    rw [h C K hKfac (hdiff.map fun ρ => ρ.trans σ), incidenceCycleRank,
      E.ncard_associatedFactors_eq_length hL]

theorem noTubeRealization_iff_canonicalEnumeration :
    E.NoTubeRealization ↔
      ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅ →
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  constructor
  · intro hr C hC
    obtain ⟨N, hN⟩ := E.eq_singleton_of_completeEnumeration_of_cutIndices_eq_empty
      (E.completeEnumeration_canonicalEnumeration C) hC
    obtain ⟨N', hN'⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
    have hmem : N ∈ E.associatedFactors C :=
      (E.completeEnumeration_canonicalEnumeration C).2.1 N (hN ▸ List.mem_singleton.mpr rfl)
    rw [hN'] at hmem
    have hNN : N = N' := Set.mem_singleton_iff.mp hmem
    have hres := hr C N' hC hN'
    rw [← hNN] at hres
    simpa [hN] using hres
  · intro h C N hC hN
    obtain ⟨N', hN'⟩ := E.eq_singleton_of_completeEnumeration_of_cutIndices_eq_empty
      (E.completeEnumeration_canonicalEnumeration C) hC
    have hmem : N' ∈ E.associatedFactors C :=
      (E.completeEnumeration_canonicalEnumeration C).2.1 N' (hN' ▸ List.mem_singleton.mpr rfl)
    rw [hN] at hmem
    have hN'N : N' = N := Set.mem_singleton_iff.mp hmem
    have hres := h C hC
    rw [hN', hN'N] at hres
    simpa using hres

theorem cutComponentRealization_of_cutComponentCanonicalGluing_of_cutCapSummandCanonicalCount
    (hglue : E.cutComponentCanonicalGluing) (hcount : E.cutCapSummandCanonicalCount) :
    E.cutComponentRealization :=
  E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mpr hglue)
    (E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mpr hcount)

theorem cutComponentRealization_of_cutCapCanonicalFrontiers
    (h : E.cutCapCanonicalFrontiers) : E.cutComponentRealization :=
  E.cutComponentRealization_of_cutComponentCanonicalGluing_of_cutCapSummandCanonicalCount h.1 h.2

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutCapCanonicalFrontiers
    (hr : E.NoTubeRealization) (h : E.cutCapCanonicalFrontiers) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_iff_noTubeRealization_and_cutComponentRealization.mpr
    ⟨hr, E.cutComponentRealization_of_cutCapCanonicalFrontiers h⟩

theorem sphericalSummandExponentUnique_of_cutCapSummandCountDetermined
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (h : E.cutCapSummandCountDetermined) : E.sphericalSummandExponentUnique S := by
  intro C b b' hb hb'
  have hfac : ∀ b : ℕ, ∀ F ∈ List.replicate b S, isSphereTwoTimesCircleFactor F := by
    intro b F hF
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
    exact hS
  have h1 := h C (E.canonicalEnumeration C) (List.replicate b S)
    (E.completeEnumeration_canonicalEnumeration C) (hfac b) hb
  have h2 := h C (E.canonicalEnumeration C) (List.replicate b' S)
    (E.completeEnumeration_canonicalEnumeration C) (hfac b') hb'
  rw [List.length_replicate] at h1 h2
  omega

theorem cutCapSummandCountDetermined_of_sphericalGraphSumRealization_of_sphericalSummandExponentUnique
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (hex : E.sphericalGraphSumRealization S) (huniq : E.sphericalSummandExponentUnique S) :
    E.cutCapSummandCountDetermined := by
  refine E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mpr ?_
  intro C K hKfac hdiff
  obtain ⟨σ⟩ := finiteConnectedSum_congr_of_connectedSumLaws
    (connectedSumLaws_of_associative connectedSumAssociative_holds)
    (List.rel_append (List.forall₂_same.mpr fun A _ =>
      ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩)
      (forall₂_replicate_of_forall_mem_of_isSphereTwoTimesCircleFactor hS hKfac))
  exact huniq C K.length (E.incidenceCycleRank C) (hdiff.map fun ρ => ρ.trans σ) (hex C)

theorem cutCapCanonicalFrontiers_of_sphericalGraphSumRealization_of_sphericalSummandExponentUnique
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (hex : E.sphericalGraphSumRealization S) (huniq : E.sphericalSummandExponentUnique S) :
    E.cutCapCanonicalFrontiers :=
  ⟨E.cutComponentCanonicalGluing_of_sphericalGraphSumRealization hS hex,
    E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mp
      (E.cutCapSummandCountDetermined_of_sphericalGraphSumRealization_of_sphericalSummandExponentUnique
        hS hex huniq)⟩

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentCanonicalGluing_of_cutCapSummandCanonicalCount
    (hr : E.NoTubeRealization) (hglue : E.cutComponentCanonicalGluing)
    (hcount : E.cutCapSummandCanonicalCount) : E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    hr (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mpr hglue)
    (E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mpr hcount)

theorem exists_cutIndices_eq_empty_and_cutIncidenceGraph_connected [IsEmpty E.tubes.Index]
    (C : ConnectedComponents M.Carrier) :
    E.cutIndices C = ∅ ∧ (E.cutIncidenceGraph C).Connected :=
  ⟨E.cutIndices_eq_empty_of_isEmpty_index C, E.cutIncidenceGraph_connected C⟩

theorem not_forall_cutIndices_ne_empty_of_isEmpty_index [IsEmpty E.tubes.Index] :
    ¬ ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ :=
  fun h => h (ConnectedComponents.mk (Classical.choice E.source_nonempty))
    (E.cutIndices_eq_empty_of_isEmpty_index _)

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem cutComponentRealization_of_cutCapCanonicalFrontiers
    (h : ∀ i : Fin T.eventCount, (T.transition i).cutCapCanonicalFrontiers) :
    ∀ i : Fin T.eventCount, (T.transition i).cutComponentRealization :=
  fun i => by
    let E := T.transition i
    exact E.cutComponentRealization_of_cutCapCanonicalFrontiers (h i)

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutCapCanonicalFrontiers
    (hr : ∀ i : Fin T.eventCount, (T.transition i).NoTubeRealization)
    (h : ∀ i : Fin T.eventCount, (T.transition i).cutCapCanonicalFrontiers) :
    ∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition :=
  fun i => by
    let E := T.transition i
    exact E.componentConnectedSumDecomposition_of_noTubeRealization_of_cutCapCanonicalFrontiers
      (hr i) (h i)

theorem componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentCanonicalGluing_of_cutCapSummandCanonicalCount
    (hr : ∀ i : Fin T.eventCount, (T.transition i).NoTubeRealization)
    (hglue : ∀ i : Fin T.eventCount, (T.transition i).cutComponentCanonicalGluing)
    (hcount : ∀ i : Fin T.eventCount, (T.transition i).cutCapSummandCanonicalCount) :
    ∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition :=
  T.componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    hr
    (fun i => (T.transition i).cutComponentGluing_iff_cutComponentCanonicalGluing.mpr (hglue i))
    (fun i =>
      (T.transition i).cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mpr (hcount i))

end FiniteCutCapTrace

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapFrontierCanonicalReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapGraphSumLocalization.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

private theorem forall₂_replicate_of_forall_mem_isSphereTwoTimesCircleFactor
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S) :
    ∀ {K : List (ConnectedClosedOrientedManifold.{u} 3)},
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
      List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          A.toClosedOrientedManifold B.toClosedOrientedManifold)) K
        (List.replicate K.length S)
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons
      (nonempty_orientedDiffeomorph_of_isSphereTwoTimesCircleFactor (h a (by simp)) hS)
      (forall₂_replicate_of_forall_mem_isSphereTwoTimesCircleFactor hS
        fun F hF => h F (by simp [hF]))

private theorem exists_orientedDiffeomorph_finiteConnectedSum_replicate
    {L K : List (ConnectedClosedOrientedManifold.{u} 3)}
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (hKfac : ∀ F ∈ K, isSphereTwoTimesCircleFactor F) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold
      (finiteConnectedSum (L ++ List.replicate K.length S)).toClosedOrientedManifold) :=
  finiteConnectedSum_congr_of_connectedSumLaws
    (connectedSumLaws_of_associative connectedSumAssociative_holds)
    (List.rel_append (List.forall₂_same.mpr fun _ _ =>
      ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩)
      (forall₂_replicate_of_forall_mem_isSphereTwoTimesCircleFactor hS hKfac))

private theorem forall_mem_replicate_isSphereTwoTimesCircleFactor
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S) (b : ℕ) :
    ∀ F ∈ List.replicate b S, isSphereTwoTimesCircleFactor F := by
  intro F hF
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
  exact hS

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def sphericalSummandCompletion (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b S)).toClosedOrientedManifold)

def sphericalSummandExponentDetermined (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier) (b : ℕ),
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b S)).toClosedOrientedManifold) →
    b = E.incidenceCycleRank C

def cutGraphSumFrontier (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  E.sphericalSummandCompletion S ∧ E.sphericalSummandExponentDetermined S

def graphSumFrontier (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  E.NoTubeRealization ∧ E.cutGraphSumFrontier S

theorem cutComponentCanonicalGluing_iff_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S) :
    E.cutComponentCanonicalGluing ↔ E.sphericalSummandCompletion S := by
  constructor
  · intro h C hC
    obtain ⟨K, hKfac, hdiff⟩ := h C hC
    obtain ⟨σ⟩ := exists_orientedDiffeomorph_finiteConnectedSum_replicate hS hKfac
    exact ⟨K.length, hdiff.map fun ρ => ρ.trans σ⟩
  · intro h C hC
    obtain ⟨b, hdiff⟩ := h C hC
    exact ⟨List.replicate b S, forall_mem_replicate_isSphereTwoTimesCircleFactor hS b, hdiff⟩

theorem cutCapSummandCanonicalCount_iff_sphericalSummandExponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S) :
    E.cutCapSummandCanonicalCount ↔ E.sphericalSummandExponentDetermined S := by
  constructor
  · intro h C b hdiff
    have hlen := h C (List.replicate b S)
      (forall_mem_replicate_isSphereTwoTimesCircleFactor hS b) hdiff
    simpa using hlen
  · intro h C K hKfac hdiff
    obtain ⟨σ⟩ := exists_orientedDiffeomorph_finiteConnectedSum_replicate hS hKfac
    have hlen := h C K.length (hdiff.map fun ρ => ρ.trans σ)
    simpa using hlen

theorem sphericalSummandCompletion_of_cutGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.cutGraphSumRealization) : E.sphericalSummandCompletion S :=
  (E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mp
    fun C hC => by
      obtain ⟨K, -, hKfac, hdiff⟩ := h C hC
      exact ⟨K, hKfac, hdiff⟩

theorem cutGraphSumRealization_of_cutGraphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.cutGraphSumFrontier S) : E.cutGraphSumRealization :=
  fun C hC => by
    obtain ⟨b, hdiff⟩ := h.1 C hC
    exact ⟨List.replicate b S, by simpa using h.2 C b hdiff,
      forall_mem_replicate_isSphereTwoTimesCircleFactor hS b, hdiff⟩

theorem noTubeRealization_iff_forall_range_tube_inter_componentSet_eq_empty :
    E.NoTubeRealization ↔
      ∀ (C : ConnectedComponents M.Carrier),
        (∀ a : E.tubes.Index, range (E.tubes.tube a) ∩
          ClosedOrientedManifold.componentSet M C = ∅) →
        ∀ N : ConnectedClosedOrientedManifold.{u} 3, E.associatedFactors C = {N} →
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (M.component C).toClosedOrientedManifold N.toClosedOrientedManifold) := by
  constructor
  · intro h C hdisj N hN
    refine h C N ((E.cutIndices_eq_empty_iff C).mpr fun a => ?_) hN
    rintro ⟨z, hz⟩
    have hdisj_a := hdisj a
    rw [Set.eq_empty_iff_forall_notMem] at hdisj_a
    exact hdisj_a (E.tubes.tube a z) ⟨Set.mem_range_self z, hz⟩
  · intro h C N hC hN
    refine h C (fun a => ?_) N hN
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨⟨z, rfl⟩, hy⟩
    exact Finset.notMem_empty a (hC ▸
      (E.mem_cutIndices_iff_exists_tube_mem_componentSet C a).mpr ⟨z, hy⟩)

theorem graphSumRealization_iff_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S) :
    E.graphSumRealization ↔ E.sphericalGraphSumRealization S :=
  E.graphSumRealization_iff_componentConnectedSumDecomposition.trans
    (E.sphericalGraphSumRealization_iff_componentConnectedSumDecomposition S hS).symm

theorem graphSumRealization_of_graphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.graphSumFrontier S) : E.graphSumRealization :=
  E.graphSumRealization_of_componentConnectedSumDecomposition
    (E.componentConnectedSumDecomposition_iff_noTubeRealization_and_cutComponentRealization.mpr
      ⟨h.1,
        E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
          (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mpr
            ((E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mpr h.2.1))
          (E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mpr
            ((E.cutCapSummandCanonicalCount_iff_sphericalSummandExponentDetermined S hS).mpr
              h.2.2))⟩)

theorem incidenceCycleRank_eq_zero_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    E.incidenceCycleRank C = 0 := by
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
  refine (E.incidenceCycleRank_eq_zero_iff C).mpr ?_
  rw [hN, hC, Set.ncard_singleton]
  simp

theorem noTubeRealization_of_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.sphericalGraphSumRealization S) : E.NoTubeRealization :=
  E.noTubeRealization_iff_canonicalEnumeration.mpr fun C hC => by
    obtain ⟨ρ⟩ := h C
    rw [E.incidenceCycleRank_eq_zero_of_cutIndices_eq_empty C hC] at ρ
    exact ⟨by simpa using ρ⟩

theorem sphericalSummandCompletion_of_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.sphericalGraphSumRealization S) : E.sphericalSummandCompletion S :=
  fun C _ => ⟨E.incidenceCycleRank C, h C⟩

theorem sphericalGraphSumRealization_of_noTubeRealization_of_cutGraphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hr : E.NoTubeRealization) (h : E.cutGraphSumFrontier S) :
    E.sphericalGraphSumRealization S := by
  intro C
  by_cases hC : E.cutIndices C = ∅
  · have h0 := E.incidenceCycleRank_eq_zero_of_cutIndices_eq_empty C hC
    have hρ := (E.noTubeRealization_iff_canonicalEnumeration.mp hr) C hC
    rw [h0]
    simpa using hρ
  · obtain ⟨b, hdiff⟩ := h.1 C hC
    rw [← h.2 C b hdiff]
    exact hdiff

theorem sphericalGraphSumRealization_of_graphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.graphSumFrontier S) : E.sphericalGraphSumRealization S :=
  E.sphericalGraphSumRealization_of_noTubeRealization_of_cutGraphSumFrontier
    S h.1 h.2

theorem graphSumFrontier_of_graphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.graphSumRealization) :
    E.NoTubeRealization ∧ E.sphericalSummandCompletion S :=
  ⟨E.noTubeRealization_of_componentConnectedSumDecomposition
      (E.componentConnectedSumDecomposition_of_graphSumRealization h),
    E.sphericalSummandCompletion_of_cutGraphSumRealization S hS
      (E.graphSumRealization_iff_noTubeRealization_and_cutGraphSumRealization.mp h).2⟩

theorem sphericalSummandCompletion_of_graphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.graphSumRealization) : E.sphericalSummandCompletion S :=
  (E.graphSumFrontier_of_graphSumRealization S hS h).2

theorem orientedDiffeomorph_finiteConnectedSum_of_graphSumRealization_of_cutIndices_eq_empty
    (h : E.graphSumRealization) (C : ConnectedComponents M.Carrier)
    (hC : E.cutIndices C = ∅) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) :=
  (E.noTubeRealization_iff_canonicalEnumeration.mp
    (E.noTubeRealization_of_componentConnectedSumDecomposition
      (E.componentConnectedSumDecomposition_of_graphSumRealization h))) C hC

theorem graphSumRealization_iff_noTubeRealization_of_isEmpty_index [IsEmpty E.tubes.Index] :
    E.graphSumRealization ↔ E.NoTubeRealization :=
  ⟨fun h => E.noTubeRealization_of_componentConnectedSumDecomposition
      (E.componentConnectedSumDecomposition_of_graphSumRealization h),
    fun hr => E.graphSumRealization_of_isEmpty_index hr⟩

theorem cutGraphSumRealization_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutGraphSumRealization :=
  fun C hC => absurd (h C) hC

theorem sphericalSummandCompletion_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.sphericalSummandCompletion S :=
  fun C hC => absurd (h C) hC

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem componentConnectedSumDecomposition_of_graphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : ∀ i : Fin T.eventCount, (T.transition i).graphSumFrontier S) :
    ∀ i : Fin T.eventCount, (T.transition i).componentConnectedSumDecomposition :=
  fun i => (T.transition i).graphSumRealization_iff_componentConnectedSumDecomposition.mp
    ((T.transition i).graphSumRealization_of_graphSumFrontier S hS (h i))

theorem sphericalGraphSumRealization_of_graphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ i : Fin T.eventCount, (T.transition i).graphSumFrontier S) :
    ∀ i : Fin T.eventCount, (T.transition i).sphericalGraphSumRealization S :=
  fun i => (T.transition i).sphericalGraphSumRealization_of_graphSumFrontier S (h i)

end FiniteCutCapTrace

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapGraphSumLocalization.lean ======
