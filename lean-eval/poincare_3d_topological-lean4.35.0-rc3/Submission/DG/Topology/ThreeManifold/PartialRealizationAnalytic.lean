-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/CutCapCutSphericalGraphSumRealization.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapLocalReconstructionReduction.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapIncidenceSpanningTree.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentGluingReduction.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentPieceGluing.lean, DifferentialGeometry/Topology/ThreeManifold/PartialGraphRealization.lean, DifferentialGeometry/Topology/ThreeManifold/PartialRealizationAnalytic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.Components
import Submission.DG.Topology.ThreeManifold.CutCapSphericalSummandCompletionReduction
import Submission.DG.Topology.ThreeManifold.CutCapGraphSumFrontier
import Submission.DG.Topology.ThreeManifold.CutCapGraphSumLocalization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Submission.DG.Topology.ThreeManifold.CutCapIncidence
import Submission.DG.Topology.ThreeManifold.CutCapNoTubeReduction
import Submission.DG.Topology.ThreeManifold.CutCapCappedPresentationRealization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapCutSphericalGraphSumRealization.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

private theorem connectedComponentsMap_injective_of_leftInverse
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) (hgf : Function.LeftInverse g f) :
    Function.Injective hf.connectedComponentsMap := by
  intro c c' h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
  rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk] at h
  have h2 := congrArg hg.connectedComponentsMap h
  simpa only [Continuous.connectedComponentsMap_mk, hgf x, hgf x'] using h2

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

private theorem cappedCutComponents_finite' (C : ConnectedComponents M.Carrier) :
    (E.cappedCutComponents C).Finite := by
  let _ : Finite (ConnectedComponents E.capped.Carrier) :=
    ClosedOrientedManifold.finite_components E.capped
  exact Set.toFinite _

noncomputable def cappedCutOutputComponent (C : ConnectedComponents M.Carrier)
    (D : E.cappedCutComponents C) :
    ConnectedComponents (Q.Carrier ⊕ E.discarded.Carrier) :=
  E.presentation.continuous.connectedComponentsMap D.1

theorem cappedCutOutputComponent_injective (C : ConnectedComponents M.Carrier) :
    Function.Injective (E.cappedCutOutputComponent C) := by
  intro D D' h
  have h' : E.presentation.continuous.connectedComponentsMap D.1 =
      E.presentation.continuous.connectedComponentsMap D'.1 := h
  exact Subtype.ext (connectedComponentsMap_injective_of_leftInverse E.presentation.continuous
    E.presentation.symm.continuous E.presentation.symm_apply_apply h')

def cappedCutOutputComponents (C : ConnectedComponents M.Carrier) :
    Set (ConnectedComponents (Q.Carrier ⊕ E.discarded.Carrier)) :=
  range (E.cappedCutOutputComponent C)

theorem ncard_cappedCutOutputComponents (C : ConnectedComponents M.Carrier) :
    (E.cappedCutOutputComponents C).ncard = Nat.card (E.cappedCutComponents C) := by
  rw [cappedCutOutputComponents, ← image_univ]
  have h := Set.InjOn.ncard_image (f := E.cappedCutOutputComponent C) (s := univ)
    fun a _ b _ hab => E.cappedCutOutputComponent_injective C hab
  simpa [Set.ncard_univ] using h

theorem exists_cappedCutPieceEnumeration (C : ConnectedComponents M.Carrier) :
    ∃ L : List (E.cappedCutComponents C), (∀ D, D ∈ L) ∧ L.Nodup := by
  classical
  let _ : Fintype (E.cappedCutComponents C) := (E.cappedCutComponents_finite' C).fintype
  exact ⟨(Finset.univ : Finset (E.cappedCutComponents C)).toList,
    fun D => Finset.mem_toList.mpr (Finset.mem_univ D), Finset.nodup_toList _⟩

noncomputable def cappedCutPieceEnumeration (C : ConnectedComponents M.Carrier) :
    List (E.cappedCutComponents C) :=
  Classical.choose (E.exists_cappedCutPieceEnumeration C)

theorem mem_cappedCutPieceEnumeration (C : ConnectedComponents M.Carrier)
    (D : E.cappedCutComponents C) : D ∈ E.cappedCutPieceEnumeration C :=
  (Classical.choose_spec (E.exists_cappedCutPieceEnumeration C)).1 D

theorem nodup_cappedCutPieceEnumeration (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceEnumeration C).Nodup :=
  (Classical.choose_spec (E.exists_cappedCutPieceEnumeration C)).2

theorem cappedCutPieceEnumeration_perm {C : ConnectedComponents M.Carrier}
    {L : List (E.cappedCutComponents C)} (h : (∀ D, D ∈ L) ∧ L.Nodup) :
    (E.cappedCutPieceEnumeration C).Perm L := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (E.nodup_cappedCutPieceEnumeration C) h.2 ?_
  ext D
  simp only [List.mem_toFinset]
  exact ⟨fun _ => h.1 D, fun _ => E.mem_cappedCutPieceEnumeration C D⟩

noncomputable def cappedCutPieceFactors (C : ConnectedComponents M.Carrier) :
    List (ConnectedClosedOrientedManifold.{u} 3) :=
  (E.cappedCutPieceEnumeration C).map (E.cappedFactor C)

theorem mem_cappedCutPieceFactors_iff (C : ConnectedComponents M.Carrier)
    (F : ConnectedClosedOrientedManifold.{u} 3) :
    F ∈ E.cappedCutPieceFactors C ↔ F ∈ E.associatedFactors C := by
  rw [cappedCutPieceFactors, List.mem_map]
  constructor
  · rintro ⟨D, -, rfl⟩
    exact ⟨Classical.choose D.2, (Classical.choose_spec D.2).1, rfl⟩
  · intro hF
    obtain ⟨x, hxC, rfl⟩ := hF
    refine ⟨⟨ConnectedComponents.mk (E.capping.coreInclusion x), x, hxC, rfl⟩, ?_, ?_⟩
    · exact E.mem_cappedCutPieceEnumeration C _
    · rw [E.cappedFactor_eq_of_mem C _ x rfl]

theorem cappedCutPieceFactors_ne_nil (C : ConnectedComponents M.Carrier) :
    E.cappedCutPieceFactors C ≠ [] := by
  obtain ⟨x, hx⟩ := E.exists_core_mem_componentSet C
  refine List.ne_nil_of_mem (a := E.associatedFactor x) ?_
  rw [E.mem_cappedCutPieceFactors_iff]
  exact ⟨x, hx, rfl⟩

theorem nodup_cappedCutPieceFactors (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) :
    (E.cappedCutPieceFactors C).Nodup :=
  (E.nodup_cappedCutPieceEnumeration C).map hinj

theorem cappedCutPieceFactors_perm_canonicalEnumeration (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) :
    (E.cappedCutPieceFactors C).Perm (E.canonicalEnumeration C) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (E.nodup_cappedCutPieceFactors C hinj)
    (E.completeEnumeration_canonicalEnumeration C).1 ?_
  ext F
  simp only [List.mem_toFinset]
  exact ⟨fun h => (E.completeEnumeration_canonicalEnumeration C).2.2 F
      ((E.mem_cappedCutPieceFactors_iff C F).mp h),
    fun h => (E.mem_cappedCutPieceFactors_iff C F).mpr
      ((E.completeEnumeration_canonicalEnumeration C).2.1 F h)⟩

theorem length_cappedCutPieceFactors (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) :
    (E.cappedCutPieceFactors C).length = (E.associatedFactors C).ncard := by
  rw [(E.cappedCutPieceFactors_perm_canonicalEnumeration C hinj).length_eq,
    E.length_canonicalEnumeration C]

theorem incidenceCycleRank_add_length_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) (hinj : Function.Injective (E.cappedFactor C)) :
    E.incidenceCycleRank C + (E.cappedCutPieceFactors C).length = (E.cutIndices C).card + 1 := by
  rw [E.length_cappedCutPieceFactors C hinj, E.incidenceCycleRank_add_ncard_associatedFactors C]

theorem exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) (hinj : Function.Injective (E.cappedFactor C))
    (K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (E.cappedCutPieceFactors C ++ K)).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold) :=
  finiteConnectedSum_perm
    ((E.cappedCutPieceFactors_perm_canonicalEnumeration C hinj).append_right K)

def cutComponentPieceGluing (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceFactors C ++
        List.replicate b S)).toClosedOrientedManifold)

theorem sphericalSummandCompletion_of_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) (hC : E.cutIndices C ≠ ∅)
    (h : E.cutComponentPieceGluing S) : ∃ b : ℕ,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++
          List.replicate b S)).toClosedOrientedManifold) := by
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceFactors C hinj
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ⟩⟩

theorem cutComponentPieceGluing_of_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3) (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) (hC : E.cutIndices C ≠ ∅)
    (h : E.sphericalSummandCompletion S) : ∃ b : ℕ,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.cappedCutPieceFactors C ++
          List.replicate b S)).toClosedOrientedManifold) := by
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceFactors C hinj
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ.symm⟩⟩

theorem sphericalSummandCompletion_iff_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C)) :
    E.sphericalSummandCompletion S ↔ E.cutComponentPieceGluing S :=
  ⟨fun h C hC => E.cutComponentPieceGluing_of_sphericalSummandCompletion S C (hinj C) hC h,
    fun h C hC => E.sphericalSummandCompletion_of_cutComponentPieceGluing S C (hinj C) hC h⟩

theorem cutComponentPieceGluing_of_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutSphericalGraphSumRealization S) : E.cutComponentPieceGluing S :=
  E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj |>.mp
    (E.sphericalSummandCompletion_of_cutSphericalGraphSumRealization S h)

theorem cutSphericalGraphSumRealization_of_cutComponentPieceGluing_of_exponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutComponentPieceGluing S) (hdet : E.sphericalSummandExponentDetermined S) :
    E.cutSphericalGraphSumRealization S :=
  ((E.cutGraphSumFrontier_iff_cutSphericalGraphSumRealization_and_sphericalSummandExponentDetermined
      S).mp
    ⟨(E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).mpr h, hdet⟩).1

private theorem forall₂_replicate_orientedDiffeomorph
    {S S' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      S.toClosedOrientedManifold S'.toClosedOrientedManifold)) :
    ∀ b : ℕ, List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        A.toClosedOrientedManifold B.toClosedOrientedManifold))
      (List.replicate b S) (List.replicate b S')
  | 0 => by simp
  | b + 1 => by
    simp only [List.replicate_succ]
    exact List.Forall₂.cons h (forall₂_replicate_orientedDiffeomorph h b)

theorem cutComponentPieceGluing_iff_of_orientedDiffeomorph
    {S S' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      S.toClosedOrientedManifold S'.toClosedOrientedManifold)) :
    E.cutComponentPieceGluing S ↔ E.cutComponentPieceGluing S' := by
  have key : ∀ {X Y : ConnectedClosedOrientedManifold.{u} 3}, Nonempty
      (ClosedOrientedManifold.OrientedDiffeomorph X.toClosedOrientedManifold
        Y.toClosedOrientedManifold) →
      E.cutComponentPieceGluing X → E.cutComponentPieceGluing Y := by
    intro X Y hXY hf C hC
    obtain ⟨b, ⟨ρ⟩⟩ := hf C hC
    obtain ⟨σ⟩ := finiteConnectedSum_congr
      (List.rel_append (List.forall₂_same.mpr fun A _ =>
        ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩)
        (forall₂_replicate_orientedDiffeomorph hXY b))
    exact ⟨b, ⟨ρ.trans σ⟩⟩
  exact ⟨key h, key (h.map ClosedOrientedManifold.OrientedDiffeomorph.symm)⟩

theorem cutComponentPieceGluing_of_cutComponentCanonicalGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutComponentCanonicalGluing) : E.cutComponentPieceGluing S :=
  (E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).mp
    ((E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mp h)

theorem cutSphericalGraphSumRealization_iff_pieceGluing_of_exponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (hdet : E.sphericalSummandExponentDetermined S) :
    E.cutSphericalGraphSumRealization S ↔ E.cutComponentPieceGluing S :=
  ⟨E.cutComponentPieceGluing_of_cutSphericalGraphSumRealization S hinj,
    fun h => E.cutSphericalGraphSumRealization_of_cutComponentPieceGluing_of_exponentDetermined
      S hinj h hdet⟩

theorem cutComponentPieceGluing_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentPieceGluing S :=
  fun C hC => absurd (h C) hC

theorem cutComponentPieceGluing_of_isEmpty_index [IsEmpty E.tubes.Index]
    (S : ConnectedClosedOrientedManifold.{u} 3) : E.cutComponentPieceGluing S :=
  E.cutComponentPieceGluing_of_forall_cutIndices_eq_empty S
    fun C => E.cutIndices_eq_empty_of_isEmpty_index C

theorem cutSphericalGraphSumRealization_iff_forall_completeEnumeration
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutSphericalGraphSumRealization S ↔
      ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
        ∀ (L : List (ConnectedClosedOrientedManifold.{u} 3)), E.CompleteEnumeration C L →
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (M.component C).toClosedOrientedManifold
            (finiteConnectedSum (L ++
              List.replicate (E.incidenceCycleRank C) S)).toClosedOrientedManifold) := by
  constructor
  · intro h C hC L hL
    obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.completeEnumeration_perm hL (E.completeEnumeration_canonicalEnumeration C)).append_right
        (List.replicate (E.incidenceCycleRank C) S))
    exact (h C hC).map fun ρ => ρ.trans σ.symm
  · intro h C hC
    exact h C hC (E.canonicalEnumeration C) (E.completeEnumeration_canonicalEnumeration C)

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapCutSphericalGraphSumRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapLocalReconstructionReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

private def tubeBasePoint :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (-2 : ℝ) 2 :=
  (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by norm_num⟩)

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_cutIndices_ne_empty_of_nonempty_index (h : Nonempty E.tubes.Index) :
    ∃ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ := by
  obtain ⟨a⟩ := h
  refine ⟨ConnectedComponents.mk (E.tubes.tube a tubeBasePoint), fun hcut => ?_⟩
  have hmem : a ∈ E.cutIndices (ConnectedComponents.mk (E.tubes.tube a tubeBasePoint)) :=
    (E.mem_cutIndices_iff_exists_tube_mem_componentSet _ a).mpr
      ⟨tubeBasePoint, by
        rw [ClosedOrientedManifold.componentSet_mk]
        exact mem_connectedComponent⟩
  rw [hcut] at hmem
  exact Finset.notMem_empty a hmem

theorem isEmpty_index_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) : IsEmpty E.tubes.Index :=
  ⟨fun a => (E.exists_cutIndices_ne_empty_of_nonempty_index ⟨a⟩).elim fun C hC => hC (h C)⟩

theorem cutComponentGluing_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) : E.cutComponentGluing :=
  fun C hne => absurd (h C) hne

theorem exists_singleton_associatedFactors_of_isEmpty_index [IsEmpty E.tubes.Index]
    (C : ConnectedComponents M.Carrier) :
    ∃ N : ConnectedClosedOrientedManifold.{u} 3, E.associatedFactors C = {N} :=
  E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C
    (E.cutIndices_eq_empty_of_isEmpty_index C)

theorem ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    (E.associatedFactors C).ncard = 1 ∨ (E.associatedFactors C).ncard = 2 := by
  have hle := E.ncard_associatedFactors_le_card_cutIndices_add_one C
  have hpos : 0 < (E.associatedFactors C).ncard :=
    (Set.ncard_pos (E.associatedFactors_finite C)).mpr (E.associatedFactors_nonempty C)
  omega

theorem sphericalGraphSumRealization_singleTube_dichotomy
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.sphericalGraphSumRealization S)
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++ [S])).toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
  · left
    have hcyc : E.incidenceCycleRank C = 1 := by
      rw [incidenceCycleRank, hcard, h1]
    have hC := h C
    rw [hcyc] at hC
    simpa using hC
  · right
    have hcyc : E.incidenceCycleRank C = 0 := by
      rw [incidenceCycleRank, hcard, h2]
    have hC := h C
    rw [hcyc] at hC
    simpa using hC

theorem localReconstruction_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : E.NoTubeRealization) (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDetermined) : E.localReconstruction :=
  E.localReconstruction_of_incidenceGluing (fun C => E.cutIncidenceGraph_connected C)
    (E.componentConnectedSumDecomposition_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
      hr hglue hcount)

theorem exists_summandCompletion_of_cutIndices_eq_empty (hr : E.NoTubeRealization)
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    ∃ (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
      E.CompleteEnumeration C L ∧ (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (L ++ K)).toClosedOrientedManifold) ∧
        K.length = (E.cutIndices C).card + 1 - L.length := by
  obtain ⟨L, hL⟩ := E.exists_completeEnumeration C
  obtain ⟨K, hKlen, hKfac, hdiff⟩ :=
    E.componentConnectedSumDecomposition_of_cutIndices_eq_empty hr C hC L hL
  exact ⟨L, K, hL, hKfac, hdiff, hKlen⟩

end SphericalCutCapTransition

namespace FiniteCutCapTrace

variable (T : FiniteCutCapTrace.{u})

theorem localReconstruction_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (hr : ∀ i : Fin T.eventCount, (T.transition i).NoTubeRealization)
    (hglue : ∀ i : Fin T.eventCount, (T.transition i).cutComponentGluing)
    (hcount : ∀ i : Fin T.eventCount, (T.transition i).cutCapSummandCountDetermined) :
    ∀ i : Fin T.eventCount, (T.transition i).localReconstruction :=
  fun i =>
    (T.transition i).localReconstruction_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
      (hr i) (hglue i) (hcount i)

end FiniteCutCapTrace

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapLocalReconstructionReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapIncidenceSpanningTree.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SimpleGraph

theorem exists_spanningTree_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hconn : G.Connected) :
    ∃ T : Finset (Sym2 V), T ⊆ G.edgeFinset ∧ T.card + 1 = Fintype.card V := by
  classical
  obtain ⟨τ, hle, hτ⟩ := hconn.exists_isTree_le
  have hsub : τ.edgeSet ⊆ G.edgeSet := (SimpleGraph.edgeSet_subset_edgeSet).mpr hle
  have hfin : Fintype τ.edgeSet := ((Set.toFinite G.edgeSet).subset hsub).fintype
  have hcard := @SimpleGraph.IsTree.card_edgeFinset V τ _ hfin hτ
  refine ⟨τ.edgeFinset, ?_, ?_⟩
  · simpa using hsub
  · simpa using hcard

theorem card_sub_spanningTree_edgeFinset_add_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (T : Finset (Sym2 V)) (hsub : T ⊆ G.edgeFinset)
    (hcard : T.card + 1 = Fintype.card V) :
    G.edgeFinset.card - T.card + Fintype.card V = G.edgeFinset.card + 1 := by
  have hle : T.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  omega

theorem exists_spanningTree_edgeSubtype {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hconn : G.Connected) :
    ∃ T : Finset G.edgeSet, T.card + 1 = Fintype.card V ∧
      T.card ≤ Fintype.card G.edgeSet := by
  classical
  obtain ⟨τ, hle, hτ⟩ := hconn.exists_isTree_le
  have hsub : τ.edgeSet ⊆ G.edgeSet := (SimpleGraph.edgeSet_subset_edgeSet).mpr hle
  have hfin : Fintype τ.edgeSet := ((Set.toFinite G.edgeSet).subset hsub).fintype
  have hcard := @SimpleGraph.IsTree.card_edgeFinset V τ _ hfin hτ
  have hcard' : Fintype.card τ.edgeSet + 1 = Fintype.card V := by
    rwa [← SimpleGraph.edgeFinset_card]
  have hle_card : Fintype.card τ.edgeSet ≤ Fintype.card G.edgeSet := by
    rw [← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card]
    exact Finset.card_le_card (by simpa using hsub)
  refine ⟨Finset.univ.map ⟨fun e : τ.edgeSet => (⟨e.1, hsub e.2⟩ : G.edgeSet), ?_⟩,
    ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · rw [Finset.card_map, Finset.card_univ]
    exact hcard'
  · rw [Finset.card_map, Finset.card_univ]
    exact hle_card

end SimpleGraph

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_mem_cutIndices_of_mem_edgeSet (C : ConnectedComponents M.Carrier)
    {e : Sym2 ↥(E.associatedFactors C)} (he : e ∈ (E.cutIncidenceGraph C).edgeSet) :
    ∃ a : E.cutIndices C, E.cutEnds C a = e := by
  induction e using Sym2.ind with
  | _ A B =>
    rw [SimpleGraph.mem_edgeSet, cutIncidenceGraph, SimpleGraph.fromRel_adj] at he
    rcases he with ⟨-, ⟨a, ha⟩ | ⟨a, ha⟩⟩
    · exact ⟨a, ha⟩
    · exact ⟨a, ha.trans Sym2.eq_swap⟩

noncomputable def treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) : Finset E.tubes.Index := by
  classical
  exact T.image fun e => (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)).1

theorem treeIndices_subset_cutIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) :
    E.treeIndices C T ⊆ E.cutIndices C := by
  classical
  intro a ha
  obtain ⟨e, -, he⟩ := Finset.mem_image.mp ha
  rw [← he]
  exact (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)).2

theorem card_treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet) : (E.treeIndices C T).card = T.card := by
  classical
  rw [treeIndices, Finset.card_image_iff]
  intro e _ e' _ heq
  refine Subtype.ext ?_
  have h1 := Classical.choose_spec (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)
  have h2 := Classical.choose_spec (E.exists_mem_cutIndices_of_mem_edgeSet C e'.2)
  have hsub : (Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e.2)) =
      Classical.choose (E.exists_mem_cutIndices_of_mem_edgeSet C e'.2) := Subtype.ext heq
  have hcongr := congrArg (E.cutEnds C) hsub
  rw [h1, h2] at hcongr
  exact hcongr

theorem incidenceCycleRank_eq_card_sub_of_card_add_one (C : ConnectedComponents M.Carrier)
    {T : Finset E.tubes.Index} (hsub : T ⊆ E.cutIndices C)
    (hcard : T.card + 1 = (E.associatedFactors C).ncard) :
    (E.cutIndices C).card - T.card = E.incidenceCycleRank C := by
  have h1 := Finset.card_le_card hsub
  have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
  omega

theorem incidenceCycleRank_eq_card_sub_treeIndices (C : ConnectedComponents M.Carrier)
    (T : Finset (E.cutIncidenceGraph C).edgeSet)
    (hcard : T.card + 1 = (E.associatedFactors C).ncard) :
    (E.cutIndices C).card - (E.treeIndices C T).card = E.incidenceCycleRank C :=
  E.incidenceCycleRank_eq_card_sub_of_card_add_one C
    (E.treeIndices_subset_cutIndices C T) (by rw [E.card_treeIndices C T]; exact hcard)

theorem exists_spanningTreeIndices (C : ConnectedComponents M.Carrier) :
    ∃ S : Finset E.tubes.Index, S ⊆ E.cutIndices C ∧
      S.card + 1 = (E.associatedFactors C).ncard ∧
      (E.cutIndices C).card - S.card = E.incidenceCycleRank C := by
  classical
  obtain hfinV : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
  obtain hfinE : Fintype (E.cutIncidenceGraph C).edgeSet := (Set.toFinite _).fintype
  obtain ⟨T, hTcard⟩ := SimpleGraph.exists_spanningTree_edgeSubtype (E.cutIncidenceGraph C)
    (E.cutIncidenceGraph_connected C)
  refine ⟨E.treeIndices C T, E.treeIndices_subset_cutIndices C T, ?_, ?_⟩
  · rw [E.card_treeIndices C T]
    rw [← Set.fintypeCard_eq_ncard]
    exact hTcard.1
  · exact E.incidenceCycleRank_eq_card_sub_treeIndices C T
      (by rw [← Set.fintypeCard_eq_ncard]; exact hTcard.1)

def sphericalTreeGluing (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier) (T : Finset E.tubes.Index), T ⊆ E.cutIndices C →
    T.card + 1 = (E.associatedFactors C).ncard →
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++
          List.replicate ((E.cutIndices C).card - T.card) S)).toClosedOrientedManifold)

theorem sphericalTreeGluing_of_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.sphericalGraphSumRealization S) :
    E.sphericalTreeGluing S := by
  intro C T hsub hcard
  rw [E.incidenceCycleRank_eq_card_sub_of_card_add_one C hsub hcard]
  exact h C

theorem orientedDiffeomorph_finiteConnectedSum_canonicalEnumeration_of_cutIndices_eq_empty
    (hr : E.NoTubeRealization) (C : ConnectedComponents M.Carrier)
    (hC : E.cutIndices C = ∅) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
  obtain ⟨K, hKlen, -, hdiff⟩ :=
    E.componentConnectedSumDecomposition_of_cutIndices_eq_empty hr C hC (E.canonicalEnumeration C)
      (E.completeEnumeration_canonicalEnumeration C)
  have hlenL : (E.canonicalEnumeration C).length = 1 := by
    rw [E.length_canonicalEnumeration C, hN, Set.ncard_singleton]
  have hK0 : K.length = 0 := by
    rw [Finset.card_eq_zero.mpr hC, hlenL] at hKlen
    omega
  obtain rfl : K = [] := List.eq_nil_of_length_eq_zero hK0
  simpa using hdiff

theorem sphericalGraphSumRealization_of_sphericalTreeGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.sphericalTreeGluing S) :
    E.sphericalGraphSumRealization S := by
  intro C
  by_cases hC : E.cutIndices C = ∅
  · have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
    obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
    rw [hN, Set.ncard_singleton, Finset.card_eq_zero.mpr hC] at h2
    have hcyc : E.incidenceCycleRank C = 0 := by omega
    have hsub : (∅ : Finset E.tubes.Index) ⊆ E.cutIndices C := by rw [hC]
    have hcard : (∅ : Finset E.tubes.Index).card + 1 = (E.associatedFactors C).ncard := by
      rw [hN, Set.ncard_singleton]
      simp
    have hmem := h C ∅ hsub hcard
    simpa [hcyc, Finset.card_eq_zero.mpr hC] using hmem
  · obtain ⟨T, hTsub, hTcard, -⟩ := E.exists_spanningTreeIndices C
    have hmem := h C T hTsub hTcard
    rwa [E.incidenceCycleRank_eq_card_sub_of_card_add_one C hTsub hTcard] at hmem

theorem sphericalTreeGluing_iff_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.sphericalTreeGluing S ↔ E.sphericalGraphSumRealization S :=
  ⟨E.sphericalGraphSumRealization_of_sphericalTreeGluing S,
    E.sphericalTreeGluing_of_sphericalGraphSumRealization S⟩

theorem graphSumRealization_of_sphericalTreeGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (h : E.sphericalTreeGluing S) : E.graphSumRealization :=
  E.graphSumRealization_of_componentConnectedSumDecomposition
    (E.componentConnectedSumDecomposition_of_sphericalGraphSumRealization S hS
      (E.sphericalGraphSumRealization_of_sphericalTreeGluing S h))

theorem sphericalTreeGluing_of_noTubeRealization_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3) (hr : E.NoTubeRealization)
    (hC : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.sphericalTreeGluing S := by
  intro C T hsub hcard
  have hT : T = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    have hmem := hsub ha
    rw [hC C] at hmem
    exact Finset.notMem_empty a hmem
  subst hT
  have h2 := E.incidenceCycleRank_add_ncard_associatedFactors C
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C (hC C)
  rw [hN, Set.ncard_singleton, Finset.card_eq_zero.mpr (hC C)] at h2
  have hcyc : E.incidenceCycleRank C = 0 := by omega
  simpa [hcyc, Finset.card_eq_zero.mpr (hC C)] using
    E.orientedDiffeomorph_finiteConnectedSum_canonicalEnumeration_of_cutIndices_eq_empty
      hr C (hC C)

theorem sphericalTreeGluing_of_isEmpty_index [IsEmpty E.tubes.Index]
    (hr : E.NoTubeRealization) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S) : E.sphericalTreeGluing S :=
  E.sphericalTreeGluing_of_sphericalGraphSumRealization S
    (E.sphericalGraphSumRealization_of_isEmpty_index hr S hS)

theorem incidenceCycleRank_ne_card_of_one_lt_ncard_associatedFactors
    (C : ConnectedComponents M.Carrier) (h : 1 < (E.associatedFactors C).ncard) :
    E.incidenceCycleRank C ≠ (E.cutIndices C).card := by
  have h1 := E.incidenceCycleRank_add_ncard_associatedFactors C
  have h2 := E.ncard_associatedFactors_le_card_cutIndices_add_one C
  omega

theorem incidenceCycleRank_eq_zero_or_eq_one_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 0 ∨ E.incidenceCycleRank C = 1 := by
  have h1 := E.incidenceCycleRank_add_ncard_associatedFactors C
  have h2 := E.ncard_associatedFactors_le_card_cutIndices_add_one C
  have h3 : 1 ≤ (E.associatedFactors C).ncard :=
    Set.ncard_pos (E.associatedFactors_finite C) |>.mpr (E.associatedFactors_nonempty C)
  omega

theorem exists_isTree_le_cutIncidenceGraph (C : ConnectedComponents M.Carrier) :
    ∃ τ : SimpleGraph ↥(E.associatedFactors C), τ ≤ E.cutIncidenceGraph C ∧ τ.IsTree :=
  (E.cutIncidenceGraph_connected C).exists_isTree_le

theorem length_canonicalEnumeration_eq_one_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    (E.canonicalEnumeration C).length = 1 := by
  obtain ⟨N, hN⟩ := E.exists_associatedFactors_eq_singleton_of_cutIndices_eq_empty C hC
  rw [E.length_canonicalEnumeration C, hN, Set.ncard_singleton]

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapIncidenceSpanningTree.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentGluingReduction.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutComponentSingleTubeGluing : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), (E.cutIndices C).card = 1 →
    ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.canonicalEnumeration C ++ K)).toClosedOrientedManifold)

theorem cutComponentSingleTubeGluing_of_cutComponentGluing (h : E.cutComponentGluing) :
    E.cutComponentSingleTubeGluing := by
  intro C hcard
  refine (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mp h) C ?_
  rintro h0
  rw [h0] at hcard
  simp at hcard

theorem cutComponentGluing_of_cutComponentSingleTubeGluing_of_card_cutIndices_eq_one
    (hcard : ∀ C : ConnectedComponents M.Carrier,
      E.cutIndices C ≠ ∅ → (E.cutIndices C).card = 1)
    (h : E.cutComponentSingleTubeGluing) : E.cutComponentGluing := by
  intro C hC L hL
  obtain ⟨K, hKfac, hdiff⟩ := h C (hcard C hC)
  have hp := (E.completeEnumeration_perm hL
    (E.completeEnumeration_canonicalEnumeration C)).append_right K
  obtain ⟨σ⟩ := finiteConnectedSum_perm hp
  exact ⟨K, hKfac, hdiff.map fun ρ => ρ.trans σ.symm⟩

theorem cutComponentGluing_of_cutComponentSingleTubeGluing_of_subsingleton_index
    [Subsingleton E.tubes.Index] (h : E.cutComponentSingleTubeGluing) :
    E.cutComponentGluing :=
  E.cutComponentGluing_of_cutComponentSingleTubeGluing_of_card_cutIndices_eq_one
    (fun _ hC => le_antisymm
      (Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC))) h

theorem cutComponentGluing_iff_cutComponentSingleTubeGluing_of_subsingleton_index
    [Subsingleton E.tubes.Index] :
    E.cutComponentGluing ↔ E.cutComponentSingleTubeGluing :=
  ⟨E.cutComponentSingleTubeGluing_of_cutComponentGluing,
    E.cutComponentGluing_of_cutComponentSingleTubeGluing_of_subsingleton_index⟩

theorem cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) (h2 : (E.associatedFactors C).ncard = 2) :
    E.cutEndFactor C a false sphereBasePoint ≠
      E.cutEndFactor C a true sphereBasePoint := by
  intro hEq
  classical
  have hfinV : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
  have hfinE : (E.cutIncidenceGraph C).edgeSet.Finite := Set.toFinite _
  have hpos : 0 < (E.cutIncidenceGraph C).edgeSet.ncard := by
    have h := (E.cutIncidenceGraph_connected C).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h2] at h
    omega
  obtain ⟨e, he⟩ := (Set.ncard_pos hfinE).mp hpos
  obtain ⟨a', ha'⟩ := E.exists_mem_cutIndices_of_mem_edgeSet C he
  have haa : a' = a := Subtype.ext
    (Finset.card_le_one.mp (le_of_eq hcard) a' a'.2 a a.2)
  rw [← ha'] at he
  rw [haa] at he
  have hadj : (E.cutIncidenceGraph C).Adj
      (E.cutEndFactor C a false sphereBasePoint)
      (E.cutEndFactor C a true sphereBasePoint) :=
    (SimpleGraph.mem_edgeSet _).mp he
  exact SimpleGraph.irrefl (E.cutIncidenceGraph C) (hEq ▸ hadj)

theorem cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.cutEndFactor C a false sphereBasePoint =
        E.cutEndFactor C a true sphereBasePoint ↔
      (E.associatedFactors C).ncard = 1 := by
  constructor
  · intro hEq
    rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
    · exact h1
    · exact absurd hEq
        (E.cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
          C a hcard h2)
  · intro h1
    obtain ⟨N, hN⟩ := Set.ncard_eq_one.mp h1
    have hf : (E.cutEndFactor C a false sphereBasePoint :
        ConnectedClosedOrientedManifold.{u} 3) = N :=
      Set.mem_singleton_iff.mp (Set.mem_of_subset_of_mem hN.le
        (E.cutEndFactor C a false sphereBasePoint).2)
    have ht : (E.cutEndFactor C a true sphereBasePoint :
        ConnectedClosedOrientedManifold.{u} 3) = N :=
      Set.mem_singleton_iff.mp (Set.mem_of_subset_of_mem hN.le
        (E.cutEndFactor C a true sphereBasePoint).2)
    exact Subtype.ext (hf.trans ht.symm)

theorem cutEndFactor_ne_iff_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.cutEndFactor C a false sphereBasePoint ≠
        E.cutEndFactor C a true sphereBasePoint ↔
      (E.associatedFactors C).ncard = 2 := by
  constructor
  · intro hne
    rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
    · exact absurd
        ((E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
          C a hcard).mpr h1) hne
    · exact h2
  · intro h2 hEq
    have h1 := (E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one
      C a hcard).mp hEq
    omega

theorem incidenceCycleRank_eq_one_iff_cutEndFactor_eq_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 1 ↔
      E.cutEndFactor C a false sphereBasePoint =
        E.cutEndFactor C a true sphereBasePoint := by
  rw [E.cutEndFactor_eq_iff_ncard_associatedFactors_eq_one_of_card_cutIndices_eq_one C a hcard]
  have h := E.incidenceCycleRank_add_ncard_associatedFactors C
  constructor <;> intro h1 <;> omega

theorem incidenceCycleRank_eq_zero_iff_cutEndFactor_ne_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) :
    E.incidenceCycleRank C = 0 ↔
      E.cutEndFactor C a false sphereBasePoint ≠
        E.cutEndFactor C a true sphereBasePoint := by
  rw [E.cutEndFactor_ne_iff_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one C a hcard]
  have h := E.incidenceCycleRank_add_ncard_associatedFactors C
  constructor <;> intro h1 <;> omega

theorem cutSphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.cutSphericalGraphSumRealization S := by
  intro C hC
  obtain ⟨b, hb⟩ := (E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mp
    (E.cutComponentGluing_iff_cutComponentCanonicalGluing.mp hglue) C hC
  have huniq := (E.cutCapSummandCanonicalCount_iff_sphericalSummandExponentDetermined S hS).mp
    (E.cutCapSummandCountDetermined_iff_cutCapSummandCanonicalCount.mp hcount)
  rw [huniq C b hb] at hb
  exact hb

theorem cutSphericalGraphSumRealization_singleTube_dichotomy
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutSphericalGraphSumRealization S)
    (C : ConnectedComponents M.Carrier) (hcard : (E.cutIndices C).card = 1) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++ [S])).toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold) := by
  have hC : E.cutIndices C ≠ ∅ := by
    rintro h0
    rw [h0] at hcard
    simp at hcard
  have hb := h C hC
  rcases E.incidenceCycleRank_eq_zero_or_eq_one_of_card_cutIndices_eq_one C hcard with h0 | h1
  · right
    rw [h0] at hb
    simpa using hb
  · left
    rw [h1] at hb
    simpa using hb

theorem exists_cutIndices_card_eq_one_of_subsingleton_index
    [Subsingleton E.tubes.Index] (h : Nonempty E.tubes.Index) :
    ∃ C : ConnectedComponents M.Carrier, (E.cutIndices C).card = 1 := by
  obtain ⟨C, hC⟩ := E.exists_cutIndices_ne_empty_of_nonempty_index h
  exact ⟨C, le_antisymm
    (Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b)
    (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC))⟩

theorem cutComponentSingleTubeGluing_of_forall_cutIndices_eq_empty
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentSingleTubeGluing := by
  intro C hcard
  rw [h C] at hcard
  simp at hcard

theorem cutComponentGluing_and_cutComponentSingleTubeGluing_of_isEmpty_index
    [IsEmpty E.tubes.Index] :
    E.cutComponentGluing ∧ E.cutComponentSingleTubeGluing :=
  ⟨E.cutComponentGluing_of_forall_cutIndices_eq_empty
      fun C => E.cutIndices_eq_empty_of_isEmpty_index C,
    E.cutComponentSingleTubeGluing_of_forall_cutIndices_eq_empty
      fun C => E.cutIndices_eq_empty_of_isEmpty_index C⟩

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentGluingReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentPieceGluing.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace ClosedOrientedManifold

def componentSeparated (X : ClosedOrientedManifold.{u} 3) : Prop :=
  Function.Injective X.component

theorem componentSeparated_of_preconnected (X : ClosedOrientedManifold.{u} 3)
    [PreconnectedSpace X.Carrier] : componentSeparated X :=
  fun _ _ _ => Subsingleton.elim _ _

theorem componentSeparated_of_subtype_cast_val_eq (X : ClosedOrientedManifold.{u} 3)
    (h : ∀ (s t : Set X.Carrier) (H : (↥s : Type u) = ↥t) (x : ↥s),
      ((cast H x : ↥t) : X.Carrier) = x) :
    componentSeparated X := by
  intro c c' hcc
  have hC : (↥(componentSet X c) : Type u) = ↥(componentSet X c') :=
    congrArg (fun Y : ConnectedClosedOrientedManifold.{u} 3 => Y.Carrier) hcc
  have hset : componentSet X c = componentSet X c' := by
    refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have hmem : ((cast hC ⟨x, hx⟩ : ↥(componentSet X c')) : X.Carrier) ∈
          componentSet X c' := (cast hC ⟨x, hx⟩).2
      rwa [h _ _ hC ⟨x, hx⟩] at hmem
    · have hmem : ((cast hC.symm ⟨x, hx⟩ : ↥(componentSet X c)) : X.Carrier) ∈
          componentSet X c := (cast hC.symm ⟨x, hx⟩).2
      rwa [h _ _ hC.symm ⟨x, hx⟩] at hmem
  obtain ⟨x, hx⟩ := componentSet_nonempty X c
  have hx' : x ∈ componentSet X c' := hset ▸ hx
  exact ((mem_componentSet X c x).mp hx).symm.trans ((mem_componentSet X c' x).mp hx')

end ClosedOrientedManifold

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

noncomputable def cappedCutPieceSummands (C : ConnectedComponents M.Carrier) :
    List (ConnectedClosedOrientedManifold.{u} 3) :=
  (E.cappedCutPieceEnumeration C).map fun D => E.capped.component D.1

theorem mem_cappedCutPieceSummands_iff (C : ConnectedComponents M.Carrier)
    (N : ConnectedClosedOrientedManifold.{u} 3) :
    N ∈ E.cappedCutPieceSummands C ↔
      ∃ D : E.cappedCutComponents C, E.capped.component D.1 = N := by
  rw [cappedCutPieceSummands, List.mem_map]
  exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hD⟩,
    fun ⟨D, hD⟩ => ⟨D, E.mem_cappedCutPieceEnumeration C D, hD⟩⟩

theorem exists_orientedDiffeomorph_cappedCutPiece_cappedFactor
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (E.cappedFactor C D).toClosedOrientedManifold) := by
  have hD := (Classical.choose_spec D.2).2
  have h := E.cappedPresentationRealization (Classical.choose D.2)
  rwa [hD] at h

theorem exists_orientedDiffeomorph_cappedCutPiece_of_presentation_eq_inl
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) (x : E.tubes.core)
    (hxD : ConnectedComponents.mk (E.capping.coreInclusion x) = D.1) (q : Q.Carrier)
    (hq : E.presentation (E.capping.coreInclusion x) = Sum.inl q) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold) := by
  obtain ⟨ρ⟩ := E.cappedRetainedPresentationRealization x q hq
  rw [hxD] at ρ
  exact ⟨ρ⟩

theorem exists_orientedDiffeomorph_cappedCutPiece_of_presentation_eq_inr
    (C : ConnectedComponents M.Carrier) (D : E.cappedCutComponents C) (x : E.tubes.core)
    (hxD : ConnectedComponents.mk (E.capping.coreInclusion x) = D.1) (d : E.discarded.Carrier)
    (hd : E.presentation (E.capping.coreInclusion x) = Sum.inr d) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component D.1).toClosedOrientedManifold
      (E.discarded.component (ConnectedComponents.mk d)).toClosedOrientedManifold) := by
  obtain ⟨ρ⟩ := E.cappedDiscardedPresentationRealization x d hd
  rw [hxD] at ρ
  exact ⟨ρ⟩

private theorem forall₂_map_map_of {α β : Type*} (R : β → β → Prop) (f g : α → β) :
    ∀ l : List α, (∀ a, R (f a) (g a)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => List.Forall₂.nil
  | a :: l, h => List.Forall₂.cons (h a) (forall₂_map_map_of R f g l h)

private theorem forall₂_append {β : Type*} {R : β → β → Prop} :
    ∀ {l₁ l₂ l₃ l₄ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ R l₃ l₄ → List.Forall₂ R (l₁ ++ l₃) (l₂ ++ l₄)
  | _, _, _, _, List.Forall₂.nil, h₂ => h₂
  | _, _, _, _, List.Forall₂.cons ha ht, h₂ => List.Forall₂.cons ha (forall₂_append ht h₂)

private theorem forall₂_self {β : Type*} {R : β → β → Prop} (h : ∀ a, R a a) :
    ∀ l : List β, List.Forall₂ R l l
  | [] => List.Forall₂.nil
  | a :: l => List.Forall₂.cons (h a) (forall₂_self h l)

theorem forall₂_cappedCutPieceSummands_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) :
    List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        A.toClosedOrientedManifold B.toClosedOrientedManifold))
      (E.cappedCutPieceSummands C) (E.cappedCutPieceFactors C) :=
  forall₂_map_map_of _ _ _
    (E.cappedCutPieceEnumeration C) fun D =>
      E.exists_orientedDiffeomorph_cappedCutPiece_cappedFactor C D

theorem exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands
    (C : ConnectedComponents M.Carrier) (K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (E.cappedCutPieceSummands C ++ K)).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceFactors C ++ K)).toClosedOrientedManifold) :=
  finiteConnectedSum_congr
    (forall₂_append (E.forall₂_cappedCutPieceSummands_cappedCutPieceFactors C)
      (forall₂_self (fun A =>
        ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩) K))

def cutComponentPieceAssembly (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceSummands C ++
        List.replicate b S)).toClosedOrientedManifold)

theorem cutComponentPieceAssembly_of_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutComponentPieceGluing S) :
    E.cutComponentPieceAssembly S := by
  intro C hC
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands C
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ.symm⟩⟩

theorem cutComponentPieceGluing_of_cutComponentPieceAssembly
    (S : ConnectedClosedOrientedManifold.{u} 3) (h : E.cutComponentPieceAssembly S) :
    E.cutComponentPieceGluing S := by
  intro C hC
  obtain ⟨b, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := E.exists_orientedDiffeomorph_finiteConnectedSum_cappedCutPieceSummands C
    (List.replicate b S)
  exact ⟨b, ⟨ρ.trans σ⟩⟩

theorem cutComponentPieceAssembly_iff_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutComponentPieceAssembly S ↔ E.cutComponentPieceGluing S :=
  ⟨E.cutComponentPieceGluing_of_cutComponentPieceAssembly S,
    E.cutComponentPieceAssembly_of_cutComponentPieceGluing S⟩

theorem sphericalSummandCompletion_of_cutComponentPieceAssembly
    (S : ConnectedClosedOrientedManifold.{u} 3) (C : ConnectedComponents M.Carrier)
    (hinj : Function.Injective (E.cappedFactor C)) (hC : E.cutIndices C ≠ ∅)
    (h : E.cutComponentPieceAssembly S) : ∃ b : ℕ,
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (E.canonicalEnumeration C ++
          List.replicate b S)).toClosedOrientedManifold) :=
  E.sphericalSummandCompletion_of_cutComponentPieceGluing S C hinj hC
    ((E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S).mp h)

theorem cutComponentPieceAssembly_iff_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C)) :
    E.cutComponentPieceAssembly S ↔ E.sphericalSummandCompletion S :=
  (E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S).trans
    (E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).symm

theorem cutComponentPieceAssembly_of_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutSphericalGraphSumRealization S) : E.cutComponentPieceAssembly S :=
  (E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S).mpr
    (E.cutComponentPieceGluing_of_cutSphericalGraphSumRealization S hinj h)

theorem cutSphericalGraphSumRealization_of_cutComponentPieceAssembly_of_exponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutComponentPieceAssembly S) (hdet : E.sphericalSummandExponentDetermined S) :
    E.cutSphericalGraphSumRealization S :=
  E.cutSphericalGraphSumRealization_of_cutComponentPieceGluing_of_exponentDetermined S hinj
    ((E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S).mp h) hdet

theorem cutComponentPieceAssembly_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutComponentPieceAssembly S :=
  fun C hC => absurd (h C) hC

theorem cutComponentPieceAssembly_of_isEmpty_index [IsEmpty E.tubes.Index]
    (S : ConnectedClosedOrientedManifold.{u} 3) : E.cutComponentPieceAssembly S :=
  E.cutComponentPieceAssembly_of_forall_cutIndices_eq_empty S
    fun C => E.cutIndices_eq_empty_of_isEmpty_index C

theorem cutComponentPieceAssembly_iff_of_orientedDiffeomorph
    {S S' : ConnectedClosedOrientedManifold.{u} 3}
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      S.toClosedOrientedManifold S'.toClosedOrientedManifold)) :
    E.cutComponentPieceAssembly S ↔ E.cutComponentPieceAssembly S' :=
  (E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S).trans
    ((E.cutComponentPieceGluing_iff_of_orientedDiffeomorph h).trans
      (E.cutComponentPieceAssembly_iff_cutComponentPieceGluing S').symm)

theorem subsingleton_cappedCutComponents_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    Subsingleton (E.cappedCutComponents C) := by
  refine ⟨fun D D' => ?_⟩
  have hspec : ConnectedComponents.mk ((Classical.choose D.2 : E.tubes.core) : M.Carrier) = C ∧
      ConnectedComponents.mk (E.capping.coreInclusion (Classical.choose D.2)) = D.1 :=
    Classical.choose_spec D.2
  have hspec' : ConnectedComponents.mk ((Classical.choose D'.2 : E.tubes.core) : M.Carrier) = C ∧
      ConnectedComponents.mk (E.capping.coreInclusion (Classical.choose D'.2)) = D'.1 :=
    Classical.choose_spec D'.2
  refine Subtype.ext ?_
  rw [← hspec.2, ← hspec'.2]
  have himg := E.image_coreComponentSet_eq_componentSet C hC
    (x := Classical.choose D.2) hspec.1
  have hmem : E.capping.coreInclusion (Classical.choose D'.2) ∈
      E.capping.coreInclusion '' E.coreComponentSet C :=
    ⟨Classical.choose D'.2, hspec'.1, rfl⟩
  rw [himg, ClosedOrientedManifold.mem_componentSet] at hmem
  exact hmem.symm

theorem injective_cappedFactor_of_subsingleton
    (C : ConnectedComponents M.Carrier) [Subsingleton (E.cappedCutComponents C)] :
    Function.Injective (E.cappedFactor C) := by
  intro A B _
  exact Subsingleton.elim A B

theorem injective_cappedFactor_of_cutIndices_eq_empty
    (C : ConnectedComponents M.Carrier) (hC : E.cutIndices C = ∅) :
    Function.Injective (E.cappedFactor C) :=
  fun A B _ => (E.subsingleton_cappedCutComponents_of_cutIndices_eq_empty C hC).elim A B

def summandSidesSeparated : Prop :=
  ∀ (c : ConnectedComponents Q.Carrier) (c' : ConnectedComponents E.discarded.Carrier),
    Q.component c ≠ E.discarded.component c'

theorem injective_cappedFactor_of_componentSeparated_of_sidesSeparated
    (hQ : ClosedOrientedManifold.componentSeparated Q)
    (hD : ClosedOrientedManifold.componentSeparated E.discarded)
    (hside : E.summandSidesSeparated) (C : ConnectedComponents M.Carrier) :
    Function.Injective (E.cappedFactor C) := by
  have key : ∀ (p p' : E.tubes.core),
      E.outgoingFactor (E.presentation (E.capping.coreInclusion p)) =
        E.outgoingFactor (E.presentation (E.capping.coreInclusion p')) →
      ConnectedComponents.mk (E.presentation (E.capping.coreInclusion p)) =
        ConnectedComponents.mk (E.presentation (E.capping.coreInclusion p')) := by
    intro p p' hfac
    rcases hp : E.presentation (E.capping.coreInclusion p) with q | d
    · rcases hp' : E.presentation (E.capping.coreInclusion p') with q' | d'
      · have hq : ConnectedComponents.mk q = ConnectedComponents.mk q' := by
          rw [hp, hp'] at hfac
          exact hQ hfac
        exact congrArg (Continuous.connectedComponentsMap continuous_inl) hq
      · rw [hp, hp'] at hfac
        exact absurd hfac (hside _ _)
    · rcases hp' : E.presentation (E.capping.coreInclusion p') with q' | d'
      · rw [hp, hp'] at hfac
        exact absurd hfac.symm (hside _ _)
      · have hq : ConnectedComponents.mk d = ConnectedComponents.mk d' := by
          rw [hp, hp'] at hfac
          exact hD hfac
        exact congrArg (Continuous.connectedComponentsMap continuous_inr) hq
  intro D D' hfac
  have hx := (Classical.choose_spec D.2).2
  have hx' := (Classical.choose_spec D'.2).2
  refine E.cappedCutOutputComponent_injective C ?_
  change E.presentation.continuous.connectedComponentsMap D.1 =
    E.presentation.continuous.connectedComponentsMap D'.1
  rw [← hx, ← hx', Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
  exact key _ _ hfac

noncomputable def cappedCutPieceFactorSet (C : ConnectedComponents M.Carrier) :
    Finset (ConnectedClosedOrientedManifold.{u} 3) := by
  classical
  exact (E.cappedCutPieceFactors C).toFinset

theorem mem_cappedCutPieceFactorSet_iff (C : ConnectedComponents M.Carrier)
    (F : ConnectedClosedOrientedManifold.{u} 3) :
    F ∈ E.cappedCutPieceFactorSet C ↔ F ∈ E.associatedFactors C := by
  classical
  have h : E.cappedCutPieceFactorSet C = (E.cappedCutPieceFactors C).toFinset := rfl
  rw [h, List.mem_toFinset, E.mem_cappedCutPieceFactors_iff]

theorem card_cappedCutPieceFactorSet (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorSet C).card = (E.associatedFactors C).ncard := by
  classical
  have h : E.cappedCutPieceFactorSet C = (E.associatedFactors_finite C).toFinset := by
    ext F
    rw [E.mem_cappedCutPieceFactorSet_iff, Set.Finite.mem_toFinset]
  rw [h, Set.ncard_eq_toFinset_card _ (E.associatedFactors_finite C)]

theorem incidenceCycleRank_add_card_cappedCutPieceFactorSet
    (C : ConnectedComponents M.Carrier) :
    E.incidenceCycleRank C + (E.cappedCutPieceFactorSet C).card = (E.cutIndices C).card + 1 := by
  rw [E.card_cappedCutPieceFactorSet C, E.incidenceCycleRank_add_ncard_associatedFactors C]

noncomputable def cappedCutPieceFactorList (C : ConnectedComponents M.Carrier) :
    List (ConnectedClosedOrientedManifold.{u} 3) := by
  classical
  exact (E.cappedCutPieceFactorSet C).toList

theorem nodup_cappedCutPieceFactorList (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorList C).Nodup := by
  classical
  rw [cappedCutPieceFactorList]
  exact (E.cappedCutPieceFactorSet C).nodup_toList

theorem mem_cappedCutPieceFactorList_iff (C : ConnectedComponents M.Carrier)
    (F : ConnectedClosedOrientedManifold.{u} 3) :
    F ∈ E.cappedCutPieceFactorList C ↔ F ∈ E.associatedFactors C := by
  classical
  rw [cappedCutPieceFactorList, Finset.mem_toList, E.mem_cappedCutPieceFactorSet_iff]

theorem cappedCutPieceFactorList_perm_canonicalEnumeration
    (C : ConnectedComponents M.Carrier) :
    (E.cappedCutPieceFactorList C).Perm (E.canonicalEnumeration C) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq (E.nodup_cappedCutPieceFactorList C)
    (E.completeEnumeration_canonicalEnumeration C).1 ?_
  ext F
  simp only [List.mem_toFinset]
  exact ⟨fun h => (E.completeEnumeration_canonicalEnumeration C).2.2 F
      ((E.mem_cappedCutPieceFactorList_iff C F).mp h),
    fun h => (E.mem_cappedCutPieceFactorList_iff C F).mpr
      ((E.completeEnumeration_canonicalEnumeration C).2.1 F h)⟩

def cutComponentPieceDistinctGluing (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ → ∃ b : ℕ,
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.cappedCutPieceFactorList C ++
        List.replicate b S)).toClosedOrientedManifold)

theorem cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutComponentPieceDistinctGluing S ↔ E.sphericalSummandCompletion S := by
  constructor
  · intro h C hC
    obtain ⟨b, ⟨ρ⟩⟩ := h C hC
    obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.cappedCutPieceFactorList_perm_canonicalEnumeration C).append_right
        (List.replicate b S))
    exact ⟨b, ⟨ρ.trans σ⟩⟩
  · intro h C hC
    obtain ⟨b, ⟨ρ⟩⟩ := h C hC
    obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.cappedCutPieceFactorList_perm_canonicalEnumeration C).append_right
        (List.replicate b S))
    exact ⟨b, ⟨ρ.trans σ.symm⟩⟩

theorem cutComponentPieceGluing_iff_cutComponentPieceDistinctGluing
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C)) :
    E.cutComponentPieceGluing S ↔ E.cutComponentPieceDistinctGluing S :=
  (E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).symm.trans
    (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S).symm

theorem cutCoreComponent_ne_of_cutEndFactor_ne
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (z z' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (h : E.cutEndFactor C a false z ≠ E.cutEndFactor C a true z') :
    E.cutCoreComponent C a false z ≠ E.cutCoreComponent C a true z' :=
  fun hcomp => h (Subtype.ext (congrArg (E.cappedFactor C) hcomp))

theorem cutEndFactor_mem_cappedCutPieceFactors
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C) (side : Bool)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (E.cutEndFactor C a side z : ConnectedClosedOrientedManifold.{u} 3) ∈
      E.cappedCutPieceFactors C := by
  rw [E.mem_cappedCutPieceFactors_iff]
  exact (E.cutEndFactor C a side z).2

theorem eq_cutEndFactor_false_or_eq_true_of_card_cutIndices_eq_one
    (C : ConnectedComponents M.Carrier) (a : E.cutIndices C)
    (hcard : (E.cutIndices C).card = 1) (A : ↥(E.associatedFactors C)) :
    A = E.cutEndFactor C a false sphereBasePoint ∨
      A = E.cutEndFactor C a true sphereBasePoint := by
  classical
  rcases E.ncard_associatedFactors_eq_one_or_two_of_card_cutIndices_eq_one C hcard with h1 | h2
  · have hsub : ∀ a ∈ E.associatedFactors C, ∀ b ∈ E.associatedFactors C, a = b :=
      (Set.ncard_le_one (E.associatedFactors_finite C)).mp (by omega)
    exact Or.inl (Subtype.ext (hsub A A.2 (E.cutEndFactor C a false sphereBasePoint)
      (E.cutEndFactor C a false sphereBasePoint).2))
  · have hne := E.cutEndFactor_ne_of_ncard_associatedFactors_eq_two_of_card_cutIndices_eq_one
      C a hcard h2
    have huniv : ({E.cutEndFactor C a false sphereBasePoint,
        E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)) = Set.univ := by
      have hcardV : Nat.card ↥(E.associatedFactors C) ≤ 2 := by
        have hle := (E.cutIncidenceGraph_connected C).card_vert_le_card_edgeSet_add_one
        have hedge : Nat.card ↥((E.cutIncidenceGraph C).edgeSet) ≤ 1 := by
          have h := E.ncard_edgeSet_le_card_cutIndices C
          rw [hcard] at h
          simpa only [Nat.card_coe_set_eq] using h
        omega
      have hpair : ({E.cutEndFactor C a false sphereBasePoint,
          E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)).ncard = 2 :=
        Set.ncard_pair hne
      let _ : Fintype ↥(E.associatedFactors C) := (E.associatedFactors_finite C).fintype
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
      rw [hpair, Set.ncard_univ]
      exact hcardV
    have hmem : A ∈ ({E.cutEndFactor C a false sphereBasePoint,
        E.cutEndFactor C a true sphereBasePoint} : Set ↥(E.associatedFactors C)) :=
      huniv ▸ Set.mem_univ A
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem

theorem cutComponentPieceAssembly_of_singleTube_dichotomy
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (hcard : ∀ C : ConnectedComponents M.Carrier,
      E.cutIndices C ≠ ∅ → (E.cutIndices C).card = 1)
    (hsphere : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
      E.incidenceCycleRank C = 1 →
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.cappedCutPieceSummands C ++
            [S])).toClosedOrientedManifold))
    (hsplit : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
      E.incidenceCycleRank C = 0 →
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (M.component C).toClosedOrientedManifold
          (finiteConnectedSum (E.cappedCutPieceSummands C)).toClosedOrientedManifold)) :
    E.cutComponentPieceAssembly S := by
  intro C hC
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hC
  have h1 := hcard C hC
  by_cases h : E.cutEndFactor C ⟨a, ha⟩ false sphereBasePoint =
      E.cutEndFactor C ⟨a, ha⟩ true sphereBasePoint
  · have hcyc := (E.incidenceCycleRank_eq_one_iff_cutEndFactor_eq_of_card_cutIndices_eq_one
      C ⟨a, ha⟩ h1).mpr h
    exact ⟨1, by simpa using hsphere C hC hcyc⟩
  · have hcyc := (E.incidenceCycleRank_eq_zero_iff_cutEndFactor_ne_of_card_cutIndices_eq_one
      C ⟨a, ha⟩ h1).mpr h
    exact ⟨0, by simpa using hsplit C hC hcyc⟩

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapCutComponentPieceGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PartialGraphRealization.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Tube" => S2 × Set.Icc (-2 : ℝ) 2

local instance partialGraphClosedCellCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance partialGraphClosedCellIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

structure MarkedBall (N : ClosedOrientedManifold.{u} 3) where
  ball : ClosedCell 3 → N.Carrier
  ball_embedding : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ ball
  neighborhood : Set N.Carrier
  isOpen_neighborhood : IsOpen neighborhood
  range_ball_subset_neighborhood : range ball ⊆ neighborhood

namespace MarkedBall

variable {N : ClosedOrientedManifold.{u} 3}

def boundary (B : MarkedBall N) : S2 → N.Carrier := B.ball ∘ sphereToClosedCell

theorem boundary_mem_neighborhood (B : MarkedBall N) (z : S2) : B.boundary z ∈ B.neighborhood :=
  B.range_ball_subset_neighborhood (mem_range_self (sphereToClosedCell z))

end MarkedBall

structure MarkedManifoldGraph where
  Vertex : Type u
  Edge : Type u
  vertexFintype : Fintype Vertex
  edgeFintype : Fintype Edge
  edgeDecidableEq : DecidableEq Edge
  endpoint : Edge → Bool → Vertex
  vertexManifold : Vertex → ConnectedClosedOrientedManifold.{u} 3
  flag : (e : Edge) → (b : Bool) →
    MarkedBall (vertexManifold (endpoint e b)).toClosedOrientedManifold
  flag_neighborhood_disjoint : ∀ (v : Vertex)
      (f f' : {p : Edge × Bool // endpoint p.1 p.2 = v}), f ≠ f' →
      Disjoint (f.2 ▸ (flag f.1.1 f.1.2).neighborhood) (f'.2 ▸ (flag f'.1.1 f'.1.2).neighborhood)
  attach : (e : Edge) → (b : Bool) → S2 → (vertexManifold (endpoint e b)).Carrier
  attach_eq : ∀ (e : Edge) (b : Bool) (z : S2),
    attach e b z = (flag e b).ball (sphereToClosedCell z)

attribute [instance] MarkedManifoldGraph.vertexFintype MarkedManifoldGraph.edgeFintype
  MarkedManifoldGraph.edgeDecidableEq

private theorem reachable_sup_edge_of_walk {V : Type u} {H : SimpleGraph V} {a b : V} :
    ∀ {u v : V}, (H ⊔ SimpleGraph.edge a b).Walk u v →
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable v b) ∨
        (H.Reachable u b ∧ H.Reachable v a)
  | _, _, .nil => Or.inl (SimpleGraph.Reachable.refl _)
  | _, _, .cons hadj p => by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
    have ih := reachable_sup_edge_of_walk p
    rcases hadj with hadj | ⟨hmem, _⟩
    · have huw : H.Reachable _ _ := hadj.reachable
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (huw.trans h)
      · exact Or.inr (Or.inl ⟨huw.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨huw.trans h1, h2⟩)
    · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2.symm
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h.symm⟩)
        · exact Or.inl h2.symm
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)

private theorem connectedComponents_mk_eq_of_preconnectedSpace {α : Type u} [TopologicalSpace α]
    (h : PreconnectedSpace α) (x y : α) : ConnectedComponents.mk x = ConnectedComponents.mk y :=
  @Subsingleton.elim _ (@ConnectedComponents.subsingleton α inferInstance h) x y

theorem reachable_sup_edge_iff {V : Type u} (H : SimpleGraph V) (a b u v : V) :
    (H ⊔ SimpleGraph.edge a b).Reachable u v ↔
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable v b) ∨
        (H.Reachable u b ∧ H.Reachable v a) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨p⟩ := h
    exact reachable_sup_edge_of_walk p
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · by_cases hab : a = b
      · subst hab
        exact (h1.mono le_sup_left).trans (h2.mono le_sup_left).symm
      · refine (h1.mono le_sup_left).trans ((SimpleGraph.Adj.reachable ?_).trans
          (h2.mono le_sup_left).symm)
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · by_cases hab : a = b
      · subst hab
        exact (h1.mono le_sup_left).trans (h2.mono le_sup_left).symm
      · refine (h1.mono le_sup_left).trans ((SimpleGraph.Adj.reachable ?_).trans
          (h2.mono le_sup_left).symm)
        rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
        exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hab⟩

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

def source (e : G.Edge) : G.Vertex := G.endpoint e false

def target (e : G.Edge) : G.Vertex := G.endpoint e true

def removedBallSet (S : Finset G.Edge) (v : G.Vertex) : Set (G.vertexManifold v).Carrier :=
  {x | ∃ (e : G.Edge) (_ : e ∈ S) (b : Bool) (h : G.endpoint e b = v),
    x ∈ h ▸ (range (G.flag e b).ball \
      range ((G.flag e b).ball ∘ sphereToClosedCell))}

abbrev puncturedCarrier (S : Finset G.Edge) (v : G.Vertex) : Type u :=
  {x : (G.vertexManifold v).Carrier // x ∉ G.removedBallSet S v}

abbrev cylinderCarrier (_ : G.Edge) : Type := Tube

def gluedEdges (S : Finset G.Edge) : Finset G.Edge := S

def remainingEdges (S : Finset G.Edge) : Finset G.Edge := Sᶜ

theorem mem_gluedEdges (S : Finset G.Edge) (e : G.Edge) : e ∈ G.gluedEdges S ↔ e ∈ S :=
  Iff.rfl

theorem mem_remainingEdges (S : Finset G.Edge) (e : G.Edge) :
    e ∈ G.remainingEdges S ↔ e ∉ S := Finset.mem_compl

theorem remainingEdges_insert (S : Finset G.Edge) (e : G.Edge) :
    G.remainingEdges (insert e S) = (G.remainingEdges S).erase e := by
  ext f
  simp only [remainingEdges, Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem mem_remainingEdges_insert (S : Finset G.Edge) (e f : G.Edge) :
    f ∈ G.remainingEdges (insert e S) ↔ f ≠ e ∧ f ∈ G.remainingEdges S := by
  rw [remainingEdges_insert, Finset.mem_erase]

def processedGraph (S : Finset G.Edge) : SimpleGraph G.Vertex :=
  S.sup fun e => SimpleGraph.edge (G.source e) (G.target e)

theorem processedGraph_insert (S : Finset G.Edge) (e : G.Edge) :
    G.processedGraph (insert e S) =
      SimpleGraph.edge (G.source e) (G.target e) ⊔ G.processedGraph S :=
  Finset.sup_insert

theorem processedGraph_mono {S T : Finset G.Edge} (h : S ⊆ T) :
    G.processedGraph S ≤ G.processedGraph T := by
  rw [processedGraph, processedGraph]
  refine Finset.sup_le fun e he => ?_
  exact Finset.le_sup (f := fun e => SimpleGraph.edge (G.source e) (G.target e)) (h he)

theorem processedGraph_reachable_insert (S : Finset G.Edge) (e : G.Edge) (u v : G.Vertex) :
    (G.processedGraph (insert e S)).Reachable u v ↔
      (G.processedGraph S).Reachable u v ∨
        ((G.processedGraph S).Reachable u (G.source e) ∧
          (G.processedGraph S).Reachable v (G.target e)) ∨
        ((G.processedGraph S).Reachable u (G.target e) ∧
          (G.processedGraph S).Reachable v (G.source e)) := by
  rw [G.processedGraph_insert S e, sup_comm]
  exact reachable_sup_edge_iff (G.processedGraph S) (G.source e) (G.target e) u v

theorem reachable_source_target_insert (S : Finset G.Edge) (e : G.Edge) :
    (G.processedGraph (insert e S)).Reachable (G.source e) (G.target e) :=
  (G.processedGraph_reachable_insert S e _ _).mpr
    (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩))

theorem not_reachable_insert_of_not_reachable (S : Finset G.Edge) (e : G.Edge) {u v : G.Vertex}
    (huv : ¬ (G.processedGraph S).Reachable u v)
    (h1 : ¬ (G.processedGraph S).Reachable u (G.source e))
    (h2 : ¬ (G.processedGraph S).Reachable u (G.target e)) :
    ¬ (G.processedGraph (insert e S)).Reachable u v := by
  rw [G.processedGraph_reachable_insert S e]
  rintro (h | ⟨h1', -⟩ | ⟨h1', -⟩)
  exacts [huv h, h1 h1', h2 h1']

abbrev twoVertex (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) : MarkedManifoldGraph.{0} where
  Vertex := Bool
  Edge := PUnit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun _ b => b
  vertexManifold := fun _ => N
  flag := fun _ b => if b then B' else B
  flag_neighborhood_disjoint := fun v f f' hne => by
    refine absurd (Subtype.ext ?_) hne
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact f.2.trans f'.2.symm
  attach := fun _ b => (if b then B' else B).ball ∘ sphereToClosedCell
  attach_eq := fun _ _ _ => rfl

theorem processedGraph_empty_twoVertex (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) :
    (twoVertex N B B').processedGraph (∅ : Finset PUnit) = ⊥ :=
  Finset.sup_empty

theorem not_reachable_twoVertex_empty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) :
    ¬ ((twoVertex N B B').processedGraph ∅).Reachable false true := by
  rw [processedGraph_empty_twoVertex, SimpleGraph.reachable_bot]
  exact Bool.false_ne_true

theorem reachable_twoVertex_insert (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) :
    ((twoVertex N B B').processedGraph
      (insert PUnit.unit (∅ : Finset PUnit))).Reachable false true :=
  (twoVertex N B B').reachable_source_target_insert ∅ PUnit.unit

end MarkedManifoldGraph

structure PartialRealization (G : MarkedManifoldGraph.{u}) (S : Finset G.Edge) where
  realization : ClosedOrientedManifold.{u} 3
  vertexPiece : (v : G.Vertex) → C(G.puncturedCarrier S v, realization.Carrier)
  cylinderPiece : (e : G.Edge) → e ∈ S → C(G.cylinderCarrier e, realization.Carrier)
  survivingFlag : (e : G.Edge) → e ∉ S → MarkedBall realization
  covers : ∀ x : realization.Carrier,
    (∃ (v : G.Vertex) (y : G.puncturedCarrier S v), vertexPiece v y = x) ∨
    (∃ (e : G.Edge) (he : e ∈ S) (y : G.cylinderCarrier e), cylinderPiece e he y = x)
  survivingFlag_neighborhood_disjoint : ∀ (e e' : G.Edge) (he : e ∉ S) (he' : e' ∉ S), e ≠ e' →
    Disjoint (survivingFlag e he).neighborhood (survivingFlag e' he').neighborhood

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge} (P : PartialRealization G S)

def survivingFlags (e : {e : G.Edge // e ∉ S}) : MarkedBall P.realization :=
  P.survivingFlag e.1 e.2

def assignedToProcessedComponents : Prop :=
  ∀ (v v' : G.Vertex) (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v'),
    P.vertexPiece v y = P.vertexPiece v' y' → (G.processedGraph S).Reachable v v'

def componentCorrespondence : Prop :=
  ∀ (v v' : G.Vertex) (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v'),
    ConnectedComponents.mk (P.vertexPiece v y) = ConnectedComponents.mk (P.vertexPiece v' y') ↔
      (G.processedGraph S).Reachable v v'

theorem assignedToProcessedComponents_of_componentCorrespondence (h : P.componentCorrespondence) :
    P.assignedToProcessedComponents :=
  fun v v' y y' hv => (h v v' y y').mp (by simpa using congrArg ConnectedComponents.mk hv)

theorem component_eq_of_reachable (h : P.componentCorrespondence) {v v' : G.Vertex}
    (hv : (G.processedGraph S).Reachable v v')
    (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v') :
    ConnectedComponents.mk (P.vertexPiece v y) = ConnectedComponents.mk (P.vertexPiece v' y') :=
  (h v v' y y').mpr hv

theorem component_eq_source_target_insert (e : G.Edge)
    (P : PartialRealization G (insert e S)) (h : P.componentCorrespondence)
    (y : G.puncturedCarrier (insert e S) (G.source e))
    (y' : G.puncturedCarrier (insert e S) (G.target e)) :
    ConnectedComponents.mk (P.vertexPiece (G.source e) y) =
      ConnectedComponents.mk (P.vertexPiece (G.target e) y') :=
  P.component_eq_of_reachable h (G.reachable_source_target_insert S e) y y'

def IsConnectedSumPresentable (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  ∃ b : ℕ, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
    (finiteConnectedSum (Vlist ++ List.replicate b Z)).toClosedOrientedManifold)

def IsPartialInvariant (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  P.IsConnectedSumPresentable Z Vlist ∧ P.componentCorrespondence

end PartialRealization

namespace MarkedManifoldGraph

abbrev oneVertex (N : ConnectedClosedOrientedManifold.{u} 3) : MarkedManifoldGraph.{u} where
  Vertex := PUnit
  Edge := PEmpty.{u + 1}
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun e => PEmpty.elim e
  vertexManifold := fun _ => N
  flag := fun e => PEmpty.elim e
  flag_neighborhood_disjoint := fun _ f => PEmpty.elim f.1.1
  attach := fun e => PEmpty.elim e
  attach_eq := fun e => PEmpty.elim e

end MarkedManifoldGraph

namespace PartialRealization

def oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    PartialRealization (MarkedManifoldGraph.oneVertex N) ∅ where
  realization := N.toClosedOrientedManifold
  vertexPiece := fun _ => ⟨Subtype.val, continuous_subtype_val⟩
  cylinderPiece := fun e => PEmpty.elim e
  survivingFlag := fun e => PEmpty.elim e
  covers := fun x =>
    Or.inl ⟨PUnit.unit, ⟨x, by rintro ⟨e, -, -⟩; exact PEmpty.elim e⟩, rfl⟩
  survivingFlag_neighborhood_disjoint := fun e => PEmpty.elim e

theorem componentCorrespondence_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    (oneVertexEmpty N).componentCorrespondence := by
  have hpre : PreconnectedSpace (oneVertexEmpty N).realization.Carrier :=
    inferInstanceAs (PreconnectedSpace N.Carrier)
  intro v v' y y'
  constructor
  · intro _
    exact SimpleGraph.Reachable.refl v
  · intro _
    exact connectedComponents_mk_eq_of_preconnectedSpace hpre _ _

theorem nonempty_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (PartialRealization (MarkedManifoldGraph.oneVertex N) ∅) :=
  ⟨oneVertexEmpty N⟩

theorem remainingEdges_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    (MarkedManifoldGraph.oneVertex N).remainingEdges (∅ : Finset PEmpty.{u + 1}) = ∅ :=
  rfl

theorem orientedDiffeomorph_oneVertexEmpty (N : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph (oneVertexEmpty N).realization
      (finiteConnectedSum [N]).toClosedOrientedManifold) :=
  ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩

end PartialRealization

structure PartialStepLaw (G : MarkedManifoldGraph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop where
  initial : ∃ P : PartialRealization G ∅, P.IsPartialInvariant Z Vlist
  step : ∀ (S : Finset G.Edge) (P : PartialRealization G S) (e : G.Edge), e ∉ S →
    P.IsPartialInvariant Z Vlist →
      ∃ P' : PartialRealization G (insert e S), P'.IsPartialInvariant Z Vlist

theorem exists_invariant_of_stepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3}
    {Vlist : List (ConnectedClosedOrientedManifold.{u} 3)}
    (h : PartialStepLaw G Z Vlist) (S : Finset G.Edge) :
    ∃ P : PartialRealization G S, P.IsPartialInvariant Z Vlist := by
  induction S using Finset.induction_on with
  | empty => exact h.initial
  | insert e S he ih =>
    obtain ⟨P, hP⟩ := ih
    exact h.step S P e he hP

theorem exists_connectedSumPresentation_full_of_stepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3}
    {Vlist : List (ConnectedClosedOrientedManifold.{u} 3)}
    (h : PartialStepLaw G Z Vlist) :
    ∃ (P : PartialRealization G Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum (Vlist ++ List.replicate b Z)).toClosedOrientedManifold) := by
  obtain ⟨P, hpres, -⟩ := exists_invariant_of_stepLaw h Finset.univ
  exact ⟨P, hpres⟩

theorem oneVertexStepLaw (N : ConnectedClosedOrientedManifold.{u} 3)
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    PartialStepLaw (MarkedManifoldGraph.oneVertex N) Z [N] where
  initial := ⟨PartialRealization.oneVertexEmpty N,
    ⟨0, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩,
    PartialRealization.componentCorrespondence_oneVertexEmpty N⟩
  step := fun _ _ e _ _ => PEmpty.elim e

theorem exists_connectedSumPresentation_oneVertex_of_stepLaw
    (N Z : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ (P : PartialRealization (MarkedManifoldGraph.oneVertex N) Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum ([N] ++ List.replicate b Z)).toClosedOrientedManifold) :=
  exists_connectedSumPresentation_full_of_stepLaw (oneVertexStepLaw N Z)

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3}

def ComponentPresentationData (E : SphericalCutCapTransition M Q)
    (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ C : ConnectedComponents M.Carrier, E.cutIndices C ≠ ∅ →
    ∃ (L : List (ConnectedClosedOrientedManifold.{u} 3)) (b : ℕ),
      List.Forall₂ (fun (A B : ConnectedClosedOrientedManifold.{u} 3) =>
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph A.toClosedOrientedManifold
          B.toClosedOrientedManifold)) L (E.cappedCutPieceFactorList C) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (L ++ List.replicate b S)).toClosedOrientedManifold)

theorem componentPresentationData_of_cutComponentPieceDistinctGluing
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.cutComponentPieceDistinctGluing S) : E.ComponentPresentationData S := by
  intro C hC
  obtain ⟨b, hb⟩ := h C hC
  exact ⟨E.cappedCutPieceFactorList C, b, List.forall₂_same.mpr fun A _ =>
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩, hb⟩

theorem cutComponentPieceDistinctGluing_of_componentPresentationData
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.ComponentPresentationData S) : E.cutComponentPieceDistinctGluing S := by
  intro C hC
  obtain ⟨L, b, hL, ⟨ρ⟩⟩ := h C hC
  obtain ⟨σ⟩ := finiteConnectedSum_congr
    (List.rel_append hL (List.forall₂_same.mpr fun A _ =>
      ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl A.toClosedOrientedManifold⟩))
  exact ⟨b, ⟨ρ.trans σ⟩⟩

theorem sphericalSummandCompletion_of_componentPresentationData
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.ComponentPresentationData S) : E.sphericalSummandCompletion S :=
  (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S).mp
    (E.cutComponentPieceDistinctGluing_of_componentPresentationData S h)

theorem componentPresentationData_iff_cutComponentPieceDistinctGluing
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.ComponentPresentationData S ↔ E.cutComponentPieceDistinctGluing S :=
  ⟨E.cutComponentPieceDistinctGluing_of_componentPresentationData S,
    E.componentPresentationData_of_cutComponentPieceDistinctGluing S⟩

theorem componentPresentationData_of_forall_cutIndices_eq_empty
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.ComponentPresentationData S :=
  E.componentPresentationData_of_cutComponentPieceDistinctGluing S
    ((E.cutComponentPieceGluing_iff_cutComponentPieceDistinctGluing S
        fun C => E.injective_cappedFactor_of_cutIndices_eq_empty C (h C)).mp
      (E.cutComponentPieceGluing_of_forall_cutIndices_eq_empty S h))

theorem componentPresentationData_iff_sphericalSummandCompletion
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.ComponentPresentationData S ↔ E.sphericalSummandCompletion S :=
  (E.componentPresentationData_iff_cutComponentPieceDistinctGluing S).trans
    (E.cutComponentPieceDistinctGluing_iff_sphericalSummandCompletion S)

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PartialGraphRealization.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/PartialRealizationAnalytic.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u v w

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Tube" => S² × Set.Icc (-2 : ℝ) 2

namespace MarkedBall

variable {N : ClosedOrientedManifold.{u} 3}

theorem disjoint_range_ball {B B' : MarkedBall N} (h : Disjoint B.neighborhood B'.neighborhood) :
    Disjoint (range B.ball) (range B'.ball) :=
  h.mono B.range_ball_subset_neighborhood B'.range_ball_subset_neighborhood

theorem boundary_not_mem_own_interior (B : MarkedBall N) (z : S²) :
    B.boundary z ∉ (range B.ball \ range (B.ball ∘ sphereToClosedCell)) :=
  fun hx => hx.2 (mem_range_self (f := B.ball ∘ sphereToClosedCell) z)

end MarkedBall

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

theorem mem_flagBall_cast_iff (e : G.Edge) (b : Bool) (v : G.Vertex)
    (hv : G.endpoint e b = v) (x : (G.vertexManifold v).Carrier) :
    (x ∈ hv ▸ range (G.flag e b).ball) ↔ (hv.symm ▸ x ∈ range (G.flag e b).ball) := by
  cases hv
  exact Iff.rfl

theorem mem_flagInterior_cast_iff (e : G.Edge) (b : Bool) (v : G.Vertex)
    (hv : G.endpoint e b = v) (x : (G.vertexManifold v).Carrier) :
    (x ∈ hv ▸ (range (G.flag e b).ball \
        range ((G.flag e b).ball ∘ sphereToClosedCell))) ↔
      (hv.symm ▸ x ∈ range (G.flag e b).ball \
        range ((G.flag e b).ball ∘ sphereToClosedCell)) := by
  cases hv
  exact Iff.rfl

theorem flagBall_cast_subset_neighborhood (e : G.Edge) (b : Bool) (v : G.Vertex)
    (hv : G.endpoint e b = v) :
    hv ▸ range (G.flag e b).ball ⊆ hv ▸ (G.flag e b).neighborhood := by
  cases hv
  exact (G.flag e b).range_ball_subset_neighborhood

theorem flagBoundary_not_mem_own_flagInterior_cast (e : G.Edge) (b : Bool)
    (hv : G.endpoint e b = G.endpoint e b) (z : S²) :
    ¬ ((G.flag e b).ball (sphereToClosedCell z) ∈ hv ▸
      (range (G.flag e b).ball \ range ((G.flag e b).ball ∘ sphereToClosedCell))) := by
  intro hx
  rw [Subsingleton.elim hv rfl] at hx
  exact hx.2 (mem_range_self (f := (G.flag e b).ball ∘ sphereToClosedCell) z)

theorem flagBoundary_not_mem_removedBallSet (S : Finset G.Edge) (e : G.Edge) (b : Bool)
    (z : S²) :
    (G.flag e b).boundary z ∉ G.removedBallSet S (G.endpoint e b) := by
  rintro ⟨e', he', b', hv', hmem⟩
  by_cases hsame : (e, b) = (e', b')
  · cases hsame
    exact flagBoundary_not_mem_own_flagInterior_cast G e b hv' z hmem
  · have hne : (⟨(e, b), rfl⟩ :
        {p : G.Edge × Bool // G.endpoint p.1 p.2 = G.endpoint e b}) ≠
        ⟨(e', b'), hv'⟩ := fun hh => hsame (congrArg Subtype.val hh)
    have hdisj := G.flag_neighborhood_disjoint (G.endpoint e b) ⟨(e, b), rfl⟩ ⟨(e', b'), hv'⟩ hne
    have hball : Disjoint (range (G.flag e b).ball)
        (hv' ▸ range (G.flag e' b').ball) :=
      hdisj.mono (G.flag e b).range_ball_subset_neighborhood
        (flagBall_cast_subset_neighborhood G e' b' (G.endpoint e b) hv')
    refine Set.disjoint_left.mp hball
      (mem_range_self (f := (G.flag e b).ball) (sphereToClosedCell z)) ?_
    exact (mem_flagBall_cast_iff G e' b' (G.endpoint e b) hv' _).mpr
      (((mem_flagInterior_cast_iff G e' b' (G.endpoint e b) hv' _).mp hmem).1)

theorem flagBall_not_mem_removedBallSet (S : Finset G.Edge) (e : G.Edge) (b : Bool)
    (he : e ∉ S) (x : ClosedCell 3) :
    (G.flag e b).ball x ∉ G.removedBallSet S (G.endpoint e b) := by
  rintro ⟨e', he', b', hv', hmem⟩
  have hne : (⟨(e, b), rfl⟩ :
      {p : G.Edge × Bool // G.endpoint p.1 p.2 = G.endpoint e b}) ≠
      ⟨(e', b'), hv'⟩ := by
    intro hh
    have hv : e = e' := congrArg (fun p : G.Edge × Bool => p.1) (congrArg Subtype.val hh)
    exact he (hv ▸ he')
  have hdisj := G.flag_neighborhood_disjoint (G.endpoint e b) ⟨(e, b), rfl⟩ ⟨(e', b'), hv'⟩ hne
  have hball : Disjoint (range (G.flag e b).ball)
      (hv' ▸ range (G.flag e' b').ball) :=
    hdisj.mono (G.flag e b).range_ball_subset_neighborhood
      (flagBall_cast_subset_neighborhood G e' b' (G.endpoint e b) hv')
  refine Set.disjoint_left.mp hball (mem_range_self (f := (G.flag e b).ball) x) ?_
  exact (mem_flagBall_cast_iff G e' b' (G.endpoint e b) hv' _).mpr
    (((mem_flagInterior_cast_iff G e' b' (G.endpoint e b) hv' _).mp hmem).1)

def flagBoundaryPoint (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²) :
    G.puncturedCarrier S (G.endpoint e b) :=
  ⟨(G.flag e b).boundary z, G.flagBoundary_not_mem_removedBallSet S e b z⟩

def flagBallPoint (S : Finset G.Edge) (e : G.Edge) (b : Bool) (he : e ∉ S)
    (x : ClosedCell 3) : G.puncturedCarrier S (G.endpoint e b) :=
  ⟨(G.flag e b).ball x, G.flagBall_not_mem_removedBallSet S e b he x⟩

theorem flagBoundaryPoint_coe (S : Finset G.Edge) (e : G.Edge) (b : Bool) (z : S²) :
    (G.flagBoundaryPoint S e b z).1 = (G.flag e b).boundary z := rfl

theorem flagBallPoint_coe (S : Finset G.Edge) (e : G.Edge) (b : Bool) (he : e ∉ S)
    (x : ClosedCell 3) : (G.flagBallPoint S e b he x).1 = (G.flag e b).ball x := rfl

end MarkedManifoldGraph

def tubeEndLevel (b : Bool) : Set.Icc (-2 : ℝ) 2 :=
  if b then ⟨2, by norm_num⟩ else ⟨-2, by norm_num⟩

@[simp] theorem tubeEndLevel_false : tubeEndLevel false = ⟨-2, by norm_num⟩ := rfl

@[simp] theorem tubeEndLevel_true : tubeEndLevel true = ⟨2, by norm_num⟩ := rfl

def sphereBasePoint : S² := ⟨EuclideanSpace.single 0 1, by simp⟩

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

abbrev stepCarrier (S : Finset G.Edge) (e : G.Edge) : Type u :=
  G.puncturedCarrier (insert e S) (G.endpoint e false) ⊕ Tube ⊕
    G.puncturedCarrier (insert e S) (G.endpoint e true)

def stepRel (S : Finset G.Edge) (e : G.Edge) :
    G.stepCarrier S e → G.stepCarrier S e → Prop :=
  fun x y =>
    (∃ z : S², x = Sum.inl (G.flagBoundaryPoint (insert e S) e false z) ∧
      y = Sum.inr (Sum.inl (z, tubeEndLevel false))) ∨
    (∃ z : S², y = Sum.inl (G.flagBoundaryPoint (insert e S) e false z) ∧
      x = Sum.inr (Sum.inl (z, tubeEndLevel false))) ∨
    (∃ z : S², x = Sum.inr (Sum.inl (z, tubeEndLevel true)) ∧
      y = Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z))) ∨
    (∃ z : S², y = Sum.inr (Sum.inl (z, tubeEndLevel true)) ∧
      x = Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z)))

abbrev stepQuotient (S : Finset G.Edge) (e : G.Edge) : Type u := Quot (G.stepRel S e)

def stepQuotientMap (S : Finset G.Edge) (e : G.Edge) :
    C(G.stepCarrier S e, G.stepQuotient S e) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem stepQuotientMap_isQuotientMap (S : Finset G.Edge) (e : G.Edge) :
    Topology.IsQuotientMap (G.stepQuotientMap S e :
      G.stepCarrier S e → G.stepQuotient S e) :=
  isQuotientMap_quot_mk

theorem stepQuotient_seam_source (S : Finset G.Edge) (e : G.Edge) (z : S²) :
    Quot.mk (G.stepRel S e) (Sum.inl (G.flagBoundaryPoint (insert e S) e false z)) =
      Quot.mk (G.stepRel S e) (Sum.inr (Sum.inl (z, tubeEndLevel false))) :=
  Quot.sound (Or.inl ⟨z, rfl, rfl⟩)

theorem stepQuotient_seam_target (S : Finset G.Edge) (e : G.Edge) (z : S²) :
    Quot.mk (G.stepRel S e) (Sum.inr (Sum.inl (z, tubeEndLevel true))) =
      Quot.mk (G.stepRel S e) (Sum.inr (Sum.inr (G.flagBoundaryPoint (insert e S) e true z))) :=
  Quot.sound (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))

theorem nonempty_stepQuotient (S : Finset G.Edge) (e : G.Edge) :
    Nonempty (G.stepQuotient S e) :=
  ⟨Quot.mk (G.stepRel S e)
    (Sum.inl (G.flagBoundaryPoint (insert e S) e false sphereBasePoint))⟩

theorem stepQuotient_seam_source_sphereBasePoint (S : Finset G.Edge) (e : G.Edge) :
    Quot.mk (G.stepRel S e)
        (Sum.inl (G.flagBoundaryPoint (insert e S) e false sphereBasePoint)) =
      Quot.mk (G.stepRel S e) (Sum.inr (Sum.inl (sphereBasePoint, tubeEndLevel false))) :=
  G.stepQuotient_seam_source S e sphereBasePoint

theorem adjunctionCell_flagBoundaryPoint_eq_adjunctionLower (S : Finset G.Edge) (e : G.Edge)
    (z : S²) :
    adjunctionCell (G.flagBoundaryPoint (insert e S) e false)
        (fun z : S² => (z, tubeEndLevel false))
        (G.flagBoundaryPoint (insert e S) e false z) =
      adjunctionLower (i := G.flagBoundaryPoint (insert e S) e false)
        (fun z : S² => (z, tubeEndLevel false)) (z, tubeEndLevel false) :=
  adjunction_coherence _ _ z

end MarkedManifoldGraph

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge}

def cylinderEnd (P : PartialRealization G S) (e : G.Edge) (he : e ∈ S) (b : Bool) :
    S² → P.realization.Carrier :=
  fun z => P.cylinderPiece e he (z, tubeEndLevel b)

def SeamEquation (P : PartialRealization G S) (e : G.Edge) (he : e ∈ S) : Prop :=
  (∀ z : S², P.cylinderEnd e he false z =
      P.vertexPiece (G.endpoint e false) (G.flagBoundaryPoint S e false z)) ∧
    (∀ z : S², P.cylinderEnd e he true z =
      P.vertexPiece (G.endpoint e true) (G.flagBoundaryPoint S e true z))

theorem range_cylinderEnd_source_eq (P : PartialRealization G S) (e : G.Edge) (he : e ∈ S)
    (h : P.SeamEquation e he) :
    range (P.cylinderEnd e he false) =
      range (fun z : S² => P.vertexPiece (G.endpoint e false) (G.flagBoundaryPoint S e false z)) :=
  congrArg range (funext h.1)

theorem range_cylinderEnd_target_eq (P : PartialRealization G S) (e : G.Edge) (he : e ∈ S)
    (h : P.SeamEquation e he) :
    range (P.cylinderEnd e he true) =
      range (fun z : S² => P.vertexPiece (G.endpoint e true) (G.flagBoundaryPoint S e true z)) :=
  congrArg range (funext h.2)

theorem range_cylinderEnd_source_subset_vertexPiece (P : PartialRealization G S) (e : G.Edge)
    (he : e ∈ S) (h : P.SeamEquation e he) :
    range (P.cylinderEnd e he false) ⊆ range (P.vertexPiece (G.endpoint e false)) :=
  fun _ ⟨z, hz⟩ => ⟨G.flagBoundaryPoint S e false z, (h.1 z).symm.trans hz⟩

theorem range_cylinderEnd_target_subset_vertexPiece (P : PartialRealization G S) (e : G.Edge)
    (he : e ∈ S) (h : P.SeamEquation e he) :
    range (P.cylinderEnd e he true) ⊆ range (P.vertexPiece (G.endpoint e true)) :=
  fun _ ⟨z, hz⟩ => ⟨G.flagBoundaryPoint S e true z, (h.2 z).symm.trans hz⟩

variable {e : G.Edge}

def stepMap (P : PartialRealization G (insert e S)) :
    G.stepCarrier S e → P.realization.Carrier :=
  Sum.elim (P.vertexPiece (G.endpoint e false))
    (Sum.elim (P.cylinderPiece e (Finset.mem_insert_self e S))
      (P.vertexPiece (G.endpoint e true)))

@[simp] theorem stepMap_left (P : PartialRealization G (insert e S))
    (y : G.puncturedCarrier (insert e S) (G.endpoint e false)) :
    P.stepMap (Sum.inl y) = P.vertexPiece (G.endpoint e false) y := rfl

@[simp] theorem stepMap_cylinder (P : PartialRealization G (insert e S))
    (q : Tube) :
    P.stepMap (Sum.inr (Sum.inl q)) = P.cylinderPiece e (Finset.mem_insert_self e S) q := rfl

@[simp] theorem stepMap_right (P : PartialRealization G (insert e S))
    (w : G.puncturedCarrier (insert e S) (G.endpoint e true)) :
    P.stepMap (Sum.inr (Sum.inr w)) = P.vertexPiece (G.endpoint e true) w := rfl

theorem stepMap_continuous (P : PartialRealization G (insert e S)) :
    Continuous (P.stepMap) :=
  (P.vertexPiece (G.endpoint e false)).continuous.sumElim
    ((P.cylinderPiece e (Finset.mem_insert_self e S)).continuous.sumElim
      (P.vertexPiece (G.endpoint e true)).continuous)

theorem seamEquation_iff_stepRel_related (P : PartialRealization G (insert e S)) :
    P.SeamEquation e (Finset.mem_insert_self e S) ↔
      ∀ x y, G.stepRel S e x y → P.stepMap x = P.stepMap y := by
  constructor
  · rintro ⟨hs, ht⟩ x y h
    rcases h with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
    · simpa [cylinderEnd] using (hs z).symm
    · simpa [cylinderEnd] using hs z
    · simpa [cylinderEnd] using ht z
    · simpa [cylinderEnd] using (ht z).symm
  · intro h
    exact ⟨fun z => by simpa [cylinderEnd] using (h _ _ (Or.inl ⟨z, rfl, rfl⟩)).symm,
      fun z => by
        simpa [cylinderEnd] using h _ _ (Or.inr (Or.inr (Or.inl ⟨z, rfl, rfl⟩)))⟩

theorem eqvGen_stepMap_eq (P : PartialRealization G (insert e S))
    (h : ∀ x y, G.stepRel S e x y → P.stepMap x = P.stepMap y) {x y : G.stepCarrier S e}
    (hxy : Relation.EqvGen (G.stepRel S e) x y) : P.stepMap x = P.stepMap y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2

theorem seamEquation_iff_factorsThrough (P : PartialRealization G (insert e S)) :
    P.SeamEquation e (Finset.mem_insert_self e S) ↔
      Function.FactorsThrough (P.stepMap) (Quot.mk (G.stepRel S e)) := by
  constructor
  · intro hs x y hxy
    exact P.eqvGen_stepMap_eq ((P.seamEquation_iff_stepRel_related).mp hs)
      (Quot.eq.mp hxy)
  · intro hf
    exact (P.seamEquation_iff_stepRel_related).mpr fun x y hr => hf (Quot.sound hr)

theorem exists_stepLift (P : PartialRealization G (insert e S))
    (h : P.SeamEquation e (Finset.mem_insert_self e S)) :
    ∃ F : C(G.stepQuotient S e, P.realization.Carrier),
      ∀ x, F (Quot.mk (G.stepRel S e) x) = P.stepMap x := by
  have hq := G.stepQuotientMap_isQuotientMap S e
  refine ⟨hq.lift ⟨P.stepMap, P.stepMap_continuous⟩
    ((P.seamEquation_iff_factorsThrough).mp h), ?_⟩
  intro x
  exact congrArg (fun k : C(G.stepCarrier S e, P.realization.Carrier) =>
    (k : G.stepCarrier S e → P.realization.Carrier) x)
    (hq.lift_comp ⟨P.stepMap, P.stepMap_continuous⟩
      ((P.seamEquation_iff_factorsThrough).mp h))

end PartialRealization

theorem adjunctionLower_eq_of_not_mem_range {A : Type v} {B : Type w} {X : Type u}
    {i : A → B} {φ : A → X} {x y : X} (hx : x ∉ range φ)
    (h : adjunctionLower (i := i) φ x = adjunctionLower (i := i) φ y) : x = y := by
  have key : ∀ p q : B ⊕ X, Relation.EqvGen (adjunctionRel i φ) p q →
      (p = Sum.inr x ↔ q = Sum.inr x) := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      obtain ⟨c, hc | hc⟩ := hab
      · obtain ⟨rfl, rfl⟩ := hc
        exact ⟨fun h => absurd h (by simp),
          fun h => absurd (hx ⟨c, Sum.inr.inj h⟩) (by simp)⟩
      · obtain ⟨rfl, rfl⟩ := hc
        exact ⟨fun h => absurd (hx ⟨c, Sum.inr.inj h⟩) (by simp),
          fun h => absurd h (by simp)⟩
    | refl a => exact Iff.rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2
  have hgen : Relation.EqvGen (adjunctionRel i φ) (Sum.inr x) (Sum.inr y) :=
    Quot.eq.mp (show Quot.mk (adjunctionRel i φ) (Sum.inr x) =
      Quot.mk (adjunctionRel i φ) (Sum.inr y) from h)
  exact (Sum.inr.inj ((key (Sum.inr x) (Sum.inr y) hgen).mp rfl)).symm

theorem injOn_adjunctionLower_compl_range {A : Type v} {B : Type w} {X : Type u}
    {i : A → B} (φ : A → X) :
    Set.InjOn (adjunctionLower (i := i) φ) (range φ)ᶜ := by
  intro x hx y hy h
  exact adjunctionLower_eq_of_not_mem_range hx h


namespace MarkedManifoldGraph

theorem disjoint_neighborhood_if_flags_ne {N : ClosedOrientedManifold.{u} 3} {B B' : MarkedBall N}
    (hdisj : Disjoint B.neighborhood B'.neighborhood) {b b' : Bool} (hbb : b ≠ b') :
    Disjoint (if b then B' else B).neighborhood (if b' then B' else B).neighborhood := by
  have hsymm := hdisj.symm
  cases b <;> cases b' <;> simp_all

abbrev oneVertexLoop (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    MarkedManifoldGraph.{0} where
  Vertex := PUnit
  Edge := PUnit
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun _ _ => PUnit.unit
  vertexManifold := fun _ => N
  flag := fun _ b => if b then B' else B
  flag_neighborhood_disjoint := fun v f f' hne => by
    obtain ⟨⟨u, b⟩, hb⟩ := f
    obtain ⟨⟨u', b'⟩, hb'⟩ := f'
    have hbb : b ≠ b' := fun h => hne (Subtype.ext (Prod.ext (Subsingleton.elim u u') h))
    subst hb
    cases hb'
    exact disjoint_neighborhood_if_flags_ne hdisj hbb
  attach := fun _ b => (if b then B' else B).boundary
  attach_eq := fun _ b z => rfl

end MarkedManifoldGraph

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge}

def FlagMarkerTransport (P : PartialRealization G S) (marked : Bool → MarkedBall P.realization)
    (e : G.Edge) (he : e ∉ S) : Prop :=
  ∀ (b : Bool) (x : ClosedCell 3),
    (marked b).ball x = P.vertexPiece (G.endpoint e b) (G.flagBallPoint S e b he x)

def markerNeighborhoodTransport (P : PartialRealization G S) (marked : Bool → MarkedBall P.realization)
    (e : G.Edge) : Prop :=
  ∀ b : Bool, range (fun x : {y : (G.vertexManifold (G.endpoint e b)).Carrier //
      y ∈ (G.flag e b).neighborhood ∧ y ∉ G.removedBallSet S (G.endpoint e b)} =>
        P.vertexPiece (G.endpoint e b) ⟨x.1, x.2.2⟩) ⊆ (marked b).neighborhood

theorem range_markedBall_subset_vertexPiece (P : PartialRealization G S)
    {marked : Bool → MarkedBall P.realization} {e : G.Edge} {he : e ∉ S}
    (h : P.FlagMarkerTransport marked e he) (b : Bool) :
    range (marked b).ball ⊆ range (P.vertexPiece (G.endpoint e b)) :=
  fun _ ⟨x, hx⟩ => ⟨G.flagBallPoint S e b he x, (h b x).symm.trans hx⟩

theorem exists_markedBall_eq_vertexPiece (P : PartialRealization G S)
    {marked : Bool → MarkedBall P.realization} {e : G.Edge} {he : e ∉ S}
    (h : P.FlagMarkerTransport marked e he) (b : Bool) (x : ClosedCell 3) :
    ∃ y : G.puncturedCarrier S (G.endpoint e b),
      (marked b).ball x = P.vertexPiece (G.endpoint e b) y :=
  ⟨G.flagBallPoint S e b he x, h b x⟩

end PartialRealization

namespace PartialRealization

def oneVertexLoopEmpty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    PartialRealization (MarkedManifoldGraph.oneVertexLoop N B B' hdisj) (∅ : Finset PUnit) where
  realization := N.toClosedOrientedManifold
  vertexPiece := fun _ => ⟨Subtype.val, continuous_subtype_val⟩
  cylinderPiece := fun e he => absurd he (Finset.notMem_empty e)
  survivingFlag := fun _ _ => B
  covers := fun x =>
    Or.inl ⟨PUnit.unit,
      ⟨x, by rintro ⟨e, he, -, -⟩; exact Finset.notMem_empty e he⟩, rfl⟩
  survivingFlag_neighborhood_disjoint := fun _ _ _ _ hne => absurd rfl hne

theorem flagMarkerTransport_oneVertexLoopEmpty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    (oneVertexLoopEmpty N B B' hdisj).FlagMarkerTransport (fun b => if b then B' else B)
      PUnit.unit (Finset.notMem_empty PUnit.unit) :=
  fun _ _ => rfl

theorem markerNeighborhoodTransport_oneVertexLoopEmpty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    (oneVertexLoopEmpty N B B' hdisj).markerNeighborhoodTransport (fun b => if b then B' else B)
      PUnit.unit := by
  intro b y hy
  obtain ⟨x, rfl⟩ := hy
  exact x.2.1

theorem injOn_vertexPiece_oneVertexLoopEmpty (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood) :
    Set.InjOn ((oneVertexLoopEmpty N B B' hdisj).vertexPiece PUnit.unit)
      (range ((MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint ∅ PUnit.unit false
          (Finset.notMem_empty PUnit.unit)) ∪
        range ((MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint ∅ PUnit.unit true
          (Finset.notMem_empty PUnit.unit))) := by
  intro a _ b _ h
  exact Subtype.ext h

theorem not_flagMarkerTransport_survivingFlag_oneVertexLoopEmpty
    (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold) (hdisj : Disjoint B.neighborhood B'.neighborhood)
    (hinj : Set.InjOn ((oneVertexLoopEmpty N B B' hdisj).vertexPiece PUnit.unit)
      (range ((MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint ∅ PUnit.unit false
          (Finset.notMem_empty PUnit.unit)) ∪
        range ((MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint ∅ PUnit.unit true
          (Finset.notMem_empty PUnit.unit)))) :
    ¬ (oneVertexLoopEmpty N B B' hdisj).FlagMarkerTransport
      (fun _ => (oneVertexLoopEmpty N B B' hdisj).survivingFlag PUnit.unit
        (Finset.notMem_empty PUnit.unit))
      PUnit.unit (Finset.notMem_empty PUnit.unit) := by
  intro htrans
  have hballs : B.ball = B'.ball := by
    funext x
    have h1 := htrans false x
    have h2 := htrans true x
    have h3 := h1.symm.trans h2
    exact congrArg Subtype.val (hinj
      (Or.inl (mem_range_self (f := (MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint
        ∅ PUnit.unit false (Finset.notMem_empty PUnit.unit)) x))
      (Or.inr (mem_range_self (f := (MarkedManifoldGraph.oneVertexLoop N B B' hdisj).flagBallPoint
        ∅ PUnit.unit true (Finset.notMem_empty PUnit.unit)) x)) h3)
  refine Set.disjoint_left.mp (MarkedBall.disjoint_range_ball hdisj)
    (mem_range_self (f := B.ball) (⟨0, by simp⟩ : ClosedCell 3)) ?_
  rw [← hballs]
  exact mem_range_self (f := B.ball) (⟨0, by simp⟩ : ClosedCell 3)

end PartialRealization

section OrientationSign

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem det_neg_trans_neg_pos (L M : E ≃ₗ[ℝ] E) (hL : (LinearEquiv.det L : ℝ) < 0)
    (hM : (LinearEquiv.det M : ℝ) < 0) : 0 < (LinearEquiv.det (L.trans M) : ℝ) := by
  rw [LinearEquiv.det_trans, Units.val_mul]
  exact mul_pos_of_neg_of_neg hM hL

theorem det_neg_symm_neg (L : E ≃ₗ[ℝ] E) (hL : (LinearEquiv.det L : ℝ) < 0) :
    (LinearEquiv.det L.symm : ℝ) < 0 := by
  rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val]
  exact inv_lt_zero'.mpr hL

theorem exists_det_neg : ∃ σ : ℝ, σ < 0 := ⟨-1, by norm_num⟩

end OrientationSign

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/PartialRealizationAnalytic.lean ======
