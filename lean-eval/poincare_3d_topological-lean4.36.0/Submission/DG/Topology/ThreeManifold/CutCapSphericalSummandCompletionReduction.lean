-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLawInstances.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalExponentReduction.lean, DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalSummandCompletionReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.ThreeManifold.ConnectedSum.FiniteLaws
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OppositeSumOrientation
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedLawsAssembly
import Submission.DG.Topology.ThreeManifold.ConnectedSum.OrientedChartPullback
import Submission.DG.Topology.ThreeManifold.CutCapGraphSumLocalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLawInstances.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

universe u

theorem connectedSum_sphere_left (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum standardThreeSphereLift.{u} M).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  connectedSum_sphere_left_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds M

theorem connectedSum_sphere_right (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum M standardThreeSphereLift.{u}).toClosedOrientedManifold
      M.toClosedOrientedManifold) :=
  connectedSum_sphere_right_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds M

theorem finiteConnectedSum_append (L K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold
      (connectedSum (finiteConnectedSum L) (finiteConnectedSum K)).toClosedOrientedManifold) :=
  finiteConnectedSum_append_of_connectedSumLaws connectedSumLaws_holds L K

theorem finiteConnectedSum_congr {L K : List (ConnectedClosedOrientedManifold.{u} 3)}
    (hf : List.Forall₂ (fun (M N : ConnectedClosedOrientedManifold.{u} 3) =>
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        M.toClosedOrientedManifold N.toClosedOrientedManifold)) L K) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold
      (finiteConnectedSum K).toClosedOrientedManifold) :=
  finiteConnectedSum_congr_of_connectedSumLaws connectedSumLaws_holds hf

theorem finiteConnectedSum_opposite (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).opposite.toClosedOrientedManifold
      (finiteConnectedSum
        (L.map ConnectedClosedOrientedManifold.opposite)).toClosedOrientedManifold) :=
  finiteConnectedSum_opposite_of_binaryConnectedSumLaws binaryConnectedSumLaws_holds
    connectedSumOpposite_holds L

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteLawInstances.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalExponentReduction.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set

namespace DifferentialGeometry.Topology

universe u

theorem finiteConnectedSum_append_standardThreeSphereLift
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ [standardThreeSphereLift.{u}])).toClosedOrientedManifold
      (finiteConnectedSum L).toClosedOrientedManifold) := by
  obtain ⟨e⟩ := finiteConnectedSum_append L [standardThreeSphereLift.{u}]
  obtain ⟨u⟩ := connectedSum_sphere_right (finiteConnectedSum L)
  exact ⟨e.trans u⟩

theorem finiteConnectedSum_additiveInvariant
    (ι : ConnectedClosedOrientedManifold.{u} 3 → ℕ)
    (hunit : ι standardThreeSphereLift.{u} = 0)
    (hadd : ∀ A B : ConnectedClosedOrientedManifold.{u} 3,
      ι (connectedSum A B) = ι A + ι B)
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    ι (finiteConnectedSum L) = (L.map ι).sum := by
  induction L with
  | nil => simpa using hunit
  | cons M L ih =>
    match L, ih with
    | [], _ => simp
    | N :: L', ih =>
      rw [finiteConnectedSum_cons_cons, hadd, ih]
      simp [List.map_cons, List.sum_cons]

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem cutComponentRealization_of_sphericalGraphSumRealization
    {S : ConnectedClosedOrientedManifold.{u} 3} (hS : isSphereTwoTimesCircleFactor S)
    (h : E.sphericalGraphSumRealization S) : E.cutComponentRealization := by
  intro C _ L hL
  refine ⟨List.replicate (E.incidenceCycleRank C) S, ?_, ?_, ?_⟩
  · rw [List.length_replicate]
    have hlen := E.incidenceCycleRank_add_length_of_completeEnumeration hL
    omega
  · intro F hF
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
    exact hS
  · obtain ⟨σ⟩ := finiteConnectedSum_perm
      ((E.completeEnumeration_perm hL (E.completeEnumeration_canonicalEnumeration C)).append_right
        (List.replicate (E.incidenceCycleRank C) S))
    exact (h C).map fun ρ => ρ.trans σ.symm

theorem sphericalSummandExponentUnique_of_additiveInvariant
    {S : ConnectedClosedOrientedManifold.{u} 3}
    (ι : ConnectedClosedOrientedManifold.{u} 3 → ℕ)
    (hinv : ∀ {A B : ConnectedClosedOrientedManifold.{u} 3},
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph A.toClosedOrientedManifold
        B.toClosedOrientedManifold) → ι A = ι B)
    (hunit : ι standardThreeSphereLift.{u} = 0)
    (hadd : ∀ A B : ConnectedClosedOrientedManifold.{u} 3,
      ι (connectedSum A B) = ι A + ι B)
    (hpos : 0 < ι S) : E.sphericalSummandExponentUnique S := by
  intro C b b' hb hb'
  have hbI : ι (M.component C) =
      ι (finiteConnectedSum (E.canonicalEnumeration C ++ List.replicate b S)) := hinv hb
  have hbI' : ι (M.component C) =
      ι (finiteConnectedSum (E.canonicalEnumeration C ++ List.replicate b' S)) := hinv hb'
  rw [finiteConnectedSum_additiveInvariant ι hunit hadd
      (E.canonicalEnumeration C ++ List.replicate b S)] at hbI
  rw [finiteConnectedSum_additiveInvariant ι hunit hadd
      (E.canonicalEnumeration C ++ List.replicate b' S)] at hbI'
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul] at hbI hbI'
  have hmul : b * ι S = b' * ι S := Nat.add_left_cancel (hbI.symm.trans hbI')
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

theorem not_sphericalSummandExponentUnique_standardThreeSphereLift
    (C : ConnectedComponents M.Carrier)
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold)) :
    ¬ E.sphericalSummandExponentUnique standardThreeSphereLift.{u} := by
  intro huniq
  obtain ⟨σ⟩ := finiteConnectedSum_append_standardThreeSphereLift (E.canonicalEnumeration C)
  have hb0 : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate 0 standardThreeSphereLift.{u})).toClosedOrientedManifold) := by
    simpa using h
  have hb1 : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate 1 standardThreeSphereLift.{u})).toClosedOrientedManifold) := by
    simpa using h.map fun ρ => ρ.trans σ.symm
  exact Nat.zero_ne_one (huniq C 0 1 hb0 hb1)

theorem not_sphericalSummandExponentUnique_standardThreeSphereLift_of_noTubeRealization
    (hr : E.NoTubeRealization) (C : ConnectedComponents M.Carrier)
    (hC : E.cutIndices C = ∅) :
    ¬ E.sphericalSummandExponentUnique standardThreeSphereLift.{u} :=
  E.not_sphericalSummandExponentUnique_standardThreeSphereLift C
    (E.noTubeRealization_iff_canonicalEnumeration.mp hr C hC)

theorem not_sphericalSummandExponentUnique_standardThreeSphereLift_of_isEmpty_index
    [IsEmpty E.tubes.Index] (hr : E.NoTubeRealization) :
    ¬ E.sphericalSummandExponentUnique standardThreeSphereLift.{u} :=
  E.not_sphericalSummandExponentUnique_standardThreeSphereLift_of_noTubeRealization hr
    (ConnectedComponents.mk (Classical.choice E.source_nonempty))
    (E.cutIndices_eq_empty_of_isEmpty_index _)

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalExponentReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalSummandCompletionReduction.lean ======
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

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutSphericalGraphSumRealization (S : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate (E.incidenceCycleRank C) S)).toClosedOrientedManifold)

theorem cutSphericalGraphSumRealization_of_sphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.sphericalGraphSumRealization S) : E.cutSphericalGraphSumRealization S :=
  fun C _ => h C

theorem cutSphericalGraphSumRealization_of_cutGraphSumFrontier
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.cutGraphSumFrontier S) : E.cutSphericalGraphSumRealization S :=
  fun C hC => by
    obtain ⟨b, hb⟩ := h.1 C hC
    rw [← h.2 C b hb]
    exact hb

theorem sphericalSummandCompletion_of_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : E.cutSphericalGraphSumRealization S) : E.sphericalSummandCompletion S :=
  fun C hC => ⟨E.incidenceCycleRank C, h C hC⟩

theorem
    cutGraphSumFrontier_iff_cutSphericalGraphSumRealization_and_sphericalSummandExponentDetermined
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.cutGraphSumFrontier S ↔
      E.cutSphericalGraphSumRealization S ∧ E.sphericalSummandExponentDetermined S :=
  ⟨fun h => ⟨E.cutSphericalGraphSumRealization_of_cutGraphSumFrontier S h, h.2⟩,
    fun h => ⟨E.sphericalSummandCompletion_of_cutSphericalGraphSumRealization S h.1, h.2⟩⟩

theorem cutSphericalGraphSumRealization_of_forall_cutIndices_eq_empty
    (S : ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ C : ConnectedComponents M.Carrier, E.cutIndices C = ∅) :
    E.cutSphericalGraphSumRealization S :=
  fun C hC => absurd (h C) hC

theorem cutSphericalGraphSumRealization_of_isEmpty_index [IsEmpty E.tubes.Index]
    (S : ConnectedClosedOrientedManifold.{u} 3) : E.cutSphericalGraphSumRealization S :=
  E.cutSphericalGraphSumRealization_of_forall_cutIndices_eq_empty S
    fun C => E.cutIndices_eq_empty_of_isEmpty_index C

theorem sphericalGraphSumRealization_of_noTubeRealization_of_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hr : E.NoTubeRealization)
    (h : E.cutSphericalGraphSumRealization S) : E.sphericalGraphSumRealization S := by
  intro C
  by_cases hC : E.cutIndices C = ∅
  · obtain ⟨ρ⟩ := (E.noTubeRealization_iff_canonicalEnumeration.mp hr) C hC
    rw [E.incidenceCycleRank_eq_zero_of_cutIndices_eq_empty C hC]
    exact ⟨by simpa using ρ⟩
  · exact h C hC

theorem sphericalGraphSumRealization_iff_noTubeRealization_and_cutSphericalGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) :
    E.sphericalGraphSumRealization S ↔
      E.NoTubeRealization ∧ E.cutSphericalGraphSumRealization S :=
  ⟨fun h => ⟨E.noTubeRealization_of_sphericalGraphSumRealization S h,
      E.cutSphericalGraphSumRealization_of_sphericalGraphSumRealization S h⟩,
    fun h => E.sphericalGraphSumRealization_of_noTubeRealization_of_cutSphericalGraphSumRealization
      S h.1 h.2⟩

theorem cutSphericalGraphSumRealization_iff_cutGraphSumRealization
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S) :
    E.cutSphericalGraphSumRealization S ↔ E.cutGraphSumRealization := by
  constructor
  · intro h C hC
    exact ⟨List.replicate (E.incidenceCycleRank C) S, by simp,
      fun F hF => by
        obtain ⟨-, rfl⟩ := List.mem_replicate.mp hF
        exact hS,
      h C hC⟩
  · intro h C hC
    obtain ⟨K, hKlen, hKfac, hdiff⟩ := h C hC
    obtain ⟨σ⟩ := exists_orientedDiffeomorph_finiteConnectedSum_replicate
      (L := E.canonicalEnumeration C) hS hKfac
    rw [hKlen] at σ
    exact hdiff.map fun ρ => ρ.trans σ

theorem exists_orientedDiffeomorph_finiteConnectedSum_replicate_standardThreeSphereLift
    (C : ConnectedComponents M.Carrier)
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold)) :
    ∀ b : ℕ, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C ++
        List.replicate b standardThreeSphereLift.{u})).toClosedOrientedManifold) := by
  intro b
  induction b with
  | zero => simpa using h
  | succ b ih =>
    obtain ⟨ρ⟩ := ih
    obtain ⟨σ⟩ := finiteConnectedSum_append_standardThreeSphereLift
      (E.canonicalEnumeration C ++ List.replicate b standardThreeSphereLift.{u})
    rw [List.append_assoc] at σ
    rw [List.replicate_succ']
    exact ⟨ρ.trans σ.symm⟩

theorem not_sphericalSummandExponentDetermined_standardThreeSphereLift
    (C : ConnectedComponents M.Carrier)
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold)) :
    ¬ E.sphericalSummandExponentDetermined standardThreeSphereLift.{u} := by
  intro hdet
  have h0 := hdet C 0 (by simpa using h)
  have h1 := hdet C 1 (by
    simpa using
      E.exists_orientedDiffeomorph_finiteConnectedSum_replicate_standardThreeSphereLift C h 1)
  omega

theorem not_cutGraphSumFrontier_standardThreeSphereLift
    (C : ConnectedComponents M.Carrier)
    (h : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (M.component C).toClosedOrientedManifold
      (finiteConnectedSum (E.canonicalEnumeration C)).toClosedOrientedManifold)) :
    ¬ E.cutGraphSumFrontier standardThreeSphereLift.{u} :=
  fun hf => E.not_sphericalSummandExponentDetermined_standardThreeSphereLift C h hf.2

end SphericalCutCapTransition

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/CutCapSphericalSummandCompletionReduction.lean ======
