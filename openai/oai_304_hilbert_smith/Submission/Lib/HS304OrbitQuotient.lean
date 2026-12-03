import Mathlib

/-!
# Compact group orbit spaces

Adapted from: here:root

The orbit relation of a continuous compact group action on a Hausdorff space is closed,
and the orbit space of a compact metrizable space is compact metrizable.
Written here for the local Hilbert–Smith toolkit, paper Lemma 5.2.
-/

open Set Topology

namespace Submission.Lib.HS304OrbitQuotient

/-- The orbit relation of a compact group acting continuously on a Hausdorff space is closed. -/
theorem isClosed_addOrbitRel (K X : Type*) [AddGroup K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X]
    [AddAction K X] [ContinuousVAdd K X] :
    IsClosed {q : X × X | (AddAction.orbitRel K X) q.1 q.2} := by
  have hc : IsClosed {q : K × (X × X) | q.1 +ᵥ q.2.2 = q.2.1} :=
    isClosed_eq (continuous_fst.vadd continuous_snd.snd) continuous_snd.fst
  convert isClosedMap_snd_of_compactSpace _ hc using 1
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, AddAction.orbitRel_apply, AddAction.mem_orbit_iff,
    Set.mem_image, Prod.exists, Prod.mk.injEq]
  aesop

/-- A compact group has Hausdorff orbit spaces on Hausdorff spaces. -/
theorem addOrbitQuotient_t2Space (K X : Type*) [AddGroup K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [T2Space X]
    [AddAction K X] [ContinuousVAdd K X] :
    T2Space (Quotient (AddAction.orbitRel K X)) := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (AddAction.isOpenQuotientMap_quotientMk (Γ := K) (T := X))).mpr
  simpa only [Quotient.eq] using isClosed_addOrbitRel K X

/-- Orbit spaces of compact group actions on compact metrizable spaces are compact metrizable. -/
theorem compact_metrizable_addOrbitQuotient (K X : Type*) [AddGroup K] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [AddAction K X] [ContinuousVAdd K X] :
    CompactSpace (Quotient (AddAction.orbitRel K X)) ∧
      TopologicalSpace.MetrizableSpace (Quotient (AddAction.orbitRel K X)) := by
  have : T2Space (Quotient (AddAction.orbitRel K X)) := addOrbitQuotient_t2Space K X
  have : SecondCountableTopology (Quotient (AddAction.orbitRel K X)) :=
    (AddAction.isOpenQuotientMap_quotientMk (Γ := K) (T := X)).secondCountableTopology
  exact ⟨inferInstance, inferInstance⟩

end Submission.Lib.HS304OrbitQuotient
