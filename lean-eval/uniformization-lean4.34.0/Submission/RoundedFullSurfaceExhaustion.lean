import Submission.RoundedSurfaceFilling

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- The rounded-then-filled C¹ exhaustion. Each successor is chosen only after the previous
filled carrier and the next generic compact set have been placed inside a new raw core. -/
noncomputable def roundedFullSurfaceStage
    (E : CompactExhaustion X) (y : X) : ℕ → AmbientC1CompactSurface X :=
  fun n => Nat.rec
    (RegularizedCompactSurface.containingRoundedFilledC1Surface
      (E 0) (E.isCompact 0) y)
    (fun n L =>
      RegularizedCompactSurface.containingRoundedFilledC1Surface
        (L.carrier ∪ E (n + 1))
        (L.isCompact_carrier.union (E.isCompact (n + 1))) y)
    n

@[simp]
theorem roundedFullSurfaceStage_zero (E : CompactExhaustion X) (y : X) :
    roundedFullSurfaceStage E y 0 =
      RegularizedCompactSurface.containingRoundedFilledC1Surface
        (E 0) (E.isCompact 0) y :=
  rfl

@[simp]
theorem roundedFullSurfaceStage_succ
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    roundedFullSurfaceStage E y (n + 1) =
      RegularizedCompactSurface.containingRoundedFilledC1Surface
        ((roundedFullSurfaceStage E y n).carrier ∪ E (n + 1))
        ((roundedFullSurfaceStage E y n).isCompact_carrier.union
          (E.isCompact (n + 1))) y := by
  rfl

theorem roundedFullSurfaceStage_succ_cover
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (roundedFullSurfaceStage E y n).carrier ∪ E (n + 1) ∪ {y} ⊆
      interior (roundedFullSurfaceStage E y (n + 1)).carrier := by
  rw [roundedFullSurfaceStage_succ]
  exact RegularizedCompactSurface.subset_interior_containingRoundedFilledC1Surface
    _ _ _

/-- Consecutive rounded full stages are nested through ambient interiors. -/
theorem roundedFullSurfaceStage_subset_interior_succ
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (roundedFullSurfaceStage E y n).carrier ⊆
      interior (roundedFullSurfaceStage E y (n + 1)).carrier := by
  intro p hp
  exact roundedFullSurfaceStage_succ_cover E y n (Or.inl (Or.inl hp))

/-- The generic compact schedule is absorbed term by term. -/
theorem compactExhaustion_subset_roundedFullSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    E n ⊆ interior (roundedFullSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      intro p hp
      exact RegularizedCompactSurface.subset_interior_containingRoundedFilledC1Surface
        (E 0) (E.isCompact 0) y (Or.inl hp)
  | succ n =>
      intro p hp
      exact roundedFullSurfaceStage_succ_cover E y n (Or.inl (Or.inr hp))

/-- The fixed basepoint lies in the ambient interior of every stage. -/
theorem basepoint_mem_roundedFullSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    y ∈ interior (roundedFullSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      exact RegularizedCompactSurface.subset_interior_containingRoundedFilledC1Surface
        (E 0) (E.isCompact 0) y (Or.inr (mem_singleton y))
  | succ n =>
      exact roundedFullSurfaceStage_succ_cover E y n
        (Or.inr (mem_singleton y))

/-- Every ambient compact set lies in the interior of some rounded full stage. -/
theorem exists_subset_roundedFullSurfaceStage_interior_of_isCompact
    (E : CompactExhaustion X) (y : X) {A : Set X} (hA : IsCompact A) :
    ∃ n, A ⊆ interior (roundedFullSurfaceStage E y n).carrier := by
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hA
  exact ⟨n, hn.trans
    (compactExhaustion_subset_roundedFullSurfaceStage_interior E y n)⟩

theorem iUnion_roundedFullSurfaceStage_carrier_eq_univ
    (E : CompactExhaustion X) (y : X) :
    ⋃ n, (roundedFullSurfaceStage E y n).carrier = (univ : Set X) := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  obtain ⟨n, hn⟩ := E.exists_mem p
  exact ⟨n, interior_subset
    (compactExhaustion_subset_roundedFullSurfaceStage_interior E y n hn)⟩

theorem roundedFullSurfaceStage_isCompact
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsCompact (roundedFullSurfaceStage E y n).carrier :=
  (roundedFullSurfaceStage E y n).isCompact_carrier

theorem roundedFullSurfaceStage_isConnected
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsConnected (roundedFullSurfaceStage E y n).carrier :=
  (roundedFullSurfaceStage E y n).isConnected_carrier

theorem roundedFullSurfaceStage_isFull
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsFull (roundedFullSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      exact RegularizedCompactSurface.isFull_containingRoundedFilledC1Surface
        (E 0) (E.isCompact 0) y
  | succ n =>
      rw [roundedFullSurfaceStage_succ]
      exact RegularizedCompactSurface.isFull_containingRoundedFilledC1Surface _ _ _

theorem roundedFullSurfaceStage_frontier_nonempty
    (_hX : ¬ CompactSpace X) (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (frontier (roundedFullSurfaceStage E y n).carrier).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨(roundedFullSurfaceStage E y n).isConnected_carrier.nonempty, ?_⟩
  intro hcarrier
  apply _hX
  apply isCompact_univ_iff.mp
  simpa [← hcarrier] using
    (roundedFullSurfaceStage E y n).isCompact_carrier

/-- The canonical rounded/full C¹ surface exhaustion based at `y`. -/
noncomputable def complexRoundedFullSurfaceStage
    [SecondCountableTopology X] (y : X) : ℕ → AmbientC1CompactSurface X :=
  roundedFullSurfaceStage (complex_charted_compactExhaustion X) y

end Submission
