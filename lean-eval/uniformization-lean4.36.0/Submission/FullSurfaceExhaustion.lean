import Submission.SurfaceFilling

open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- A recursive full compact-surface schedule.  At every successor, the new finite-disk core
contains the entire preceding filled carrier and the next generic exhaustion set. -/
noncomputable def fullSurfaceStage
    (E : CompactExhaustion X) (y : X) :
    ℕ → FilledRegularizedCompactSurface X :=
  fun n => Nat.rec
    (FilledRegularizedCompactSurface.containingCompact (E 0) (E.isCompact 0) y)
    (fun n L =>
      FilledRegularizedCompactSurface.containingCompact
        (L.carrier ∪ E (n + 1)) (L.isCompact_carrier.union (E.isCompact (n + 1))) y)
    n

@[simp]
theorem fullSurfaceStage_zero (E : CompactExhaustion X) (y : X) :
    fullSurfaceStage E y 0 =
      FilledRegularizedCompactSurface.containingCompact (E 0) (E.isCompact 0) y :=
  rfl

@[simp]
theorem fullSurfaceStage_succ (E : CompactExhaustion X) (y : X) (n : ℕ) :
    fullSurfaceStage E y (n + 1) =
      FilledRegularizedCompactSurface.containingCompact
        ((fullSurfaceStage E y n).carrier ∪ E (n + 1))
        ((fullSurfaceStage E y n).isCompact_carrier.union
          (E.isCompact (n + 1))) y := by
  rfl

theorem fullSurfaceStage_succ_cover
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (fullSurfaceStage E y n).carrier ∪ E (n + 1) ∪ {y} ⊆
      interior (fullSurfaceStage E y (n + 1)).carrier := by
  rw [fullSurfaceStage_succ]
  exact FilledRegularizedCompactSurface.subset_interior_containingCompact _ _ _

/-- Consecutive full stages are nested through their ambient interiors. -/
theorem fullSurfaceStage_subset_interior_succ
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (fullSurfaceStage E y n).carrier ⊆
      interior (fullSurfaceStage E y (n + 1)).carrier := by
  intro p hp
  exact fullSurfaceStage_succ_cover E y n (Or.inl (Or.inl hp))

/-- The generic schedule is absorbed, term by term, by the full schedule. -/
theorem compactExhaustion_subset_fullSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    E n ⊆ interior (fullSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      intro p hp
      exact FilledRegularizedCompactSurface.subset_interior_containingCompact
        (E 0) (E.isCompact 0) y (Or.inl hp)
  | succ n =>
      intro p hp
      exact fullSurfaceStage_succ_cover E y n (Or.inl (Or.inr hp))

theorem basepoint_mem_fullSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    y ∈ interior (fullSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      exact FilledRegularizedCompactSurface.subset_interior_containingCompact
        (E 0) (E.isCompact 0) y (Or.inr (mem_singleton y))
  | succ n =>
      exact fullSurfaceStage_succ_cover E y n
        (Or.inr (mem_singleton y))

/-- Every ambient compact set lies in the interior of one full stage. -/
theorem exists_subset_fullSurfaceStage_interior_of_isCompact
    (E : CompactExhaustion X) (y : X) {A : Set X} (hA : IsCompact A) :
    ∃ n, A ⊆ interior (fullSurfaceStage E y n).carrier := by
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hA
  exact ⟨n, hn.trans (compactExhaustion_subset_fullSurfaceStage_interior E y n)⟩

theorem iUnion_fullSurfaceStage_carrier_eq_univ
    (E : CompactExhaustion X) (y : X) :
    ⋃ n, (fullSurfaceStage E y n).carrier = (univ : Set X) := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  obtain ⟨n, hn⟩ := E.exists_mem p
  exact ⟨n, interior_subset
    (compactExhaustion_subset_fullSurfaceStage_interior E y n hn)⟩

theorem fullSurfaceStage_isCompact
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsCompact (fullSurfaceStage E y n).carrier :=
  (fullSurfaceStage E y n).isCompact_carrier

theorem fullSurfaceStage_isConnected
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsConnected (fullSurfaceStage E y n).carrier :=
  (fullSurfaceStage E y n).isConnected_carrier

theorem fullSurfaceStage_isFull
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    IsFull (fullSurfaceStage E y n).carrier :=
  (fullSurfaceStage E y n).isFull_carrier

theorem fullSurfaceStage_frontier_nonempty
    (_hX : ¬ CompactSpace X) (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (frontier (fullSurfaceStage E y n).carrier).Nonempty :=
  (fullSurfaceStage E y n).frontier_nonempty _hX

/-- The canonical full compact-surface schedule based at `y`. -/
noncomputable def complexFullSurfaceStage [SecondCountableTopology X] (y : X) :
    ℕ → FilledRegularizedCompactSurface X :=
  fullSurfaceStage (complex_charted_compactExhaustion X) y

end Submission
