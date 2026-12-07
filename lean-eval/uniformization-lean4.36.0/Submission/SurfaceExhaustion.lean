import Submission.SurfaceLocalModel

open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

/-- A compact connected finite regularized coordinate-disk union.  The local charts constructed
in `SurfaceLocalModel` make its carrier a compact topological surface with boundary. -/
structure RegularizedCompactSurface (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] where
  n : ℕ
  D : Fin n → ComplexCoordinateDisk X
  Dplus : Fin n → ComplexCoordinateDisk X
  regularized : ComplexCoordinateDisk.RegularizedFamily D Dplus
  n_pos : 0 < n
  center_eq : ∀ i, (D i).center = (Dplus i).center
  radius_lt : ∀ i, (D i).radius < (Dplus i).radius
  buffer_contains_inner : ∀ i, (D i).carrier ⊆ interior (Dplus i).carrier
  carrier_connected :
    IsConnected (coordinateDiskFamilyCarrier regularized.chosen)

namespace RegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The underlying closed subset of a finite regularized surface. -/
noncomputable def carrier (K : RegularizedCompactSurface X) : Set X :=
  coordinateDiskFamilyCarrier K.regularized.chosen

theorem isCompact_carrier (K : RegularizedCompactSurface X) : IsCompact K.carrier :=
  coordinateDiskFamilyCarrier_isCompact K.regularized.chosen

theorem isConnected_carrier (K : RegularizedCompactSurface X) : IsConnected K.carrier :=
  K.carrier_connected

theorem carrier_nonempty (K : RegularizedCompactSurface X) : K.carrier.Nonempty :=
  K.isConnected_carrier.nonempty

/-- The half-space atlas supplied by the regularized disk boundary. -/
@[instance_reducible]
noncomputable def chartedSpaceEuclideanHalfSpace [T2Space X] [IsManifold mℂ 1 X]
    (K : RegularizedCompactSurface X) :
    ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
  K.regularized.chartedSpaceEuclideanHalfSpace K.center_eq

/-- A finite regularized surface is a topological two-manifold with boundary. -/
theorem isManifold_zero_euclideanHalfSpace [T2Space X] [IsManifold mℂ 1 X]
    (K : RegularizedCompactSurface X) :
    letI := K.chartedSpaceEuclideanHalfSpace
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 K.carrier :=
  K.regularized.isManifold_zero_euclideanHalfSpace K.center_eq

/-- Enlarge a compact set and a fixed point to a compact connected regularized surface whose
interior contains both. -/
theorem exists_containing_compact [T2Space X] [ConnectedSpace X]
    [IsManifold mℂ 1 X] {A : Set X} (hA : IsCompact A) (y : X) :
    ∃ K : RegularizedCompactSurface X, A ∪ {y} ⊆ interior K.carrier := by
  obtain ⟨n, D, Dplus, R, hn, hcenter, hradius, hbuffer, _hcompact,
      hconnected, hcover⟩ :=
    exists_finite_regularized_coordinateDisk_union hA y
  exact ⟨{
    n := n
    D := D
    Dplus := Dplus
    regularized := R
    n_pos := hn
    center_eq := hcenter
    radius_lt := hradius
    buffer_contains_inner := hbuffer
    carrier_connected := hconnected }, hcover⟩

/-- A chosen regularized compact surface containing `A` and `y` in its interior. -/
noncomputable def containingCompact [T2Space X] [ConnectedSpace X]
    [IsManifold mℂ 1 X] (A : Set X) (hA : IsCompact A) (y : X) :
    RegularizedCompactSurface X :=
  Classical.choose (exists_containing_compact hA y)

theorem subset_interior_containingCompact [T2Space X] [ConnectedSpace X]
    [IsManifold mℂ 1 X] (A : Set X) (hA : IsCompact A) (y : X) :
    A ∪ {y} ⊆ interior (containingCompact A hA y).carrier :=
  Classical.choose_spec (exists_containing_compact hA y)

end RegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- Recursively replace a generic compact exhaustion by compact connected regularized surfaces.
At a successor step, the new surface contains both the previous surface and the next generic
compact set in its interior. -/
noncomputable def regularizedSurfaceStage
    (E : CompactExhaustion X) (y : X) : ℕ → RegularizedCompactSurface X :=
  fun n => Nat.rec
    (RegularizedCompactSurface.containingCompact (E 0) (E.isCompact 0) y)
    (fun n K =>
      RegularizedCompactSurface.containingCompact
        (K.carrier ∪ E (n + 1)) (K.isCompact_carrier.union (E.isCompact (n + 1))) y)
    n

@[simp]
theorem regularizedSurfaceStage_zero (E : CompactExhaustion X) (y : X) :
    regularizedSurfaceStage E y 0 =
      RegularizedCompactSurface.containingCompact (E 0) (E.isCompact 0) y :=
  rfl

@[simp]
theorem regularizedSurfaceStage_succ (E : CompactExhaustion X) (y : X) (n : ℕ) :
    regularizedSurfaceStage E y (n + 1) =
      RegularizedCompactSurface.containingCompact
        ((regularizedSurfaceStage E y n).carrier ∪ E (n + 1))
        ((regularizedSurfaceStage E y n).isCompact_carrier.union
          (E.isCompact (n + 1))) y := by
  rfl

theorem regularizedSurfaceStage_succ_cover
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (regularizedSurfaceStage E y n).carrier ∪ E (n + 1) ∪ {y} ⊆
      interior (regularizedSurfaceStage E y (n + 1)).carrier := by
  rw [regularizedSurfaceStage_succ]
  exact RegularizedCompactSurface.subset_interior_containingCompact _ _ _

/-- Consecutive regularized stages are nested through their interiors. -/
theorem regularizedSurfaceStage_subset_interior_succ
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (regularizedSurfaceStage E y n).carrier ⊆
      interior (regularizedSurfaceStage E y (n + 1)).carrier := by
  intro p hp
  exact regularizedSurfaceStage_succ_cover E y n (Or.inl (Or.inl hp))

/-- The `n`th generic compact set lies in the interior of the `n`th regularized stage. -/
theorem compactExhaustion_subset_regularizedSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    E n ⊆ interior (regularizedSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      intro p hp
      exact RegularizedCompactSurface.subset_interior_containingCompact
        (E 0) (E.isCompact 0) y (Or.inl hp)
  | succ n =>
      intro p hp
      exact regularizedSurfaceStage_succ_cover E y n (Or.inl (Or.inr hp))

/-- The fixed basepoint belongs to the interior of every regularized stage. -/
theorem basepoint_mem_regularizedSurfaceStage_interior
    (E : CompactExhaustion X) (y : X) (n : ℕ) :
    y ∈ interior (regularizedSurfaceStage E y n).carrier := by
  cases n with
  | zero =>
      exact RegularizedCompactSurface.subset_interior_containingCompact
        (E 0) (E.isCompact 0) y (Or.inr (mem_singleton y))
  | succ n =>
      exact regularizedSurfaceStage_succ_cover E y n
        (Or.inr (mem_singleton y))

/-- Every ambient compact set lies in the interior of some regularized stage. -/
theorem exists_subset_regularizedSurfaceStage_interior_of_isCompact
    (E : CompactExhaustion X) (y : X) {A : Set X} (hA : IsCompact A) :
    ∃ n, A ⊆ interior (regularizedSurfaceStage E y n).carrier := by
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hA
  exact ⟨n, hn.trans (compactExhaustion_subset_regularizedSurfaceStage_interior E y n)⟩

/-- The carriers of the regularized stages cover the ambient surface. -/
theorem iUnion_regularizedSurfaceStage_carrier_eq_univ
    (E : CompactExhaustion X) (y : X) :
    ⋃ n, (regularizedSurfaceStage E y n).carrier = (univ : Set X) := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  obtain ⟨n, hn⟩ := E.exists_mem p
  exact ⟨n, interior_subset
    (compactExhaustion_subset_regularizedSurfaceStage_interior E y n hn)⟩

/-- On a noncompact connected ambient surface every regularized compact stage has nonempty
frontier, hence an outgoing boundary. -/
theorem regularizedSurfaceStage_frontier_nonempty
    (_hX : ¬ CompactSpace X) (E : CompactExhaustion X) (y : X) (n : ℕ) :
    (frontier (regularizedSurfaceStage E y n).carrier).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨(regularizedSurfaceStage E y n).carrier_nonempty, ?_⟩
  intro hcarrier
  apply _hX
  apply isCompact_univ_iff.mp
  simpa [← hcarrier] using
    (regularizedSurfaceStage E y n).isCompact_carrier

/-- The canonical cofinal nested regularized-surface schedule attached to a complex charted
second-countable space and a fixed basepoint. -/
noncomputable def complexRegularizedSurfaceStage [SecondCountableTopology X] (y : X) :
    ℕ → RegularizedCompactSurface X :=
  regularizedSurfaceStage (complex_charted_compactExhaustion X) y

end Submission
