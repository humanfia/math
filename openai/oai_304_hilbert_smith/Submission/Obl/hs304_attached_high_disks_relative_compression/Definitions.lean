import Mathlib

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

noncomputable section

open Set Metric Topology

abbrev CellSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ClosedDisk (n : ℕ) := ↥(closedBall (0 : CellSpace n) 1)
abbrev OpenDisk (n : ℕ) := ↥(ball (0 : CellSpace n) 1)

/-- Inclusion of the open unit ball into the closed unit ball. -/
def openDiskInclusion (n : ℕ) : C(OpenDisk n, ClosedDisk n) :=
  ⟨Set.inclusion ball_subset_closedBall, continuous_inclusion _⟩

/-- The elementary topology and point identifications of a simultaneous attachment.
The characteristic maps use ordinary Euclidean disks. -/
structure DiskAttachment {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) where
  ι : Type
  dim : ι → ℕ
  cell : ∀ i, C(ClosedDisk (dim i), Y)
  boundary_mem : ∀ (i : ι) (z : ClosedDisk (dim i)), ‖(z : CellSpace (dim i))‖ = 1 →
    cell i z ∈ Set.range f
  closed_iff : ∀ F : Set Y, IsClosed F ↔
    IsClosed (f ⁻¹' F) ∧ ∀ i, IsClosed (cell i ⁻¹' F)
  interior_injective : Function.Injective
    (fun p : Σ i, OpenDisk (dim i) => cell p.1 (openDiskInclusion _ p.2))
  interior_ne_base : ∀ (i : ι) (z : OpenDisk (dim i)) x,
    cell i (openDiskInclusion _ z) ≠ f x
  cover : ∀ y, (∃ x, f x = y) ∨
    ∃ (i : ι) (z : OpenDisk (dim i)), cell i (openDiskInclusion _ z) = y

namespace DiskAttachment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  (c : DiskAttachment f)

/-- Parametrization of an attached open cell. -/
def interiorMap (i : c.ι) : C(OpenDisk (c.dim i), Y) :=
  (c.cell i).comp (openDiskInclusion _)

/-- The open cell as a subset of the attached space. -/
def openCell (i : c.ι) : Set Y := Set.range (c.interiorMap i)

end DiskAttachment

end

end Submission.Obl.hs304_attached_high_disks_relative_compression
