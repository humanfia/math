import Submission.Lib.BraidedSurface

/-! Marked disk-and-band presentations of planar ribbon surfaces and motions
of their oriented boundary curves. -/

namespace Submission.Lib.BandedUnlink

open LeanEval.KnotTheory Function Set
open Submission.Lib.RibbonSurface Submission.Lib.BraidedSurface
open scoped ContDiff Topology

/-- The regular floor and the local birth and saddle charts of a descending movie. -/
def HasMovieCharts (d : ℕ) (h : Plane → ℝ) : Prop :=
  let critical := {x ∈ domain d | fderiv ℝ h x = 0}
  (∀ x ∈ domain d, 0 ≤ h x ∧ (h x = 0 ↔ x ∈ rim d)) ∧
  (∀ x ∈ rim d, fderiv ℝ h x ≠ 0) ∧
  critical.Finite ∧ InjOn h critical ∧
  ∀ a ∈ critical, ∃ (φ : Plane → Plane) (s : ℝ), (s = 1 ∨ s = -1) ∧ φ a = 0 ∧
    ContDiffAt ℝ ∞ φ a ∧ Bijective (fderiv ℝ φ a) ∧
    ∀ᶠ x in 𝓝 a, h x = h a - (φ x).1 ^ 2 + s * (φ x).2 ^ 2

def strip : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- Deleting each strip up to its two attaching edges leaves the zero-handles. -/
noncomputable def diskPart {r : ℕ} (d : ℕ) (band : Fin r → Plane → Plane) : Set Plane :=
  domain d \ ⋃ i, band i '' (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

/-- A spatial banded unlink marked on the parameter surface. Both the disks
and the strips are separately embedded families. A strip can pierce a disk
interior. Its contacts with the boundary of the disk family are its feet. -/
structure Presentation (d : ℕ) where
  spatial : Plane → R3
  smooth : ContDiff ℝ ∞ spatial
  immersion : ∀ x ∈ domain d, Injective (fderiv ℝ spatial x)
  disks : ℕ
  bands : ℕ
  disk : Fin disks → C(↥disk2, Plane)
  band : Fin bands → Plane → Plane
  bandSmooth : ∀ i, ContDiff ℝ ∞ (band i)
  bandRegular : ∀ i, ∀ x ∈ strip, Injective (fderiv ℝ (band i) x)
  bandLocation : ∀ i, ∀ x ∈ strip, band i x ∈ domain d ∧
    (band i x ∈ rim d ↔ x.2 = 0 ∨ x.2 = 1)
  embeddedBands : Injective (fun u : Fin bands × ↥strip => spatial (band u.1 u.2))
  diskCover : range (fun u : Fin disks × ↥disk2 => disk u.1 u.2) = diskPart d band
  embeddedDisks : Injective (fun u : Fin disks × ↥disk2 => spatial (disk u.1 u.2))
  feet : ∀ i, ∀ x ∈ strip, ∀ y ∈ frontier (diskPart d band),
    spatial (band i x) = spatial y → band i x = y

/-- An embedded surface in the bidisk in local simple braid charts. The sheet
number is inferred from the geometry of the base map. -/
def LocallyBraided (d : ℕ) (G : Plane → ℂ × ℂ) : Prop :=
  let p := Prod.fst ∘ G
  ContDiff ℝ ∞ G ∧ InjOn G (domain d) ∧
  (∀ x ∈ domain d, Injective (fderiv ℝ G x)) ∧
  (∀ x ∈ domain d, ‖p x‖ ≤ 1 ∧ ‖(G x).2‖ < 1) ∧
  (∀ x ∈ domain d, ‖p x‖ = 1 ↔ x ∈ rim d) ∧
  ∃ R : Finset Plane, (∀ a ∈ R, a ∈ domain d ∧ a ∉ rim d) ∧
    InjOn p (R : Set Plane) ∧ (∀ a ∈ domain d, a ∉ R → PositiveAt p a) ∧
    ∀ a ∈ R, SimpleAt p a

/-- The labels and period-one parameters follow the individual curves through
a smooth isotopy of their disjoint union. -/
def LinkMotion {ι : Type*} (u v : ι → ℝ → R3) : Prop :=
  ∃ H : ℝ → ι → ℝ → R3, H 0 = u ∧ H 1 = v ∧
    (∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => H p.1 i p.2)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i, Periodic (H s i) 1 ∧ InjOn (H s i) (Ico 0 1) ∧ ∀ t, deriv (H s i) t ≠ 0) ∧
      Pairwise fun i j => Disjoint (range (H s i)) (range (H s j))

end Submission.Lib.BandedUnlink
