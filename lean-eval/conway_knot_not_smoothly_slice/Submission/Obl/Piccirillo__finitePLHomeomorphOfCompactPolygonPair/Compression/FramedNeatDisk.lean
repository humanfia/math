-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedNeatDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.NeatFromCorner
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalBoundary

/-! An embedded neat disk in an arbitrary prescribed neighborhood of an
embedded spanning disk, with a smooth motion identifying the recovered rim. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace (IsZeroFraming)
open Submission.Lib.MeridianModels (Tube)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open scoped ContDiff

/-- An essential neat disk descends through a two-sheeted covering of an
open part of a three-manifold with locally Euclidean physical coordinates. -/
def NeatDiskDescent : Prop :=
  ∀ (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z]
    (q : Y → R3) (p : Z → Y) (ρ : R3 → ℝ),
    IsLocalHomeomorph q → IsOpen (range p) → IsCoveringMapOn p (range p) →
    (∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2) → ContDiff ℝ ∞ ρ →
    (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) →
    Nonempty (NeatCompressionDisk (q ∘ p) ρ) → Nonempty (NeatCompressionDisk q ρ)

theorem FramedLevelCompression.neat_disk {J : Knot} {t : Tube} {U : Set R3} {δ : ℝ}
    (F : FramedLevelCompression t U δ) (ht : IsZeroFraming J t)
    (frontiers : SphericalFrontiers) (descent : NeatDiskDescent) :
    ∃ (d : NeatCompressionDisk (id : R3 → R3) F.level) (K : Knot), range d.disk ⊆ F.region ∧
      range (fun z : Circle => d.disk (roundRim z)) = range K.curve ∧
      SmoothMotionIn U (range K.curve) (range J.curve) := by
  obtain ⟨L,chain,corner⟩ := F.disk.terminal_corner F.openRegion (F.smooth.differentiable (by simp))
  obtain ⟨C⟩ := corner univ isOpen_univ (subset_univ _)
  have top := C.neat F.smooth F.regular (C.spheres_of_frontiers F.smooth F.regular frontiers)
  obtain ⟨d⟩ := F.disk.descend (fun _ q => Nonempty (NeatCompressionDisk q F.level))
    (fun Y Z _ _ q p hq ho hc hd => descent Y Z q p F.level hq ho hc hd F.smooth F.regular) chain top
  exact F.recover_neat_in ht d

theorem neat_spanning_disk_in_open {J : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {U : Set R3} (hU : IsOpen U) (d : C(Disk,R3)) (hd : Function.Injective d) (hu : range d ⊆ U)
    (hrim : range (fun z : Square => d (includeSquare z)) = range J.curve)
    (frontiers : SphericalFrontiers) (descent : NeatDiskDescent) :
    ∃ (ρ : R3 → ℝ), ContDiff ℝ ∞ ρ ∧ IsCompact {x | ρ x = 0} ∧
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
      ∃ (D : NeatCompressionDisk (id : R3 → R3) ρ) (K : Knot), range D.disk ⊆ U ∧
        range (fun z : Circle => D.disk (roundRim z)) = range K.curve ∧
        SmoothMotionIn U (range K.curve) (range J.curve) := by
  obtain ⟨F⟩ := framedLevelCompression_of_spanning_disk ht hU d hd hu hrim
    (show (0 : ℝ) < 1 by norm_num) (by linarith [Real.pi_gt_three])
  obtain ⟨D,K,hD,hK,motion⟩ := F.neat_disk ht frontiers descent
  exact ⟨F.level,F.smooth,F.compact,F.regular,D,K,hD.trans F.regionWithin,hK,motion⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
