-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TerminalBoundary.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerFrontier

/-! Recognizing the frontier components of the last region through the
finite lifted polyhedral presentation and the splitting of its double covers. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Topology Metric LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra
open scoped ContDiff

/-- Spherical boundary recognition in the category of compact regions with
ambient half-space charts and polyhedral sheets presenting their frontier. -/
def SphericalFrontiers : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (q : Y → R3) (V : Set Y),
    IsLocalHomeomorph q → IsCompact V → IsPathConnected V → HasHalfSpaceCharts V →
    DoubleCoverSections V → ∀ (ι : Type) [Fintype ι] (P : ι → PolyhedralSheet q),
    (⋃ i, (P i).image) = frontier V → interior (frontier V) = ∅ →
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier V)) →
    ∀ x : frontier V, Nonempty (connectedComponent x ≃ₜ sphere (0 : R3) 1)

theorem TerminalCorner.spheres_of_frontiers {ρ : R3 → ℝ} {O : Set R3} {A : AffineLevelDisk ρ O}
    {L : LiftedDisk A.baseMap} {U : Set L.ambient} (C : TerminalCorner A L U)
    (smooth : ContDiff ℝ ∞ ρ) (regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (recognize : SphericalFrontiers) :
    ∀ x ∈ cornerRim (A.physicalProjection L) ρ A.sign C.cutoff.height,
      Nonempty (connectedComponentIn (cornerRim (A.physicalProjection L) ρ A.sign C.cutoff.height) x ≃ₜ
        sphere (0 : R3) 1) := by
  let := L.hausdorff
  let V := cornerRegion (A.physicalProjection L) ρ A.sign C.cutoff.height
  obtain ⟨hfront,hempty,hcharts,hatlas⟩ := CornerModel.corner_frontier_data
    (A.physicalProjection L) (A.physical_local L) smooth regular A.sign A.sign_unit C.cutoff
  let S := C.polyhedral
  let := S.finiteIndex
  have parts := recognize L.ambient S.projection V S.localProjection C.compact C.pathConnected hcharts
    C.sections S.index S.sheets (S.covers.trans hfront.symm) (hfront ▸ hempty) (hfront ▸ hatlas)
  rw [← hfront]
  intro x hx
  obtain ⟨e⟩ := parts ⟨x,hx⟩
  let Cx := connectedComponent (⟨x,hx⟩ : frontier V)
  let incl := (IsEmbedding.subtypeVal (p := (· ∈ frontier V))).homeomorphImage Cx
  exact ⟨(Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans (incl.symm.trans e)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
