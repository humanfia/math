-- Adapted from this LOT tree, o156/c951742, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.DiskReduction
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
import Submission.Lib.PolyhedralCollar

/-! Install a properly embedded PL disk, with its prescribed parametrization, in the
tetrahedron chosen by the relative trace straightener. -/

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Lib.PolyhedralCollar Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

theorem Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.straighten : ∀ (s : Finset LeanEval.KnotTheory.R3) (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3) (U : Set LeanEval.KnotTheory.R3), s.card = 3 → AffineIndependent ℝ ((↑) : s → LeanEval.KnotTheory.R3) → IsOpen U → convexHull ℝ (s : Set LeanEval.KnotTheory.R3) \ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set LeanEval.KnotTheory.R3)) ⊆ U → (∀ x ∈ (⋃ v ∈ s, convexHull ℝ (s.erase v : Set LeanEval.KnotTheory.R3)), (∃ F : Finset (LeanEval.KnotTheory.R3 →ᵃ[ℝ] LeanEval.KnotTheory.R3), Filter.Eventually (fun y => ∃ L ∈ F, h y = L y) (nhds x))) → ∃ (g : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3) (K : Set LeanEval.KnotTheory.R3), IsCompact K ∧ K ⊆ U ∧ Set.EqOn g h Kᶜ ∧ ∀ x ∈ convexHull ℝ (s : Set LeanEval.KnotTheory.R3), (∃ F : Finset (LeanEval.KnotTheory.R3 →ᵃ[ℝ] LeanEval.KnotTheory.R3), Filter.Eventually (fun y => ∃ L ∈ F, g y = L y) (nhds x)) := by
  refine straighten_of_installed_section ?_
  intro t h ht hsub hrim
  let D := convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set R3)
  obtain ⟨P, f, hPL, hboundary, hinside⟩ :=
    Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.spanning t D h ht rfl hrim
  obtain ⟨u, hu, hmark⟩ :=
    Submission.Piccirillo.extendProperDiskAcrossCutBall t D h ht rfl hrim P f hPL hboundary hinside
  have hcompact : IsCompact (solid t) := (finite_range t).isCompact_convexHull ℝ
  obtain ⟨e, he, hoff⟩ := paste_region hcompact.isClosed h u hu
  obtain ⟨F, hF⟩ := hPL
  refine ⟨e, hoff, F, fun x hx => ?_⟩
  let y : solid t := ⟨x, hsub hx⟩
  obtain ⟨L, hL, hformula⟩ := hF ⟨x, hx⟩ hx
  exact ⟨L, hL, (he y).trans ((hmark y hx).trans hformula)⟩
