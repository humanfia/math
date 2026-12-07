-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.Spanning
set_option linter.unusedVariables false


theorem Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.spanning : ∀ (t : Fin 4 → LeanEval.KnotTheory.R3) (D : Set LeanEval.KnotTheory.R3) (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3), AffineIndependent ℝ t → D = convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set LeanEval.KnotTheory.R3) → (∀ x ∈ D ∩ frontier (Submission.Lib.PolyhedralPairs.solid t), ∃ F : Finset (LeanEval.KnotTheory.R3 →ᵃ[ℝ] LeanEval.KnotTheory.R3), Filter.Eventually (fun y => ∃ L ∈ F, h y = L y) (nhds x)) → ∃ (P : Set LeanEval.KnotTheory.R3) (f : D ≃ₜ P), Submission.Lib.PolyhedralTorus.HasAffineFormulas f D ∧ (∀ x : D, x.val ∈ frontier (Submission.Lib.PolyhedralPairs.solid t) → (f x).val = h x.val) ∧ (∀ x : D, x.val ∉ frontier (Submission.Lib.PolyhedralPairs.solid t) → (f x).val ∈ h '' interior (Submission.Lib.PolyhedralPairs.solid t)) := by
  intro t D h ind hD germ
  subst D
  obtain ⟨P, d, ⟨F, aff⟩, rim, inside⟩ :=
    Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.spatial_section_disk t h ind germ
  exact ⟨P, d, ⟨F, fun x _ => aff x⟩, rim, inside⟩
