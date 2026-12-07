import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.ExchangedFilling

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem Submission.Piccirillo.plBallOfPolyhedralBoundaryImage : ∀ (t : Fin 4 → LeanEval.KnotTheory.R3) (e : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3), AffineIndependent ℝ t → (∃ F : Finset (LeanEval.KnotTheory.R3 →ᵃ[ℝ] LeanEval.KnotTheory.R3), ∀ x ∈ frontier (Submission.Lib.PolyhedralPairs.solid t), ∃ L ∈ F, e x = L x) → ∃ q : Submission.Lib.PolyhedralPairs.solid t ≃ₜ (e '' Submission.Lib.PolyhedralPairs.solid t), Submission.Lib.PolyhedralTorus.HasAffineFormulas q (Submission.Lib.PolyhedralPairs.solid t) :=
  cell_of_exchanged_surfaces fill_exchanged_surfaces
