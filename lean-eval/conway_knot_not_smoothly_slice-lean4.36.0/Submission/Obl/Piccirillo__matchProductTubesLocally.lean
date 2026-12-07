import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__matchProductTubesLocally.ModelProduct
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderEndpoint
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.LongitudeCurve
import Submission.Obl.Piccirillo__matchProductTubesLocally.SameCoreComparison

open Submission.Obl.Piccirillo__matchProductTubesLocally

theorem Submission.Piccirillo.matchProductTubesLocally : ∀ (b : AffineBasis (Fin 4) ℝ LeanEval.KnotTheory.R3) (e f : Submission.Lib.PolyhedralTorus.Chart (Submission.Lib.PolyhedralPairs.solid b)) (h : (Submission.Lib.PolyhedralPairs.solid b) ≃ₜ (Submission.Lib.PolyhedralPairs.solid b)) (U : Set LeanEval.KnotTheory.R3), Submission.Lib.PolyhedralTorus.Chart.HasAffineFormulas e → Submission.Lib.PolyhedralTorus.Chart.HasAffineFormulas f → Submission.Lib.PolyhedralPairs.FixesBoundary h → Submission.Lib.PolyhedralPairs.Carries h (Submission.Lib.PolyhedralTorus.Chart.mark e) (Submission.Lib.PolyhedralTorus.Chart.mark f) → IsOpen U → (Submission.Lib.PolyhedralTorus.Chart.mark e) ⊆ U → U ⊆ interior (Submission.Lib.PolyhedralPairs.solid b) → ∃ (p q : Submission.Lib.PolyhedralTorus.Chart (Submission.Lib.PolyhedralPairs.solid b)) (k : (Submission.Lib.PolyhedralPairs.solid b) ≃ₜ (Submission.Lib.PolyhedralPairs.solid b)), Submission.Lib.PolyhedralTorus.Chart.HasAffineFormulas p ∧ Submission.Lib.PolyhedralTorus.Chart.HasAffineFormulas q ∧ (Submission.Lib.PolyhedralTorus.Chart.mark p) = (Submission.Lib.PolyhedralTorus.Chart.mark e) ∧ (Submission.Lib.PolyhedralTorus.Chart.mark q) = (Submission.Lib.PolyhedralTorus.Chart.mark f) ∧ (Submission.Lib.PolyhedralTorus.Chart.carrier p) ⊆ U ∧ (∀ x : (Submission.Lib.PolyhedralPairs.solid b), x.val ∉ U → k x = h x) ∧ Submission.Lib.PolyhedralPairs.Carries k (Submission.Lib.PolyhedralTorus.Chart.carrier p) (Submission.Lib.PolyhedralTorus.Chart.carrier q) :=
  local_match_of_marked_products
    (product_of_same_core TorusCurves.straighten_lifted_longitude compact_logspace_endpoint)
