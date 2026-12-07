import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.LongitudeCurve
import Submission.Obl.Piccirillo__matchCollaredSolidTori.CylinderEndpoint
import Submission.Obl.Piccirillo__matchCollaredSolidTori.ModelProduct
import Submission.Obl.Piccirillo__matchCollaredSolidTori.Reduction

/-! Match collared solid tori by realizing a change of marked open-tube
coordinates on one centered disk bundle and transporting the concentric shell. -/

open LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
open Submission.Obl.Piccirillo__matchCollaredSolidTori

theorem Submission.Piccirillo.matchCollaredSolidTori :
    ∀ (b : AffineBasis (Fin 4) ℝ R3) (e f : Chart (solid b)) (h : solid b ≃ₜ solid b),
      FixesBoundary h → Carries h e.mark f.mark →
      ∃ g : solid b ≃ₜ solid b, FixesBoundary g ∧ Carries g e.carrier f.carrier :=
  match_of_same_core_products
    (product_of_same_core TorusCurves.straighten_lifted_longitude compact_logspace_endpoint)
