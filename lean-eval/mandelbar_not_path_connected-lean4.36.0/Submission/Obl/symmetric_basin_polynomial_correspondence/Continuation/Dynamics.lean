import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_characteristic_component_properties
import Submission.Obl.equal_degree_semiconjugacy_rigidity

open Set Filter Topology Function
open LeanEval.ComplexAnalysis

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

open Submission.Obl.equal_degree_semiconjugacy_rigidity

/-- The return map has the analytic, open, and closed map properties needed above. -/
theorem return_map_regular (c : ℂ) :
    AnalyticOnNhd ℂ ((Tantibar c)^[10]) univ ∧
    IsOpenMap ((Tantibar c)^[10]) ∧ IsClosedMap ((Tantibar c)^[10]) := by
  have he : (returnPoly c).eval = (Tantibar c)^[10] := funext (eval_returnPoly c)
  rw [← he]
  exact ⟨AnalyticOnNhd.eval_polynomial _,
    ((returnPoly c).isOpenQuotientMap_eval (by rw [natDegree_returnPoly]; norm_num)).isOpenMap,
    (returnPoly c).isClosedMap_eval⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
