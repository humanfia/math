import Submission.APLinearFormsAdmissible
import Submission.CubeProductControl

open scoped BigOperators

namespace Submission.APLinearFormsEstimate

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.CubeProductControl
open Submission.APLinearFormsBudget
open Submission.APLinearForms
open Submission.APLinearFormsAdmissible

theorem selected_apBlowup_configurationAverage
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (selected : Finset (APBlowupAddress length)) :
    |configurationAverage (Fact.out : modulus.Prime).pos
        (fun point : Fin (length * 2) → ZMod modulus =>
          ∏ address ∈ selected,
            majorant ((apBlowupForm address).evalMod point)) - 1| ≤ error := by
  classical
  let family : APBlowupAddress length →
      Submission.LinearForms.AffineForm (length * 2) := apBlowupForm
  have hAdmissible := apBlowupForms_admissibleMod hLength hLengthModulus
  have hFamily := restrictedFamily_isAdmissibleWithin family selected
    (apBlowup_arity_le_budget length) (apBlowup_forms_le_budget length)
    (fun address => apBlowup_coefficients_bounded_budget address)
    hAdmissible.1 hAdmissible.2
  have hEstimate := hLinearForms (length * 2) selected.card
    (restrictedFamily family selected) hFamily
  have hProducts :
      (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ item : Fin selected.card,
          majorant (((restrictedFamily family selected) item).evalMod point)) =
      (fun point : Fin (length * 2) → ZMod modulus =>
        ∏ address ∈ selected,
          majorant ((apBlowupForm address).evalMod point)) := by
    funext point
    simpa only [family, restrictedFamily] using finsetProduct_equivFin selected
      (fun address => majorant ((apBlowupForm address).evalMod point))
  rwa [hProducts] at hEstimate

end Submission.APLinearFormsEstimate
