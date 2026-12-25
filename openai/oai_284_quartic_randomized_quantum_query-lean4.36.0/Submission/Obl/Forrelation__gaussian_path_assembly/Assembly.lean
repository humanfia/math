import Submission.Obl.Forrelation__gaussian_path_assembly.Recurrence
import Submission.Obl.Forrelation__gaussian_path_assembly.Interpolation
import Submission.Obl.Forrelation__gaussian_path_assembly.Zero

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory Set
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

 theorem expectation_comparison (k t : ℕ) (f : (Coord k t → Bool) → ℝ)
    (hT : Transfer k t f) (B : ℝ) (hB : 0 ≤ B)
    (hlevel : ∀ y : Coord k t → ℝ, (∀ i, |y i| ≤ 1 / 2) →
      derivativeLevel (k + 2) f y ≤ B) :
    |(∫ G, extensionDerivative f (point k t 1 G) ∅ ∂γ k t) -
      extensionDerivative f (fun _ => 0) ∅| ≤ coeffBound t ^ (k + 1) * B := by
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖∫ G, slope k t f s G ∂γ k t‖ ≤ coeffBound t ^ (k + 1) * B := by
    rw [Real.norm_eq_abs]
    unfold slope
    rw [integral_finsetSum _ (fun j _ => integrable_weighted_extension k t f hs.1 hs.2 _
      (fun G => gaussianCDF (G (0,j))) (continuous_g.comp (continuous_apply _))
      ⟨1 / 2, fun G => abs_gaussianCDF_le_half _⟩)]
    exact abs_derivative_expectation_le k t f hT hs.1 hs.2 B hB hlevel
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => ∫ G, extensionDerivative f (point k t s G) ∅ ∂γ k t)
    (f' := fun s => ∫ G, slope k t f s G ∂γ k t)
    (fun s (hs : s ∈ Icc (0 : ℝ) 1) => (expectation_deriv k t f hs.1 hs.2).hasDerivWithinAt)
    hbound (convex_Icc (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  simpa only [expectation_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hm

end Submission.Obl.Forrelation__gaussian_path_assembly
