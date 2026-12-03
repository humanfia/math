import Submission.Obl.Root.RegularTransportInverse
import Submission.Obl.Root.WeakGaussianTransport
import Submission.Obl.Root.GaussianHomotopyLaw
import Submission.Obl.Root.InterpolationEntropy

open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
open HomotopyPotential

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

lemma hessian_normalizedPotential {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (θ : ℝ) (x v : E) :
    fderiv ℝ (fderiv ℝ (normalizedPotential V θ)) x v v =
      (1-θ)*‖v‖^2+θ*fderiv ℝ (fderiv ℝ V) x v v := by
  have hf : fderiv ℝ (normalizedPotential V θ) = fderiv ℝ (potential V θ) := by
    funext y
    exact fderiv_add_const _
  rw [hf]
  exact hessian_potential hV θ x v

/-- Every regular law admits a globally bi-Lipschitz convex-gradient transport
from the Gaussian, with explicit upper and lower constants. -/
theorem exists_bilipschitz_gaussian_transport
    {V : E → ℝ} (hV : Regular V) {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ B*‖v‖^2) :
    ∃ (φ : E → ℝ) (e : E ≃ₜ E),
      ConvexOn ℝ univ φ ∧ ContDiff ℝ 1 φ ∧
      (e : E → E) = gradient φ ∧
      (e.symm : E → E) = gradient (FenchelReal.conjugate φ) ∧
      LipschitzWith (Real.toNNReal (4*Real.sqrt (1/b))) e ∧
      LipschitzWith (Real.toNNReal (4*Real.sqrt B)) e.symm ∧
      Measure.map e γ = volume.withDensity (fun x => ENNReal.ofReal (density V x)) ∧
      Measure.map e.symm (volume.withDensity (fun x => ENNReal.ofReal (density V x))) = γ ∧
      ∀ x y, (4*Real.sqrt B)⁻¹*‖x-y‖^2 ≤ inner ℝ (e x-e y) (x-y) := by
  obtain ⟨φ,hcφ,_,_,hlaw⟩ := WeakGaussianTransport.exists_gradient_of_regular hV
  let U := normalizedPotential V 0
  have hU : Regular U := InterpolationEntropy.regular_normalizedPotential hV (by simp)
  have hUlaw : γ = volume.withDensity (fun x => ENNReal.ofReal (density U x)) :=
    gaussian_normalizedPotential_law V
  have hUb : ∀ x v, 1*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ U) x v v ∧
      fderiv ℝ (fderiv ℝ U) x v v ≤ 1*‖v‖^2 := by
    intro x v
    have h := hessian_normalizedPotential
      (hV.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))) 0 x v
    dsimp only [U]
    simp only [h, sub_zero, one_mul, zero_mul, add_zero, le_refl, and_self]
  have hφlaw : Measure.map (gradient φ)
      (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)) := by
    rw [← hUlaw]
    exact hlaw
  obtain ⟨hφ,e,he,he',hLip,hLip',heLaw,heLaw',hmono⟩ :=
    regular_transport_homeomorph hU hV hcφ hφlaw zero_lt_one zero_lt_one hb hB hUb hVb
  refine ⟨φ,e,hcφ,hφ,he,he',hLip,?_,?_,?_,?_⟩
  · simpa only [div_one] using hLip'
  · rwa [hUlaw]
  · rwa [hUlaw]
  · simpa only [div_one] using hmono

end Submission.Obl.Root
