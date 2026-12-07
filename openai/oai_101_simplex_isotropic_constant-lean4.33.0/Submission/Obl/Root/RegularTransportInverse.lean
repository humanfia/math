import Submission.Obl.Root.RegularWeakContraction
import Submission.Obl.Root.CocoerciveGradient

open Set MeasureTheory InnerProductSpace
open scoped NNReal

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Weak contraction in both directions makes the conjugate gradients globally
inverse. The exact reverse law comes from the full supporting-vector graph. -/
theorem regular_transport_inverse
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {a A b B : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (hUb : ∀ x v, a*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ U) x v v ∧
      fderiv ℝ (fderiv ℝ U) x v v ≤ A*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ B*‖v‖^2) :
    ContDiff ℝ 1 φ ∧ ConvexOn ℝ univ (FenchelReal.conjugate φ) ∧
    ContDiff ℝ 1 (FenchelReal.conjugate φ) ∧
    LipschitzWith (Real.toNNReal (4*Real.sqrt (A/b))) (gradient φ) ∧
    LipschitzWith (Real.toNNReal (4*Real.sqrt (B/a))) (gradient (FenchelReal.conjugate φ)) ∧
    Function.LeftInverse (gradient (FenchelReal.conjugate φ)) (gradient φ) ∧
    Function.RightInverse (gradient (FenchelReal.conjugate φ)) (gradient φ) ∧
    Measure.map (gradient (FenchelReal.conjugate φ))
      (volume.withDensity (fun x => ENNReal.ofReal (density V x))) =
        volume.withDensity (fun x => ENNReal.ofReal (density U x)) := by
  haveI := regular_density_finite hU
  obtain ⟨π,hπ,hfst,hsnd,hR⟩ := convex_transport_graph hcφ
    (withDensity_absolutelyContinuous _ _) hlaw
  obtain ⟨hdom,hreverse,hgraph⟩ := WeakMongeAmpere.conjugate_graph_law
    hfst hsnd (withDensity_absolutelyContinuous _ _) (regular_density_support hV) hR
  have hcψ := FenchelReal.conjugate_convex hdom
  obtain ⟨hφ,hLipφ⟩ := regular_transport_contDiff_lipschitz hU hV hcφ hlaw hA hb
    (fun x v => (hUb x v).2) (fun x v => (hVb x v).1)
  obtain ⟨hψ,hLipψ⟩ := regular_transport_contDiff_lipschitz hV hU hcψ hreverse hB ha
    (fun x v => (hVb x v).2) (fun x v => (hUb x v).1)
  have hinv : Function.LeftInverse (gradient (FenchelReal.conjugate φ)) (gradient φ) := by
    intro x
    exact Submission.Lib.Brenier.ConvexGradientLaw.gradient_eq_of_support
      (hψ.differentiable one_ne_zero _) (FenchelReal.support_conjugate hdom
        (convex_gradient_tangent hcφ (hφ.differentiable one_ne_zero x)))
  have hgraphR : ∀ᵐ y ∂(volume.withDensity (fun x => ENNReal.ofReal (density V x))),
      ∀ z, φ (gradient (FenchelReal.conjugate φ) y) +
        inner ℝ y (z-gradient (FenchelReal.conjugate φ) y) ≤ φ z := by
    rw [hgraph] at hR
    exact ae_of_ae_map (hLipψ.continuous.measurable.prodMk measurable_id).aemeasurable hR
  have hae : (fun y => gradient φ (gradient (FenchelReal.conjugate φ) y)) =ᵐ[
      volume.withDensity (fun x => ENNReal.ofReal (density V x))] id := by
    filter_upwards [hgraphR] with y hy
    exact Submission.Lib.Brenier.ConvexGradientLaw.gradient_eq_of_support
      (hφ.differentiable one_ne_zero _) hy
  have hinv' : Function.RightInverse (gradient (FenchelReal.conjugate φ)) (gradient φ) := by
    have hs := Measure.support_subset_of_isClosed
      (isClosed_eq (hLipφ.continuous.comp hLipψ.continuous) continuous_id) hae
    intro y
    exact hs (by rw [regular_density_support hV]; trivial)
  exact ⟨hφ,hcψ,hψ,hLipφ,hLipψ,hinv,hinv',hreverse⟩

/-- A regular convex transport is a homeomorphism. Its inverse Lipschitz bound
also gives a positive strong-monotonicity constant for the forward gradient. -/
theorem regular_transport_homeomorph
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {a A b B : ℝ} (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (hUb : ∀ x v, a*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ U) x v v ∧
      fderiv ℝ (fderiv ℝ U) x v v ≤ A*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ B*‖v‖^2) :
    ContDiff ℝ 1 φ ∧ ∃ e : E ≃ₜ E,
      (e : E → E) = gradient φ ∧ (e.symm : E → E) = gradient (FenchelReal.conjugate φ) ∧
      LipschitzWith (Real.toNNReal (4*Real.sqrt (A/b))) e ∧
      LipschitzWith (Real.toNNReal (4*Real.sqrt (B/a))) e.symm ∧
      Measure.map e (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
        volume.withDensity (fun x => ENNReal.ofReal (density V x)) ∧
      Measure.map e.symm (volume.withDensity (fun x => ENNReal.ofReal (density V x))) =
        volume.withDensity (fun x => ENNReal.ofReal (density U x)) ∧
      ∀ x y, (4*Real.sqrt (B/a))⁻¹*‖x-y‖^2 ≤ inner ℝ (e x-e y) (x-y) := by
  obtain ⟨hφ,hcψ,hψ,hLipφ,hLipψ,hinv,hinv',hreverse⟩ :=
    regular_transport_inverse hU hV hcφ hlaw ha hA hb hB hUb hVb
  let e : E ≃ₜ E :=
    { toEquiv := ⟨gradient φ,gradient (FenchelReal.conjugate φ),hinv,hinv'⟩
      continuous_toFun := hLipφ.continuous
      continuous_invFun := hLipψ.continuous }
  refine ⟨hφ,e,rfl,rfl,hLipφ,hLipψ,hlaw,hreverse,?_⟩
  apply CocoerciveGradient.strongly_monotone_of_inverse_gradient hcψ
    (hψ.differentiable one_ne_zero) (by positivity : 0 < 4*Real.sqrt (B/a)) _ hinv
  intro x y
  simpa only [Real.coe_toNNReal (4*Real.sqrt (B/a)) (by positivity)] using hLipψ.norm_sub_le x y

end Submission.Obl.Root
