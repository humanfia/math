import Submission.Obl.Root.RegularTransportGrowth
import Submission.Obl.Root.WeakCaffarelliLaw
import Submission.Obl.Root.FiniteDifferenceSupport

open Set MeasureTheory InnerProductSpace
open scoped NNReal

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Weak Caffarelli contraction for regular source and target densities. -/
theorem regular_transport_second_difference
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {α b : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v) :
    ∀ x h : E, φ (x+h)+φ (x-h)-2*φ x ≤ 2*Real.sqrt (α/b)*‖h‖^2 := by
  haveI := regular_density_finite hU
  obtain ⟨c,B,hc,hlower⟩ := regular_transport_quadratic_lower hU hV hcφ hlaw
  obtain ⟨K,hK,hgrowth⟩ := regular_transport_subgradient_growth hU hV hcφ hlaw
  have hUs : ContDiff ℝ 2 U := hU.1.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hVs : ContDiff ℝ 2 V := hV.1.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  exact WeakMongeAmpere.second_difference_le_of_transport_lower_envelope
    (μ := volume.withDensity (fun x => ENNReal.ofReal (density U x))) hcφ hUs hVs
    hα hb hUb hVb rfl hlaw hc hK hlower hgrowth

/-- Every finite convex transport between regular laws is C1 and has a global
Lipschitz gradient, with constants controlled by the two curvature bounds. -/
theorem regular_transport_contDiff_lipschitz
    {U V φ : E → ℝ} (hU : Regular U) (hV : Regular V) (hcφ : ConvexOn ℝ univ φ)
    (hlaw : Measure.map (gradient φ) (volume.withDensity (fun x => ENNReal.ofReal (density U x))) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v) :
    ContDiff ℝ 1 φ ∧ LipschitzWith (Real.toNNReal (4*Real.sqrt (α/b))) (gradient φ) := by
  have hδ := regular_transport_second_difference hU hV hcφ hlaw hα.le hb hUb hVb
  have hφc : Continuous φ := continuousOn_univ.mp (hcφ.continuousOn isOpen_univ)
  let Γ : Set (E × E) := {p | ∀ z, φ p.1+inner ℝ p.2 (z-p.1) ≤ φ z}
  have hdense : Dense (Prod.fst '' Γ) := by
    apply ((volume : Measure E).dense_of_ae
      (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hcφ volume)).mono
    intro x hx
    exact ⟨(x,gradient φ x),convex_gradient_tangent hcφ hx,rfl⟩
  have ht := FiniteDifferenceSupport.contDiff_of_second_difference hφc
    (by positivity : 0 < 2*Real.sqrt (α/b)) hδ hdense (fun _ hp => hp)
  refine ⟨ht.1,?_⟩
  convert! ht.2.1 using 1
  congr 1
  ring

end Submission.Obl.Root
