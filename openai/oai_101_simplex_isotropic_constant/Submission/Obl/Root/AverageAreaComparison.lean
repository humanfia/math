import Submission.Obl.Root.SubgradientArea
import Submission.Obl.Root.AverageDerivative

open Set MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every penalized translated average obeys the weighted comparison inequality.
This step uses only within-set derivatives and the original exact coupling law. -/
theorem averaged_jacobian_integral_comparison
    {φ : E → ℝ} (hcφ : ConvexOn ℝ univ φ)
    {F : E → E} {J : E → E →L[ℝ] E} {D : Set E}
    (hD : MeasurableSet D) (hDae : ∀ᵐ x ∂(volume : Measure E), x ∈ D)
    (hd : ∀ x ∈ D, HasFDerivWithinAt F (J x) D x)
    (hsupport : ∀ x ∈ D, ∀ z, φ x+inner ℝ (F x) (z-x) ≤ φ z)
    {h : E} {a ε c C : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    (hdelta : ∀ x, φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖))
    (hnoncrit : ∀ x ∈ shiftedDomain D h, (averageJacobian J h ε x).det ≠ 0)
    {π : Measure (E × E)} {μ : Measure E} {g : E → ℝ≥0∞}
    (hfst : Measure.map Prod.fst π = μ)
    (hsnd : Measure.map Prod.snd π = volume.withDensity g)
    (hfull : (volume.withDensity g).support = univ)
    (hR : ∀ᵐ p ∂π, ∀ z, φ p.1+inner ℝ p.2 (z-p.1) ≤ φ z) :
    (∫⁻ x in comparisonRegion φ h a ε,
      ENNReal.ofReal |(averageJacobian J h ε x).det| * g (averageMap F h ε x)) ≤
      μ (comparisonRegion φ h a ε) := by
  let A := comparisonRegion φ h a ε
  let v := averagePotential φ h a ε
  have hφc : Continuous φ := continuousOn_univ.mp (hcφ.continuousOn isOpen_univ)
  have hA : IsOpen A := comparisonRegion_open hφc h a ε
  have hAb : Bornology.IsBounded A := comparisonRegion_bounded hε hc hC ha hlower hdelta
  have hDm := measurableSet_shiftedDomain hD h
  have hDa := shiftedDomain_ae hDae h
  have hdom : FenchelReal.domain v = univ :=
    FenchelReal.domain_eq_univ_of_quadratic_lower (by positivity : 0 < 2*c/(2+ε))
      (averagePotential_quadratic_lower hc hε.le hlower h a)
  have har := weighted_subgradient_area_lower hdom
    (D := A ∩ shiftedDomain D h) (s := A) (hA.measurableSet.inter hDm) inter_subset_left
    (fun x hx => (hasFDerivWithinAt_averageMap hd hx.2 ε).mono inter_subset_right)
    (fun x hx => hnoncrit x hx.2)
    (fun x hx => averagePotential_support hε.le
      (hsupport (x+h) hx.2.1) (hsupport (x-h) hx.2.2) a) g
  have hre : (volume : Measure E).restrict (A ∩ shiftedDomain D h) = volume.restrict A := by
    rw [← Measure.restrict_restrict hA.measurableSet, Measure.restrict_eq_self_of_ae_mem hDa]
  rw [hre] at har
  exact har.trans (subgradient_mass_comparison hcφ hA hAb
    (fun _ hx => hx) (comparisonRegion_boundary hφc h a ε) hfst hsnd
    (withDensity_absolutelyContinuous _ _) hfull hR)

end Submission.Obl.Root.WeakMongeAmpere
