import Submission.Obl.Root.AverageAreaComparison
import Submission.Obl.Root.AverageWeight
import Submission.Obl.Root.FatouComparison

open Set MeasureTheory InnerProductSpace Filter
open scoped Topology ENNReal

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Strict excess of the limiting averaged density rules out the comparison
region. Penalized averages are controlled by area comparison and Fatou's lemma. -/
theorem comparisonRegion_zero_eq_empty
    {φ V : E → ℝ} (hcφ : ConvexOn ℝ univ φ) (hV : Continuous V)
    {F : E → E} (hF : Measurable F) {J : E → E →L[ℝ] E}
    (hJm : AEStronglyMeasurable J volume) {D : Set E}
    (hD : MeasurableSet D) (hDae : ∀ᵐ x ∂(volume : Measure E), x ∈ D)
    (hd : ∀ x ∈ D, HasFDerivWithinAt F (J x) D x)
    (hsupport : ∀ x ∈ D, ∀ z, φ x+inner ℝ (F x) (z-x) ≤ φ z)
    {h : E} {a c C : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    (hdelta : ∀ x, φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖))
    (hnoncrit : ∀ ε : ℝ, 0 < ε → ∀ x ∈ shiftedDomain D h,
      (averageJacobian J h ε x).det ≠ 0)
    {π : Measure (E × E)} {μ : Measure E} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {ρ : E → ℝ≥0∞} (hμ : μ = volume.withDensity ρ)
    (hfst : Measure.map Prod.fst π = μ)
    (hsnd : Measure.map Prod.snd π = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    (hfull : (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))).support = univ)
    (hR : ∀ᵐ p ∂π, ∀ z, φ p.1+inner ℝ p.2 (z-p.1) ≤ φ z)
    {k : ℝ≥0∞} (hk : 1 < k) (hkfin : k ≠ ⊤)
    (hstrict : ∀ᵐ x ∂(volume : Measure E).restrict (comparisonRegion φ h a 0),
      k*ρ x ≤ averagedWeight V F J h 0 x) :
    comparisonRegion φ h a 0 = ∅ := by
  let ε : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hφc : Continuous φ := continuousOn_univ.mp (hcφ.continuousOn isOpen_univ)
  apply FatouComparison.isOpen_eq_empty_of_strict_density hμ
    (comparisonRegion_open hφc h a 0)
    (fun n => (comparisonRegion_open hφc h a (ε n)).measurableSet)
    (fun n => comparisonRegion_subset_zero
      (fun x => (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hlower x)) ha (hεpos n).le)
    (fun n => averagedWeight_aemeasurable hV.measurable hF hJm h (ε n))
    (Filter.Eventually.of_forall fun x _ => averagedWeight_tendsto hV F J h x hεlim)
    (Filter.Eventually.of_forall fun x hx => eventually_mem_comparisonRegion hεlim hx)
    ?_ hk hkfin hstrict
  intro n
  have hh := averaged_jacobian_integral_comparison hcφ hD hDae hd hsupport
    (hεpos n) ha hc hC hlower hdelta (hnoncrit (ε n) (hεpos n)) hfst hsnd hfull hR
  simpa only [averagedWeight, ENNReal.ofReal_mul (abs_nonneg _)] using hh

end Submission.Obl.Root.WeakMongeAmpere
