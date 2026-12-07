import Submission.Obl.hs304_escape_cutoff_decay.KernelDifferences
import Submission.Obl.hs304_escape_cutoff_decay.UniformTranslation

/-!
# Qualitative convolution regularization

A compact family of translated first kernels has a common compact support.
Uniform translation continuity of the second kernel therefore gives a modulus
for the output differences relative to the `L¹` size of the input differences.
No escape-time estimate and no no-loss comparison are assumed or asserted here.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Pointwise

/-- The generic analytic part of the cutoff construction. The quantitative
NSS input is the separate comparison of `I g` with the output displacement. -/
theorem convolution_regularization
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (u v F I : G → ℝ)
    (hF : ∀ z : G, F z = ∫ t, u t * v (t⁻¹ * z) ∂μ)
    (hI : ∀ g : G, I g = ∫ t, |u (g * t) - u t| ∂μ)
    (hu : Continuous u) (hcu : HasCompactSupport u)
    (hv : Continuous v) (hcv : HasCompactSupport v)
    (hvbound : ∀ z : G, |v z| ≤ 1) :
    Continuous F ∧ HasCompactSupport F ∧
      (∀ g y : G, |F (g * y) - F y| ≤ I g) ∧
      (∀ L : Set G, (∀ a b : G, u a ≠ 0 → v b ≠ 0 → a * b ∈ L) →
        ∀ z : G, z ∉ L → F z = 0) ∧
      (∀ A : Set G, IsCompact A → ∀ ε : ℝ, 0 < ε →
        ∃ V : Set G, V ∈ nhds (1 : G) ∧
          ∀ g : G, g ∈ A → ∀ h : G, h ∈ V → ∀ y : G,
            |(F (g * (h * y)) - F (h * y)) - (F (g * y) - F y)| ≤ ε * I g) := by
  have hFfun : F = kernelConvolution μ u v := funext hF
  have hIfun : I = translateL1 μ u := funext hI
  subst F
  subst I
  refine ⟨kernelConvolution_continuous μ hu hcu hv hcv,
    kernelConvolution_hasCompactSupport μ hcu hcv,
    kernelConvolution_difference_bound μ hu hcu hv hvbound, ?_, ?_⟩
  · intro L hL z hz
    exact kernelConvolution_eq_zero_of_support_mul μ hL hz
  · intro A hA ε hε
    let T : Set G := (A⁻¹ * tsupport u) ∪ tsupport u
    have hT : IsCompact T := (hA.inv.mul hcu).union hcu
    obtain ⟨V, hV, hmod⟩ :=
      compact_support_uniform_conjugate_translation v hv hcv T hT hε
    refine ⟨V, hV, ?_⟩
    intro g hg h hh y
    apply kernelConvolution_relative_difference μ hu hcu hv (translate_difference_support hg)
    intro t ht z
    simpa only [mul_assoc] using (hmod h hh t ht z).le

end Submission.Obl.hs304_escape_cutoff_decay
