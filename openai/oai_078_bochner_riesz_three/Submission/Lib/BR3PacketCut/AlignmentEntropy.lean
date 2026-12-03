/-
Adapted from: here:o044
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/AlignmentEntropy.lean
o044 branch x0225, revision 8e910c9. Earlier attributions are retained below.
-/

import Submission.Lib.BR3PacketFinite.InformationRepayment

/-!
The information obstruction for a misaligned earlier aperture. Conditioning
labels may have finite reconstruction lists; they need not determine one
another exactly. All entropies use the same current law, including any
stochastic contributor labels.
-/

namespace Submission.Lib.BR3PacketCut

open MeasureTheory Submission.Lib.BR3PacketFinite.Information

variable {Ω X Y A B U : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype U]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace U]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass A]
  [MeasurableSingletonClass B] [MeasurableSingletonClass U]

omit [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype U] in
/-- Injectively recording a conditioning label leaves its information
unchanged, by the accepted conditional-entropy invariance. -/
theorem information_condition_injective (μ : Measure Ω)
    (x : Ω → X) (y : Ω → Y) (a : Ω → A)
    (hx : Measurable x) (hy : Measurable y) (ha : Measurable a)
    (f : A → U) (hf : Function.Injective f) :
    information μ x y (f ∘ a) = information μ x y a := by
  have h₁ := conditional_comp_injective μ hx ha f hf
  have h₂ := conditional_comp_injective μ hx (hy.prodMk ha)
    (fun p : Y × A => (p.1, f p.2)) (by
      intro p q h
      exact Prod.ext (congrArg (fun z : Y × U => z.1) h)
        (hf (congrArg (fun z : Y × U => z.2) h)))
  rw [information_eq_conditional, information_eq_conditional]
  simp only [Function.comp_def] at h₁ h₂ ⊢
  rw [h₁, h₂]

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
  [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
/-- Conditional information is bounded by the entropy of its first label. -/
theorem information_le_first_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (y : Ω → Y) (a : Ω → A)
    (hx : Measurable x) (hy : Measurable y) (ha : Measurable a) :
    information μ x y a ≤ conditional μ x a := by
  rw [information_eq_conditional]
  exact sub_le_self _ (conditional_nonneg μ hx (hy.prodMk ha))

omit [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- Changing conditioning from `a` to `b` costs only the two relevant
reconstruction lists. If `a` is assigned to `x`, its second cost is zero. -/
theorem information_change_conditioning_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → X) (y : Ω → Y) (a : Ω → A) (b : Ω → B)
    (hx : Measurable x) (hy : Measurable y) (ha : Measurable a) (hb : Measurable b) :
    information μ x y a - information μ x y b ≤
      conditional μ b a + conditional μ a (fun ω => (x ω, b ω)) := by
  have h₁ := information_interaction μ hx hy hb ha
  have hn := information_nonneg μ hb hy (hx.prodMk ha)
  have h₂ := information_increment_le_dependence μ hx hy ha hb
  have hbnd₁ := information_le_first_conditional μ b y a hb hy ha
  have hbnd₂ := information_le_first_conditional μ a y (fun ω => (x ω, b ω))
    ha hy (hx.prodMk hb)
  have hswap := information_condition_injective μ x y (fun ω => (b ω, a ω))
    hx hy (hb.prodMk ha) Prod.swap Prod.swap_injective
  change information μ x y (fun ω => (a ω, b ω)) =
    information μ x y (fun ω => (b ω, a ω)) at hswap
  linarith

omit [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] in
/-- Biased assigned-fiber entropy, a transverse-intersection bound, and the
reverse information comparison force the local alignment deficit. No
uniformity of the actual atom marginal is assumed. -/
theorem alignment_gap_of_entropy_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (atom : Ω → X) (aperture : Ω → Y) (assigned : Ω → A) (isotropic : Ω → B)
    (hatom : Measurable atom) (haperture : Measurable aperture)
    (hassigned : Measurable assigned) (hisotropic : Measurable isotropic)
    {ell gamma e j l h eta g d₁ delta assignedError intersectionError upperError listCost : ℝ}
    (hell : 0 < ell) (hgamma : gamma < 1) (hshape : l ≤ e + h + eta)
    (hfiber : g - ((1 + gamma) * j + (1 - gamma) * l) - d₁ - delta - assignedError ≤
      conditional μ atom assigned / ell)
    (hintersection : conditional μ atom (fun ω => (aperture ω, assigned ω)) / ell ≤
      g - 2 * e + intersectionError)
    (hupper : information μ atom aperture isotropic / ell ≤
      (1 - gamma) * (e - j) + 2 * delta + upperError)
    (hlists : (conditional μ isotropic assigned +
      conditional μ assigned (fun ω => (atom ω, isotropic ω))) / ell ≤ listCost) :
    2 * gamma * (e - j) ≤ d₁ + 3 * delta + assignedError + intersectionError +
      upperError + listCost + (1 - gamma) * (h + eta) := by
  have hchange := div_le_div_of_nonneg_right
    (information_change_conditioning_le μ atom aperture assigned isotropic
      hatom haperture hassigned hisotropic) hell.le
  rw [sub_div] at hchange
  have hi : information μ atom aperture assigned / ell =
      conditional μ atom assigned / ell -
      conditional μ atom (fun ω => (aperture ω, assigned ω)) / ell := by
    rw [information_eq_conditional, sub_div]
  have hweight := mul_le_mul_of_nonneg_left hshape (by linarith : 0 ≤ 1 - gamma)
  nlinarith

end Submission.Lib.BR3PacketCut
