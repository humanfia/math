/-
Adapted from: here:o044

Finite packet-cut helpers developed by x0156 and x0225.
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/ApertureReplacement.lean,
o044 branch x0225 at 46e5a24 (with the inherited x0156 helpers).
-/

import Submission.Lib.BR3PacketFinite.InformationRepayment

/-!
The lower and upper information comparisons in Section 11's normal
prediction. Comparing apertures keeps the observation and its mass fixed,
so only conditional observation entropy and aperture weight remain. All
list ambiguities and all replacement errors are displayed on the same law.
-/

namespace Submission.Lib.BR3PacketCut

open MeasureTheory

variable {Ω O D P B S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace D]
  [MeasurableSpace P] [MeasurableSpace B] [MeasurableSpace S]
  [Fintype O] [Fintype D] [Fintype P] [Fintype B] [Fintype S]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D]
  [MeasurableSingletonClass P] [MeasurableSingletonClass B] [MeasurableSingletonClass S]

open Submission.Lib.BR3PacketFinite.Information

/-- Replacing an aperture by a heavier isotropic one forces coarse entropy.
The observation data missing from the coarse cell are charged explicitly. -/
theorem coarse_entropy_of_aperture_replacement
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {obs : Ω → O} {aperture : Ω → D} {coarse : Ω → P} {big : Ω → S}
    (ho : Measurable obs) (hd : Measurable aperture)
    (hp : Measurable coarse) (hb : Measurable big)
    {gain error : ℝ}
    (hreplacement : conditional μ obs big - conditional μ obs aperture + gain ≤ 2 * error) :
    gain - 2 * error - conditional μ obs coarse ≤ conditional μ coarse aperture := by
  have hnonneg := conditional_nonneg μ ho hb
  have hcompare := conditional_comparison μ ho hd hp
  linarith

/-- Replacing an aperture by the smaller isotropic aperture bounds the
information it can carry about the coarse cell. The three extra terms are
precisely the lists needed to compare the two coarse descriptions. -/
theorem coarse_information_of_aperture_replacement
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {obs : Ω → O} {aperture : Ω → D} {coarse : Ω → P}
    {base : Ω → B} {small : Ω → S}
    (ho : Measurable obs) (hd : Measurable aperture) (hp : Measurable coarse)
    (hb : Measurable base) (hs : Measurable small)
    {loss error : ℝ}
    (hreplacement : conditional μ obs small - conditional μ obs aperture - loss ≤ 2 * error) :
    information μ coarse aperture base ≤ loss + 2 * error +
      conditional μ small base + conditional μ base aperture +
      conditional μ coarse (fun ω => (obs ω, base ω)) := by
  have hcompare := information_comparison μ hd hp ho hb
  rw [information_symm μ hd hp hb, information_symm μ hd ho hb] at hcompare
  have hsmall := conditional_comparison μ ho hb hs
  have hsym := information_symm μ ho hb hd
  simp only [information_eq_conditional] at hsym
  have hnonneg := conditional_nonneg μ hb (ho.prodMk hd)
  have hswap := conditional_comp_injective μ ho (hd.prodMk hb) Prod.swap
    Prod.swap_injective
  change conditional μ obs (fun ω => (base ω, aperture ω)) =
    conditional μ obs (fun ω => (aperture ω, base ω)) at hswap
  have hi : information μ obs aperture base = conditional μ obs base -
      conditional μ obs (fun ω => (aperture ω, base ω)) := information_eq_conditional μ
  linarith

end Submission.Lib.BR3PacketCut
