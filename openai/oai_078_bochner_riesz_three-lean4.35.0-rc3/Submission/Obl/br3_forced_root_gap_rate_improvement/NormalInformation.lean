import Submission.Lib.BR3PacketCut.ConditionalCopies
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- The information contradiction for the actual two-copy normal test.
All reconstruction and intersection costs are evaluated on the same law. -/
theorem normal_copy_entropy_gap
    {Ω P D E B : Type*} [MeasurableSpace Ω]
    [Fintype P] [Fintype D] [Fintype E] [Fintype B]
    [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace B]
    [MeasurableSingletonClass P] [MeasurableSingletonClass D]
    [MeasurableSingletonClass E] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (coarse : Ω → P) (left : Ω → D) (right : Ω → E) (base : Ω → B)
    (hc : Measurable coarse) (hl : Measurable left) (hr : Measurable right)
    (hb : Measurable base) {lower upper intersection list dependence : ℝ}
    (hlower : lower ≤ conditional μ coarse left)
    (hupper : information μ coarse right base ≤ upper)
    (hintersection : conditional μ coarse (fun ω => (right ω, left ω)) ≤ intersection)
    (hlist : conditional μ base left ≤ list)
    (hdepend : information μ coarse right (fun ω => (left ω, base ω)) -
      information μ coarse right base ≤ dependence) :
    lower ≤ upper + intersection + list + dependence := by
  have htri := conditional_triangle μ (X := coarse) (P := base) (Z := left) hc hb hl
  have hswap := conditional_comp_injective μ hc (hl.prodMk hb) Prod.swap Prod.swap_injective
  change conditional μ coarse (fun ω => (base ω, left ω)) =
    conditional μ coarse (fun ω => (left ω, base ω)) at hswap
  rw [hswap] at htri
  have hcond := conditional_monotone μ hc hb (hr.prodMk hl)
  have hassoc := conditional_comp_injective μ hc (hr.prodMk (hl.prodMk hb))
    (fun z : E × D × B => (z.2.2, z.1, z.2.1)) (by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
  change conditional μ coarse (fun ω => (base ω, right ω, left ω)) =
    conditional μ coarse (fun ω => (right ω, left ω, base ω)) at hassoc
  rw [hassoc] at hcond
  rw [information_eq_conditional] at hdepend
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
