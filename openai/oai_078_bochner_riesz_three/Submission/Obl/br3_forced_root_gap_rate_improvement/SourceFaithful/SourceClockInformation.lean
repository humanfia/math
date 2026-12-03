-- Adapted from this LOT tree, obligation o139, session x0595, commit 202bae3c56812acc4e3661f1de6ebd09fd2907b4
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SourceClockInformation.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Lib.BR3RootAlignment.ReverseInformation
import Submission.Lib.BR3PacketAssembly.ResampledInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- The source line cell may depend on both the particle and its actual
time. Include that time in the source before applying the reverse
resampling inequality, then drop it by data processing. The faithful new
label already specifies the time, so its entropy cost cancels exactly.
All quantities use the full original or resampled law. -/
theorem source_clock_information_comparison
    {Ω T D C M G : Type*} [Fintype Ω] [Fintype T] [Fintype D]
    [Fintype C] [Fintype M] [Fintype G]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (atom : Ω → T) (oldD : Ω → D) (clock : Ω → C) (cell : Ω → M) (coarse : Ω → G)
    (f : T × C → M) (hfactor : ∀ ω, cell ω = f (atom ω, clock ω)) (newClock : G → C)
    (hclock : ∀ z : Ω × G,
      0 < Submission.Lib.BR3PacketAssembly.resampledTable p cell coarse z → clock z.1 = newClock z.2) :
    conditional (tableMeasure p) atom oldD ≤
      conditional (tableMeasure (Submission.Lib.BR3PacketAssembly.resampledTable p cell coarse))
          (fun z => atom z.1) Prod.snd + conditional (tableMeasure p) coarse oldD -
        information (tableMeasure p) atom oldD cell := by
  classical
  let μ := tableMeasure p
  let q := Submission.Lib.BR3PacketAssembly.resampledTable p cell coarse
  let ν := tableMeasure q
  let pair (ω : Ω) := (atom ω, clock ω)
  haveI : IsProbabilityMeasure μ := tableMeasure_probability p hp hsum
  have hq : ∀ z, 0 ≤ q z := Submission.Lib.BR3PacketAssembly.resampledTable_nonneg p hp cell coarse
  have hreverse := Submission.Lib.BR3RootAlignment.Cut.information_le_resampled_entropy
    p hp hsum pair oldD f coarse
  have hcell : (fun ω => f (pair ω)) = cell := funext (fun ω => (hfactor ω).symm)
  rw [hcell] at hreverse
  have hDPI := Submission.Lib.BR3PacketAssembly.information_comp_left_le μ
    (X := pair) (Y := oldD) (Z := cell)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Prod.fst
  change information μ atom oldD cell ≤ information μ pair oldD cell at hDPI
  have hconditional : conditional μ atom oldD ≤ conditional μ pair oldD := by
    have hh := entropy_comp_le μ
      (Measurable.of_discrete : Measurable (fun ω => (pair ω, oldD ω)))
      (fun x : (T × C) × D => (x.1.1, x.2))
    change entropy μ (fun ω => (atom ω, oldD ω)) ≤ entropy μ (fun ω => (pair ω, oldD ω)) at hh
    unfold conditional
    linarith
  have hclockAE : (fun z : Ω × G => clock z.1) =ᵐ[ν] (fun z => newClock z.2) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive q hq] with z hz
    exact hclock z hz
  have hpairAE : (fun z : Ω × G => ((atom z.1, clock z.1), z.2)) =ᵐ[ν]
      (fun z => ((atom z.1, newClock z.2), z.2)) := by
    filter_upwards [hclockAE] with z hz
    rw [hz]
  have hrecode : entropy ν (fun z : Ω × G => ((atom z.1, newClock z.2), z.2)) =
      entropy ν (fun z => (atom z.1, z.2)) := by
    have hh := entropy_comp_injective ν
      (Measurable.of_discrete : Measurable (fun z : Ω × G => (atom z.1, z.2)))
      (fun x : T × G => ((x.1, newClock x.2), x.2)) (by
        intro x y hh
        exact Prod.ext (congrArg (fun u : (T × C) × G => u.1.1) hh)
          (congrArg (fun u : (T × C) × G => u.2) hh))
    simpa only [Function.comp_def] using hh
  have hpairConditional : conditional ν (fun z => pair z.1) Prod.snd =
      conditional ν (fun z => atom z.1) Prod.snd := by
    dsimp only [pair]
    unfold conditional
    rw [entropy_congr_ae ν hpairAE, hrecode]
  change information μ pair oldD cell ≤ conditional ν (fun z => pair z.1) Prod.snd +
    conditional μ coarse oldD - conditional μ pair oldD at hreverse
  rw [hpairConditional] at hreverse
  change conditional μ atom oldD ≤ conditional ν (fun z => atom z.1) Prod.snd +
    conditional μ coarse oldD - information μ atom oldD cell
  linarith

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
