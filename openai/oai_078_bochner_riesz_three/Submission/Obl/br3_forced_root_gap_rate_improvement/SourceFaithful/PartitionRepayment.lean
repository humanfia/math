-- Adapted from this LOT tree, obligation o139, session x0595, commit eaa76ba6eb0877a1a45319832621619f301a7200
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PartitionRepayment.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.PartitionInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

open scoped Classical

/-- Local before-credit bounds average on the full current localizer law.
The incoming information is conditioned on the assembled cell and localizer,
so the incoming credit can subsequently be used on this single full law. -/
theorem line_repayment_of_partition
    {Ω J T D C F : Type*} [Fintype Ω] [Fintype J] [Fintype T]
    [Fintype D] [Fintype C] [Fintype F]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) (hπ : ∀ j, 0 ≤ π j)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqsum : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (atom : Ω → T) (oldD : Ω → D) (clock : Ω → C) (cell : Ω → F)
    (w g : J → ℝ) (ell κ : ℝ)
    (hlocal : ∀ j, 0 < π j → w j +
      (conditional (tableMeasure (q j)) atom oldD +
        2 * conditional (tableMeasure (q j)) clock atom +
        information (tableMeasure (q j)) atom oldD cell) / ell ≤ g j + κ) :
    (∑ ω, p ω * w (tag ω)) +
      (conditional (tableMeasure p) atom (fun ω => (tag ω, oldD ω)) +
        2 * conditional (tableMeasure p) clock (fun ω => (tag ω, atom ω)) +
        information (tableMeasure p) atom oldD (fun ω => (tag ω, cell ω))) / ell ≤
      (∑ ω, p ω * g (tag ω)) + κ := by
  have hmass := Submission.Lib.BR3ApertureCoherence.partition_fiberMass
    p tag π q hqsum hjoint
  have hπsum : ∑ j, π j = 1 := by
    have hh := fiber_sum_mul p tag (fun _ => (1 : ℝ))
    simpa only [hmass, mul_one, hsum] using hh
  have hw := fiber_sum_mul p tag w
  have hg := fiber_sum_mul p tag g
  simp only [hmass] at hw hg
  rw [← hw, ← hg,
    Submission.Lib.BR3ApertureCoherence.conditional_partition_average
      p tag π q hp hsum hq hqsum hjoint atom oldD,
    Submission.Lib.BR3ApertureCoherence.conditional_partition_average
      p tag π q hp hsum hq hqsum hjoint clock atom,
    information_partition_conditional_average p tag π q hp hsum hq hqsum hjoint atom oldD cell]
  have hleft : (∑ j, π j * w j) +
      ((∑ j, π j * conditional (tableMeasure (q j)) atom oldD) +
        2 * (∑ j, π j * conditional (tableMeasure (q j)) clock atom) +
        (∑ j, π j * information (tableMeasure (q j)) atom oldD cell)) / ell =
      ∑ j, π j * (w j +
        (conditional (tableMeasure (q j)) atom oldD +
          2 * conditional (tableMeasure (q j)) clock atom +
          information (tableMeasure (q j)) atom oldD cell) / ell) := by
    have he (j : J) : π j * (w j +
        (conditional (tableMeasure (q j)) atom oldD +
          2 * conditional (tableMeasure (q j)) clock atom +
          information (tableMeasure (q j)) atom oldD cell) / ell) =
        π j * w j + (π j * conditional (tableMeasure (q j)) atom oldD) / ell +
          2 * (π j * conditional (tableMeasure (q j)) clock atom) / ell +
          (π j * information (tableMeasure (q j)) atom oldD cell) / ell := by ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  have hright : (∑ j, π j * g j) + κ = ∑ j, π j * (g j + κ) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπsum, one_mul]
  rw [hleft, hright]
  apply Finset.sum_le_sum
  intro j _
  rcases (hπ j).eq_or_lt with hj | hj
  · simp only [← hj, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hlocal j hj) hj.le

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
