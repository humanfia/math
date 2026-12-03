import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PacketCoherence
import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeRefinement
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere
import Submission.Lib.BR3PacketScore.ListBound

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketAssembly

namespace ExtendedLaw

/-- The literal dyadic clock costs only the current duration, on any
full sample law and conditional on any additional finite label. -/
theorem clock_entropy_le
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) (ht : 0 ≤ S.t)
    {k : ℕ} {D : Fin k → Aperture} {Ω C T : Type*}
    [Fintype Ω] [Fintype C] [Fintype T]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : ExtendedLaw S D Ω) (clock : Ω → C) (atom : Ω → T)
    (index : C → ℤ) (hinj : Function.Injective index)
    (hclock : ∀ ω, 0 < p.probability ω → index (clock ω) = S.box (S.c (p.site ω))) :
    conditional (tableMeasure p.probability) clock atom ≤ S.t * S.ℓ + Real.log 2 := by
  letI : IsProbabilityMeasure (tableMeasure p.probability) :=
    tableMeasure_probability _ p.nonneg p.total
  have hpositive := Information.tableMeasure_ae_positive p.probability p.nonneg
  letI : Nonempty C := by
    obtain ⟨ω, _⟩ := hpositive.exists
    exact ⟨clock ω⟩
  let list : Finset C := Finset.univ.filter fun c =>
    0 ≤ index c ∧ index c < (2 : ℤ) ^ S.nt
  have hmem : ∀ᵐ ω ∂tableMeasure p.probability, clock ω ∈ list := by
    filter_upwards [hpositive] with ω hω
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hclock ω hω]
    exact (TimeBoxes.box_bounds S.nt
      (PacketSystem.inClass_siteWindow hS (p.site ω)).1).imp_right fun h => h.1
  have hcard : list.card ≤ 2 ^ S.nt := by
    have hsub : list.image index ⊆ Finset.Ico (0 : ℤ) ((2 : ℤ) ^ S.nt) := by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hc').2
    calc
      list.card = (list.image index).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Ico (0 : ℤ) ((2 : ℤ) ^ S.nt)).card := Finset.card_le_card hsub
      _ = 2 ^ S.nt := by
        rw [Int.card_Ico, sub_zero]
        have hcast : (2 : ℤ) ^ S.nt = ((2 ^ S.nt : ℕ) : ℤ) := by norm_cast
        rw [hcast, Int.toNat_natCast]
  have hbound := conditional_le_log_of_ae_lists (tableMeasure p.probability)
    clock atom (fun _ => list) (N := 2 ^ S.nt) (by positivity) hmem (fun _ => hcard)
  have htime := TimeBoxes.log_box_count_bound hS.1 hS.2.1.le ht
  have hcast : ((2 ^ S.nt : ℕ) : ℝ) = (2 : ℝ) ^ S.nt := by norm_cast
  rw [hcast] at hbound
  exact hbound.trans htime

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
