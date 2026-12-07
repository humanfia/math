import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ClockRecoding

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.LineTransportData

/-- Restrict line data along an actual map of the old sample carrier. -/
def comp {S : PacketSystem} {Ω Ω' : Type}
    (data : LineTransportData S Ω) (f : Ω' → Ω) : LineTransportData S Ω' where
  nCell := data.nCell
  nAperture := data.nAperture
  cellDecode := data.cellDecode
  cell := fun z => data.cell (f z)
  decode := data.decode
  coarse := fun z => data.coarse (f z)
  clock := data.clock

/-- The restricted faithful clock still decodes to its literal physical
box. This gives its exact finite-menu conditional entropy. -/
theorem comp_clock_conditional_eq_menu
    {S : PacketSystem} {Ω Ω' X : Type} [Fintype Ω'] [Fintype X]
    [MeasurableSpace Ω'] [MeasurableSingletonClass Ω']
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (data : LineTransportData S Ω) (f : Ω' → Ω) (p : Ω' → ℝ)
    (site : Ω → Fin S.m) (x : Ω' → X)
    (menu : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1) :
    Submission.Lib.BR3PacketFinite.Information.conditional
        (Submission.Lib.BR3PacketFinite.Information.tableMeasure p)
        (fun z => data.oldClock (f z)) x =
      Submission.Lib.BR3PacketFinite.Information.conditional
        (Submission.Lib.BR3PacketFinite.Information.tableMeasure p)
        (fun z => menu.index (site (f z))) x :=
  (data.comp f).oldClock_conditional_eq_menu p (fun z => site (f z)) x menu
    (fun z => hYtime (f z)) hclock

end Submission.Obl.br3_forced_root_gap_rate_improvement.PacketSystem.LineTransportData
