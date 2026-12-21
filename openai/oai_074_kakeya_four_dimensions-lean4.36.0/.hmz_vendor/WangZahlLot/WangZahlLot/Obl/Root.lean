import WangZahlLot.ChallengeDeps
import WangZahlLot.Helpers
import WangZahlLot.Seed.Kakeya
import WangZahlLot.Obl.Root.Geometry
import WangZahlLot.Obl.wz_tube_estimate
import WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate

open LeanEval.Analysis.WangZahlKakeya
open MeasureTheory

namespace WangZahlLot

theorem wang_zahl_kakeya_dimH {K : Set Space} (hK : IsKakeya K) :
    dimH K = 3 := by
  exact le_antisymm (Seed.Kakeya.dimH_le_three K)
    (kakeya_three_le_dimH_of_tube_estimate wz_tube_estimate K hK)

end WangZahlLot
