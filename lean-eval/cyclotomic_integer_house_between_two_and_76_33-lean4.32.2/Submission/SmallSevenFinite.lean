import Submission.PeriodEnergy

namespace Submission.SmallSevenFinite

open scoped ZMod

lemma skew_three_additiveEnergy_cases
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S) :
    PeriodEnergy.additiveEnergy S = 15 ∨
      PeriodEnergy.additiveEnergy S = 19 := by
  unfold PeriodEnergy.additiveEnergy PeriodEnergy.differenceCount
    PeriodEnergy.dilate at *
  set_option maxRecDepth 10000 in
    decide +revert

lemma skew_three_energy_fifteen_dilate_residues
    (S : Finset (ZMod 7)) (hcard : S.card = 3)
    (hzero : (0 : ZMod 7) ∉ S)
    (hskew : PeriodEnergy.dilate (-1) S =
      Finset.univ \ insert 0 S)
    (henergy : PeriodEnergy.additiveEnergy S = 15) :
    ∃ q : ZMod 7, q ≠ 0 ∧
      S = PeriodEnergy.dilate q {1, 2, 4} := by
  unfold PeriodEnergy.additiveEnergy PeriodEnergy.differenceCount at henergy
  unfold PeriodEnergy.dilate at *
  set_option maxRecDepth 10000 in
    decide +revert

end Submission.SmallSevenFinite
