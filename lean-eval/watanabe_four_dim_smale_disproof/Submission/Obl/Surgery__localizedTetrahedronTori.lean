import Mathlib
import Submission.Lib.TetrahedronTorus
import Submission.Obl.Surgery__stationaryMeridianMoment
import Submission.Obl.Surgery__movingMeridianMoment
import Submission.Obl.Surgery__localizedTetrahedronTori.FramedMomentProduct
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization
import Submission.Obl.Surgery__localizedTetrahedronTori.PeriodCriterion

set_option linter.unusedVariables false

open Submission.Lib.FramedTorusCharts Submission.Lib.TetrahedronTorus

theorem Submission.Surgery.localizedTetrahedronTori : ∃ (T : Bool → Bool → Submission.Lib.TetrahedronTorus.CutTorus) (U : Bool → Bool → Submission.Lib.TetrahedronTorus.Regions), Submission.Lib.TetrahedronTorus.switchSum (fun a b ↦ Submission.Lib.TetrahedronTorus.period (T a b)) = 24 * Submission.Lib.TetrahedronTorus.switchSum (fun a b ↦ Submission.Lib.TetrahedronTorus.labelledPeriod (T a b) (U a b)) ∧ Submission.Lib.TetrahedronTorus.switchSum (fun a b ↦ Submission.Lib.TetrahedronTorus.labelledPeriod (T a b) (U a b)) ≠ 0 := by
  obtain ⟨S, hs⟩ := Submission.Surgery.stationaryMeridianMoment
  obtain ⟨M, hm⟩ := Submission.Surgery.movingMeridianMoment
  obtain ⟨C, F, G, n, hn, h⟩ := Submission.Obl.Surgery__localizedTetrahedronTori.framedTorusMomentProduct S M
  have hs' (i : Fin 2) : 0 < |S.moment (F i)| := abs_pos.mpr (hs _)
  have hm' (i : Fin 2) : 0 < |M.moment (G i)| := abs_pos.mpr (hm _)
  have hsum : 0 < |switchSum (fun a b ↦ (C a b).period)| := by
    rw [h]
    have hdeg : 0 < (24 : ℝ) * n := mul_pos (by norm_num) (by exact_mod_cast hn)
    exact mul_pos (mul_pos (mul_pos (mul_pos hdeg (hs' 0)) (hs' 1)) (hm' 0)) (hm' 1)
  have hex : ∃ a b, (C a b).period ≠ 0 := by
    by_contra! hz
    simp [switchSum, hz] at hsum
  obtain ⟨a, b, hab⟩ := hex
  obtain ⟨T, hT⟩ := Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.normalizeFramedTorusPeriod (C a b)
  exact Submission.Obl.Surgery__localizedTetrahedronTori.full_period_criterion.mpr
    ⟨T, hT.trans_ne hab⟩
