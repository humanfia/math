import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Lib.TetrahedronTorus
import Submission.Obl.Surgery__cutTorusClutchingPeriod.DiskAssembly
import Submission.Obl.Surgery__cutTorusClutchingPeriod.NormalizationIntegral

/-! Capping the cutting circle after a finite cover and basing the resulting clutch. -/

open Submission.Obl.Surgery__cutTorusClutchingPeriod

theorem Submission.Surgery.cutTorusClutchingPeriod : ∀ T : Submission.Lib.TetrahedronTorus.CutTorus, ∃ (n : ℕ) (p : Submission.Lib.TetrahedronIntegral.SmoothLoop) (w : Submission.Lib.TetrahedronIntegral.Propagator p), 0 < n ∧ Submission.Lib.TetrahedronIntegral.Propagator.integral w = (n : ℝ) * Submission.Lib.TetrahedronTorus.period T := by
  intro T
  obtain ⟨n,hn,⟨H⟩⟩ := exists_coverFilling T
  let D := DiskAssembly.cylinder H
  let U := Spoke.chartForm D
  refine ⟨n,Spoke.loop D,U.normalized,hn,?_⟩
  exact (U.integral_normalized (DiskAssembly.supported H)).trans
    ((DiskAssembly.square_period H).trans (TimeCover.period_cover T hn))
