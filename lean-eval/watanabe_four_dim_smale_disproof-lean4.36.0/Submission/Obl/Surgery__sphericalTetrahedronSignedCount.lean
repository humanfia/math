import Mathlib
import Submission.Lib.TetrahedronDegree
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.CommonCount
import Submission.Obl.Surgery__localizedTetrahedronTori
import Submission.Obl.Surgery__cutTorusClutchingPeriod
import Submission.Obl.Configuration__poweredAngularComparison

/-! # A nonzero signed count on a spherical clutch -/

open Submission.Lib.TetrahedronTorus
open Submission.Obl.Surgery__sphericalTetrahedronSignedCount

theorem Submission.Surgery.sphericalTetrahedronSignedCount : ∃ p : Submission.Lib.TetrahedronIntegral.SmoothLoop, ∀ G : Submission.Lib.TetrahedronDegree.DirectionMap p, ∃ k : ℤ, k ≠ 0 ∧ Submission.Lib.TetrahedronDegree.HasSignedCount G k := by
  obtain ⟨T, U, hlocal, hlabel⟩ := Submission.Surgery.localizedTetrahedronTori
  have hsum : switchSum (fun a b ↦ period (T a b)) ≠ 0 := by
    rw [hlocal]
    exact mul_ne_zero (by norm_num) hlabel
  have hex : ∃ a b, period (T a b) ≠ 0 := by
    by_contra! h
    exact hsum (by simp [switchSum, h])
  obtain ⟨a, b, hT⟩ := hex
  obtain ⟨n, p, w, hn, hw⟩ := Submission.Surgery.cutTorusClutchingPeriod (T a b)
  refine ⟨p, fun G ↦ (nonzero_signedCount_iff G).2 ?_⟩
  rw [← Submission.Configuration.poweredAngularComparison p G w, hw]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr G.degree_pos.ne'))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hT)
