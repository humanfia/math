import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CoarsePruning
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Parameters

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3TwoSided (Configuration Lower Rate FixedGain)

/-- Upfront degree pruning leaves arbitrarily accurate actual two-sided sources.
The degree error is independent of the near-extremality and population errors. -/
theorem Rate.pruned_source_family {s d t : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hR : Rate s d t) (hG : ¬ FixedGain s d t)
    {eCap : ℝ} (heCap : 0 < eCap) :
    SourceFamilyWith s d t (fun ρ P T => DyadicDegreeCap ρ eCap d t P T) := by
  intro eNear η D heNear hη hD
  obtain ⟨ηR, DR, c, hηR, hDR, hc, hbound⟩ := hR (eCap / 8) (by positivity)
  obtain ⟨u, v, ε, hu, hv, hε, hεsmall, heNear', hη', htotal, hloss, hdegree⟩ :=
    exists_pruning_exponents heCap heNear hη hηR
  obtain ⟨Dloss, hDloss, hinput⟩ := exists_coarse_pruning_loss (s := s) hηR hloss
  obtain ⟨Ddegree, hDdegree, hthreshold⟩ :=
    exists_coarse_degree_threshold (t := t) (d := d) hc
      (show 0 ≤ eCap / 8 by positivity) hdegree
  obtain ⟨Dscale, hDscale, hscale⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := (1 / 2 : ℝ)) (C := 10 / DR) (by norm_num) (by positivity)
  let Dp := min Dloss (min Ddegree Dscale)
  have hDp : 0 < Dp := lt_min hDloss (lt_min hDdegree hDscale)
  apply dyadic_source_of_pruning hs hs2 hd hd2 heNear hε hεsmall heNear' hη'
    hv htotal hDp hG ?_ hD
  intro ρ hρ hρDp hρ1 J hJ hJbound P m T hPm hC hLP hLT a hρa haDelta
  change ρ < min Dloss (min Ddegree Dscale) at hρDp
  obtain ⟨hρDloss, hρrest⟩ := lt_min_iff.mp hρDp
  obtain ⟨hρDdegree, hρDscale⟩ := lt_min_iff.mp hρrest
  have ha : 0 < a := hρ.trans_le hρa
  have ha1 : a ≤ 1 := haDelta.trans (Real.rpow_le_one hρ.le hρ1.le (by norm_num))
  have h5 : 5 * a < DR := by
    have hh := hscale ρ hρ hρDscale
    have hh' := mul_le_mul_of_nonneg_left hh hDR.le
    have hcancel : DR * ((10 / DR) * ρ ^ (1 / 2 : ℝ)) = 10 * ρ ^ (1 / 2 : ℝ) := by
      field_simp
    rw [hcancel, mul_one] at hh'
    linarith
  have hB : ∀ r : ℝ, 0 < r → r < DR → ∀ (Q : Finset Plane) (n : ℕ)
      (U : Plane → Finset Plane), Coarse.Cfg r ηR s d Q n U →
      c * r ^ (-t + eCap / 8) * n ≤ ((Q.biUnion U).card : ℝ) := by
    intro r hr hrD Q n U hQ
    exact hbound r hr hrD Q n U
      ⟨hQ.nonempty, hQ.box, hQ.sep, hQ.frost, hQ.mpos, hQ.fiber⟩
  exact prune_one_scale_at hs hd hd2 hB hc.le hρ hρ1.le hε.le hu.le hρa ha1 h5 hJ
    P m T hPm hC hLP (hinput ρ hρ hρDloss J a hJbound ha haDelta)
    (hthreshold ρ hρ hρDdegree J a (by omega) hJbound hρa)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
