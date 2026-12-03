import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CoreBridge
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.CollisionBudgets
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.RetainedSizes
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Assembly

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3TwoSided (Configuration Lower Rate)

/-- A rate at a slightly raised angular exponent forces collision on one
of the complementary dyadic splits of every sufficiently accurate source. -/
theorem Rate.dyadicCollisionGain_of_raised {s s' d t t' ζ : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hss' : s < s') (hs'1 : s' ≤ 1)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hgap : t < t') (hζ : s' < s + ζ)
    (hR : Rate s d t) (hR' : Rate s' d t') : DyadicCollisionGain s d t ζ := by
  classical
  obtain ⟨ηz, ρz, cz, hηz, hρz, hcz, hBz⟩ := hR ((t' - t) / 16) (by linarith)
  obtain ⟨ηa, ρa, ca, hηa, hρa, hca, hBa⟩ := hR' ((t' - t) / 16) (by linarith)
  obtain ⟨ε, Dcore, hε, hDcore, hcore⟩ := exists_low_collision_gain
    hs hs1 hss'.le hs'1 hd hd2 hgap hηz hηa hρz hρa hcz hca
    (fun r hr hrc P m T hC => hBz r hr hrc P m T
      ⟨hC.nonempty, hC.box, hC.sep, hC.frost, hC.mpos, hC.fiber⟩)
    (fun r hr hrc P m T hC => hBa r hr hrc P m T
      ⟨hC.nonempty, hC.box, hC.sep, hC.frost, hC.mpos, hC.fiber⟩)
  obtain ⟨β, η, Dcap, hβ, hβhalf, hη, hηε, hηs, hηquarter, hDcap, _, hcap⟩ :=
    exists_collision_cap_parameters hs hss' hε
  obtain ⟨Daux, hDaux, _, haux⟩ :=
    exists_spread_auxiliary_scales hs hε hηs hηε hDcore
  obtain ⟨Dtail, hDtail, htail⟩ :=
    exists_collision_tail (q := s + ζ - s') (by linarith) hβ
  obtain ⟨Dpoly, hDpoly, _, hpoly⟩ := exists_dyadic_pruning_cutoff (v := ε / 2) (by positivity)
  let D := min (1 / 100) (min Dcap (min Daux (min Dtail Dpoly)))
  have hD : 0 < D := lt_min (by norm_num) (lt_min hDcap (lt_min hDaux (lt_min hDtail hDpoly)))
  let e₀ := (t' - t) / 8
  refine ⟨β, e₀, η, D, hβ, hβhalf, by dsimp [e₀]; linarith, hη, hD, ?_⟩
  intro ρ hρ hρD hρ1 P m T hC hLP hLT hbad
  have hρsmall : ρ < 1 / 100 := hρD.trans_le (min_le_left _ _)
  have hρcap : ρ < Dcap := hρD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρaux : ρ < Daux := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρtail : ρ < Dtail := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρpoly : ρ < Dpoly := hρD.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let Δ := ρ ^ (1 / 2 : ℝ)
  let R₀ := ρ ^ β / 4
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hρ _
  have hΔρ : Δ * Δ = ρ := by
    dsimp only [Δ]
    rw [← Real.rpow_add hρ]
    norm_num
  have hΔcore : Δ < Dcore := (haux ρ hρ hρaux).2.2.2.1
  obtain ⟨hρR₀, _, hKcap⟩ := hcap ρ hρ hρcap
  obtain ⟨J, hJtop, hJcover⟩ := exists_collision_mesh hρ hρ1 hβhalf
  obtain ⟨L, hL, hLbig, hLcost, _⟩ := hpoly ρ hρ hρpoly
  have hsize : P.card * m < 2 ^ L := by
    have hcount := incidence_card_lt_power hρ hρsmall (by linarith : s ≤ 2) hd2
      (by linarith : η ≤ 1 / 2) hC hLP hLT
    have hh := hcount.trans_le hLbig
    exact_mod_cast hh
  have hLH : (L : ℝ) ≤ Δ ^ (-ε) := by
    apply hLcost.trans
    apply le_of_eq
    dsimp only [Δ]
    rw [← Real.rpow_mul hρ.le]
    congr 1
    ring
  have hKH : max (2 * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) ≤ Δ ^ (-ε) := by
    have hh : 0 ≤ max (2 * (4 : ℝ) ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) :=
      le_max_of_le_left (by positivity)
    dsimp only [R₀, Δ] at *
    linarith
  by_contra hcollision
  have hW (j : ℕ) (hj : (2 : ℝ) ^ j * Δ ≤ ρ ^ β) :
      spatialCollision ((2 : ℝ) ^ j * Δ) (Δ / 2 ^ j) P m T <
        ((2 : ℝ) ^ j * Δ) ^ (s + ζ) := by
    exact lt_of_not_ge (fun hw => hcollision ⟨j, hj, hw⟩)
  have hbudget : (∑ j ∈ Finset.range (J + 1),
      Gain.conditionalCollision P m T (Gain.slopeLabel (2 ^ j * Δ))
        (Gain.spatialLabel (Δ / 2 ^ j)) / (1 * (2 ^ j * Δ) ^ s')) ≤ 1 / 16 := by
    apply le_trans (Finset.sum_le_sum (fun j hj => ?_)) (htail ρ hρ hρtail J hJtop)
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjtop : (2 : ℝ) ^ j * Δ ≤ ρ ^ β := by
      apply le_trans _ hJtop
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjJ) hΔ.le
    have hh : 0 < (2 : ℝ) ^ j * Δ := by positivity
    calc
      _ = spatialCollision ((2 : ℝ) ^ j * Δ) (Δ / 2 ^ j) P m T /
          ((2 : ℝ) ^ j * Δ) ^ s' := by rw [one_mul]; rfl
      _ ≤ (((2 : ℝ) ^ j * Δ) ^ (s + ζ)) / ((2 : ℝ) ^ j * Δ) ^ s' :=
        div_le_div_of_nonneg_right (hW j hjtop).le (Real.rpow_nonneg hh.le _)
      _ = ((2 : ℝ) ^ j * Δ) ^ (s + ζ - s') := (Real.rpow_sub hh _ _).symm
  have hfixed := hcore ρ η Δ R₀ hρ hΔ hΔρ hΔcore hη.le (by linarith)
    (by dsimp only [R₀]; positivity) hρR₀ P m T hC hLP hLT J L hJcover
    (by omega) hsize hLH hKH hbudget
  have hpow : ρ ^ (-(t + e₀)) ≤ ρ ^ (-(t + (t' - t) / 4)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
    dsimp only [e₀]
    linarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg m)).trans hfixed)) hbad

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
