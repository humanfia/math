import Submission.Obl.br3_ren_wang.Supercritical.UniformProfileInformation
import Submission.Obl.br3_ren_wang.Supercritical.GlobalProfileCost
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.SuperlinearPartition

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI

/-- A genuine exactly regular configuration supplies its OWN superlinear
profile partition and hence its full three-branch information cost. The
number of pieces and the input tolerance precede the block length. The
only losses are the displayed profile, window and short-scale losses. -/
theorem uniform_actual_profile_information {γ s ℓ εP εI : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : GlobalRate γ) (hend : EndpointFamily)
    (hℓ : 0 < ℓ) (hεP : 0 < εP) (hεI : 0 < εI) :
    ∃ K : ℕ, 0 < K ∧ ∃ η : ℝ, 0 < η ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      RegularSource ρ η s d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a b : ℕ), a ≤ b → b ≤ n →
      ∃ part : SuperlinearPartition (gridLogProfile N P) a b K 0 εP,
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        ((N : ℝ) * Real.log 2) *
          ((gridLogProfile N P (part.cut u) + gridLogProfile N P (part.cut v)) / 2 -
            gridLogProfile N P a + (s / 2 - γ) * ((part.cut v : ℝ) - part.cut u) +
              ((b : ℝ) - part.cut v) - (εP + εI) * ((b : ℝ) - a)) -
          (K : ℝ) * (1 + εI * Real.log 4) -
          (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
              wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
            ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
          mutualInformation (incLaw P T m) (lineLab P T) (pointLab P T) := by
  classical
  obtain ⟨K, hK, hpart⟩ := exists_superlinear_partition 0 2 εP hεP
  obtain ⟨η, hη, hfamily⟩ := uniform_grid_profile_information K (fun i => min 2 (εP * i))
    hs.le hs1.le (show s / 2 - γ ≤ 1 / 2 by linarith)
    (fun i hi => le_min (by norm_num) (mul_nonneg hεP.le (Nat.cast_nonneg i)))
    (fun i hi => by
      have hr := global_profile_grid_rate_general hγ hs hs1 hbase hend
        (le_min (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hεP.le (Nat.cast_nonneg i)))
        (min_le_left 2 (εP * i))
      simpa only [min_eq_right (min_le_left 2 (εP * i))] using hr)
    hℓ hεP.le hεI
  refine ⟨K, hK, η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale d P m T src hΩ a b hab hbn
  obtain ⟨hp⟩ := exact_profile_of_frozen_regularity hρ hscale src.cfg
    (blockGrid N) (fun _ _ _ => rfl) src.point_regular
  have hmono (i j : ℕ) (hij : i ≤ j) (hjn : j ≤ n) :
      0 ≤ gridLogProfile N P j - gridLogProfile N P i := by
    rw [gridLogProfile_interval hp src.cfg.1 hij hjn]
    apply div_nonneg _ (mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))).le
    exact sum_nonneg (fun v hv => hp.log_branching_nonneg ((mem_Ico.mp hv).2.trans_le hjn))
  have hlip := gridLogProfile_lipschitz hN hp src.cfg.1
  obtain ⟨part⟩ := hpart (gridLogProfile N P) a b hab
    (by intro j haj hjb; simpa only [zero_mul] using hmono a j haj (hjb.trans hbn))
    (by intro i j hai hij hjb; exact (le_abs_self _).trans (hlip i j hij (hjb.trans hbn)))
  obtain ⟨u, v, huv, hvK, hcost⟩ := hchoice ρ hρ hρΔ hρ1 n hscale d P m T src hΩ
    K id part.cut (fun i hi => hi)
    (fun i j hij _ => min_le_min le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hεP.le))
    part.mono (fun i hi => (part.bounds i hi).2.trans hbn)
    (by
      intro i hi j hij hj
      change min 2 (εP * i) * ((j : ℝ) - part.cut i) ≤ _
      exact (mul_le_mul_of_nonneg_right (min_le_right 2 (εP * i))
        (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans (by
          simpa only [zero_add] using part.lower i hi j hij hj))
    (by
      intro i hi
      change gridLogProfile N P (part.cut (i + 1)) - gridLogProfile N P (part.cut i) ≤
        (min 2 (εP * i) + εP) * ((part.cut (i + 1) : ℝ) - part.cut i)
      by_cases hdi : εP * i ≤ 2
      · rw [min_eq_right hdi]
        simpa only [zero_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one] using part.upper i hi
      · rw [min_eq_left (le_of_not_ge hdi)]
        have hmono' := part.mono i (i + 1) (by omega) (by omega)
        exact ((le_abs_self _).trans
          (hlip _ _ hmono' ((part.bounds (i + 1) (by omega)).2.trans hbn))).trans
            (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 + εP)
              (sub_nonneg.mpr (Nat.cast_le.mpr hmono'))))
  refine ⟨part, u, v, huv, hvK, ?_⟩
  simpa only [id_eq, part.first, part.last] using hcost

end Submission.Obl.br3_ren_wang.Supercritical
