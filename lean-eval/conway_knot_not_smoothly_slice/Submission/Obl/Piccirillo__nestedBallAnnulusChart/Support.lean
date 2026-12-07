import Submission.Lib.ChartMotion.Radial
import ChallengeDeps

noncomputable section

namespace Submission.Obl.Piccirillo__nestedBallAnnulusChart

open LeanEval.KnotTheory Set Metric Filter
open Submission.Lib.ChartMotion

/-- Fit a compact support inside the prescribed outer ball. A strictly increasing
change of radius fixes the core and takes the outer sphere past the support. -/
theorem fit_support {m R : ℝ} (hm : 0 < m) (hmR : m < R) (F : R3 ≃ₜ R3)
    {L : Set R3} (hL : IsCompact L) (hfix : EqOn F id Lᶜ) :
    ∃ G : R3 ≃ₜ R3, (∀ x, R ≤ ‖x‖ → G x = x) ∧
      ∀ x, ‖x‖ ≤ m → ‖F x‖ ≤ m → G x = F x := by
  obtain ⟨T, hT, hLT⟩ := hL.isBounded.subset_ball_lt R (0 : R3)
  let k := (T-m)/(R-m)
  have hk : 1 < k := (one_lt_div (sub_pos.mpr hmR)).mpr (by linarith)
  let f (s : ℝ) := max s (m + k*(s-m))
  have hcore {s : ℝ} (hs : s ≤ m) : f s = s := by
    apply max_eq_left
    nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hs)]
  have hmono : StrictMono f := fun x y h => max_lt_max h
    (add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h m) (zero_lt_one.trans hk)) m)
  have hc : Continuous f := by unfold f; fun_prop
  have htop : Tendsto f atTop atTop := tendsto_atTop_mono (fun s => le_max_left s _) tendsto_id
  have hbot : f =ᶠ[atBot] id := (eventually_le_atBot m).mono fun _ hs => hcore hs
  let p := hmono.orderIsoOfSurjective f (hc.surjective htop (tendsto_id.congr' hbot.symm))
  have hzero : p 0 = 0 := hcore hm.le
  let E : R3 ≃ₜ R3 := radialHomeomorph p hzero
  have hEcore {x : R3} (hx : ‖x‖ ≤ m) : E x = x := radialHomeomorph_of_fixed p hzero (hcore hx)
  refine ⟨(E.trans F).trans E.symm, ?_, ?_⟩
  · intro x hx
    have hTk : k * (R-m) = T-m := div_mul_cancel₀ _ (sub_pos.mpr hmR).ne'
    have hn : T ≤ ‖E x‖ := by
      rw [show ‖E x‖ = f ‖x‖ from norm_radialHomeomorph p hzero x]
      calc
        T = m + k*(R-m) := by rw [hTk]; ring
        _ ≤ m + k*(‖x‖-m) := by gcongr
        _ ≤ _ := le_max_right ..
    have hout : E x ∉ L := fun h => hn.not_gt (mem_ball_zero_iff.mp (hLT h))
    change E.symm (F (E x)) = x
    rw [hfix hout]
    exact E.symm_apply_apply _
  · intro x hx hFx
    change E.symm (F (E x)) = F x
    rw [hEcore hx, E.symm_apply_eq]
    exact (hEcore hFx).symm

end Submission.Obl.Piccirillo__nestedBallAnnulusChart
