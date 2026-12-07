import Submission.Lib.FramedWeitzenbock.SpinReaction
import Submission.Lib.MovingDirac

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily
namespace ChartMoment

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.MovingDirac
open Submission.Lib.FramedWeitzenbock
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Metric Filter
open scoped Topology ContDiff

noncomputable section

private def momentEnd (j : Fin 3) : SpinEnd := (-Complex.I) • cliffL j

private theorem moment_as_pair (j : Fin 3) (s : Spinor) :
    moment j s = spinPair (momentEnd j s) s := by simp only [momentEnd,moment,spinPair_value,smul_apply,cliffL_apply]

private theorem norm_momentEnd (j : Fin 3) (v : Spinor) : ‖momentEnd j v‖ = ‖v‖ := by
  fin_cases j <;> simp [momentEnd,cliff,Prod.norm_def,max_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem moment_deriv (j : Fin 3) {ψ : V → Spinor} {p : V} (hψ : DifferentiableAt ℝ ψ p)
    (v : V) :
    fderiv ℝ (fun y ↦ moment j (ψ y)) p v =
      spinPair (momentEnd j (fderiv ℝ ψ p v)) (ψ p) +
        spinPair (momentEnd j (ψ p)) (fderiv ℝ ψ p v) := by
  let T := (momentEnd j).restrictScalars ℝ
  have he := (spinPair.isBoundedBilinearMap.hasFDerivAt (T (ψ p),ψ p)).comp p
    ((T.hasFDerivAt.comp p hψ.hasFDerivAt).prodMk hψ.hasFDerivAt)
  have h := DFunLike.congr_fun he.fderiv v
  change fderiv ℝ (fun y ↦ spinPair (momentEnd j (ψ y)) (ψ y)) p v = _ at h
  simp_rw [moment_as_pair]
  exact h.trans (add_comm _ _)

private theorem moment_deriv_cov (A : V →L[ℝ] ℝ) (j : Fin 3) {ψ : V → Spinor} {p : V}
    (hs : DifferentiableAt ℝ ψ p) (v : V) :
    |fderiv ℝ (fun y ↦ moment j (ψ y)) p v| ≤ 4*‖ψ p‖*‖spinD A ψ p v‖ := by
  let t := spinD A ψ p v
  have he : fderiv ℝ (fun y ↦ moment j (ψ y)) p v =
      spinPair (momentEnd j t) (ψ p) + spinPair (momentEnd j (ψ p)) t := by
    rw [moment_deriv j hs]
    dsimp only [t]
    rw [spinD_apply]
    change _ = spinPair (momentEnd j (fderiv ℝ ψ p v + imagCoeff (A v) • ψ p)) (ψ p) +
      spinPair (momentEnd j (ψ p)) (fderiv ℝ ψ p v + imagCoeff (A v) • ψ p)
    simp only [map_add,map_smul,add_apply]
    linarith only [spinPair_imag_skew (A v) (momentEnd j (ψ p)) (ψ p)]
  rw [he]
  calc
    _ ≤ |spinPair (momentEnd j t) (ψ p)| + |spinPair (momentEnd j (ψ p)) t| := abs_add_le ..
    _ ≤ 2*‖momentEnd j t‖*‖ψ p‖+2*‖momentEnd j (ψ p)‖*‖t‖ :=
      add_le_add (spinPair_bound ..) (spinPair_bound ..)
    _ = _ := by rw [norm_momentEnd,norm_momentEnd]; dsimp only [t]; ring

private theorem fromContact_norm_le (z s : Spinor) : ‖fromContact z s‖ ≤ 2*‖z‖*‖s‖ := by
  have hp (a b : ℂ) (ha : ‖a‖ ≤ ‖z‖) (hb : ‖b‖ ≤ ‖s‖) : ‖a*b‖ ≤ ‖z‖*‖s‖ := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)
  have h₁ := hp z.1 s.1 (norm_fst_le _) (norm_fst_le _)
  have h₂ := hp (star z.2) s.2 (by simpa using norm_snd_le z) (norm_snd_le _)
  have h₃ := hp z.2 s.1 (norm_snd_le _) (norm_fst_le _)
  have h₄ := hp (star z.1) s.2 (by simpa using norm_fst_le z) (norm_snd_le _)
  change max ‖z.1*s.1-star z.2*s.2‖ ‖z.2*s.1+star z.1*s.2‖ ≤ _
  exact max_le ((norm_sub_le ..).trans (by linarith only [h₁,h₂]))
    ((norm_add_le ..).trans (by linarith only [h₃,h₄]))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- A fixed smooth local spin frame controls the ordinary derivative of every
reference moment by the covariant derivatives of the two scalar components. -/
theorem reference_moment_bound (z : BoxSpace → Spinor) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ p ∈ closedBall (0 : BoxSpace) 2, ContDiffAt ℝ ∞ z p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (u : Field) (j : Fin 3) (p : BoxSpace), p ∈ closedBall 0 2 →
      DifferentiableAt ℝ u.α p → DifferentiableAt ℝ u.β p → ‖u.α p‖ ≤ B → ‖u.β p‖ ≤ B →
      ∀ v : BoxSpace, |fderiv ℝ (fun y ↦ moment j (fromContact (z y) (u.α y,u.β y))) p v| ≤
        K*(‖v‖ + ‖cov u.A u.α p v‖ + ‖cov u.A u.β p v‖) := by
  obtain ⟨Z,hZ⟩ := (isCompact_closedBall (0 : BoxSpace) 2).exists_bound_of_continuousOn
    (fun p hp ↦ (hz p hp).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : BoxSpace) 2).exists_bound_of_continuousOn
    (fun p hp ↦ ((hz p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
  let J := max 0 (max Z D)
  have hJ : 0 ≤ J := le_max_left _ _
  have hZJ : Z ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hDJ : D ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  let K := 16*J^2*B*(1+B)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro u j p hp ha hb hα hβ v
  let s (y : BoxSpace) : Spinor := (u.α y,u.β y)
  let ψ (y : BoxSpace) := fromContact (z y) (s y)
  have hs : DifferentiableAt ℝ s p := ha.prodMk hb
  have hψ : DifferentiableAt ℝ ψ p := smooth_fromContact.differentiable (by simp) _ |>.comp p
    ((hz p hp).differentiableAt (by simp) |>.prodMk hs)
  have hsp : ‖s p‖ ≤ B := max_le hα hβ
  have hzv := (hZ p hp).trans hZJ
  have hψp : ‖ψ p‖ ≤ 2*J*B := (fromContact_norm_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hzv (by norm_num)) hsp (norm_nonneg _) (by positivity))
  have hdv : ‖fderiv ℝ z p v‖ ≤ J*‖v‖ :=
    ((fderiv ℝ z p).le_opNorm v).trans (mul_le_mul_of_nonneg_right ((hD p hp).trans hDJ) (norm_nonneg _))
  let da := ‖cov u.A u.α p v‖
  let db := ‖cov u.A u.β p v‖
  have da0 : 0 ≤ da := norm_nonneg _
  have db0 : 0 ≤ db := norm_nonneg _
  have hds : ‖spinD (u.A p) s p v‖ ≤ da+db := by
    rw [spinD_coordinates u.A hs]
    exact max_le (le_add_of_nonneg_right db0) (le_add_of_nonneg_left da0)
  have hbody : ‖spinD (u.A p) ψ p v‖ ≤ 2*J*(da+db) + 2*(J*‖v‖)*B := by
    rw [show ψ = (fun y ↦ fromContact (z y) (s y)) from rfl,
      spinD_fromContact _ ((hz p hp).differentiableAt (by simp)) hs]
    refine (norm_add_le _ _).trans (add_le_add ((fromContact_norm_le _ _).trans ?_)
      ((fromContact_norm_le _ _).trans ?_))
    · gcongr
    · gcongr
  calc
    _ ≤ 4*‖ψ p‖*‖spinD (u.A p) ψ p v‖ := moment_deriv_cov _ j hψ v
    _ ≤ 4*(2*J*B)*(2*J*(da+db) + 2*(J*‖v‖)*B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hψp (by norm_num)) hbody (norm_nonneg _) (by positivity)
    _ ≤ K*(‖v‖+da+db) := by
      dsimp only [K]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg J) hB) (norm_nonneg v),
        mul_nonneg (mul_nonneg (sq_nonneg J) (sq_nonneg B)) da0,
        mul_nonneg (mul_nonneg (sq_nonneg J) (sq_nonneg B)) db0]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end
end ChartMoment
end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
