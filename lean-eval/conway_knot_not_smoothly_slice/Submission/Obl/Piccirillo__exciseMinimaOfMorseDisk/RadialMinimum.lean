import Submission.Lib.KnotTrace

-- Adapted from o011, x0019 at 59cdbca, Piccirillo__commonFusionOfSliceBraid/RadialMinimum.lean.
namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace Set Filter Function Metric
open scoped Topology

private theorem definite_of_nondegenerate (B : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (sym : ∀ x y, B x y = B y x) (reg : Injective B) (hs : ∀ x, 0 ≤ B x x) :
    ∀ x ≠ 0, 0 < B x x := by
  intro x hx
  by_contra! h
  have hzero := le_antisymm h (hs x)
  have hmin : IsLocalMin (fun z => B z z) x := Eventually.of_forall (fun z => hzero.le.trans (hs z))
  have deriv := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  have e := hmin.fderiv_eq_zero
  change fderiv ℝ (fun y => B y (id y)) x = _ at e
  rw [deriv.fderiv] at e
  apply hx
  apply reg
  rw [map_zero]
  apply ContinuousLinearMap.ext
  intro u
  have ev := congrArg (fun L : Plane →L[ℝ] ℝ => L u) e
  change B x u + B u x = 0 at ev
  rw [sym u x] at ev
  change B x u = 0
  linarith

private theorem coercive_diagonal (B : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hd : ∀ x ≠ 0, 0 < B x x) : ∃ c > 0, ∀ x, c * ‖x‖^2 ≤ B x x := by
  have hcont : Continuous (fun x => B x x) := B.continuous.clm_apply continuous_id
  have nonempty : (sphere (0 : Plane) 1).Nonempty := ⟨(1,0), by simp [Prod.norm_def]⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn nonempty hcont.continuousOn
  have hpu : 0 < B u u := hd u (fun e => by simp [e] at hu)
  refine ⟨B u u, hpu, ?_⟩
  intro x
  by_cases hz : x = 0
  · simp [hz]
  have hr := norm_pos_iff.mpr hz
  let v := ‖x‖⁻¹ • x
  have hnv : v ∈ sphere (0 : Plane) 1 := by simp [v, norm_smul, hr.ne']
  have hv := hmin hnv
  change B u u ≤ B v v at hv
  dsimp only [v] at hv
  simp only [map_smul, smul_apply, smul_eq_mul] at hv
  field_simp [hr.ne'] at hv
  nlinarith only [hv]

/-- At a nondegenerate critical point with no negative Hessian direction,
the height is strictly increasing radially throughout a punctured neighborhood. -/
theorem radial_deriv_pos {h : Plane → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {p : Plane}
    (critical : fderiv ℝ h p = 0) (hi : Injective (fderiv ℝ (fderiv ℝ h) p))
    (hn : ∀ v : Plane, 0 ≤ fderiv ℝ (fderiv ℝ h) p v v) :
    ∀ᶠ x in 𝓝 p, x ≠ p → 0 < fderiv ℝ h x (x-p) := by
  let B := fderiv ℝ (fderiv ℝ h) p
  have sym := (hs.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  obtain ⟨c,hc,lower⟩ := coercive_diagonal B (definite_of_nondegenerate B sym hi hn)
  have dh := ((hs.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) p).hasFDerivAt
  filter_upwards [dh.isLittleO.def (half_pos hc)] with x hx hxp
  let v := x-p
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have err : ‖fderiv ℝ h x - B v‖ ≤ c / 2 * ‖v‖ := by simpa [critical, v, B] using hx
  have hb := (fderiv ℝ h x - B v).le_opNorm v
  simp only [sub_apply, Real.norm_eq_abs] at hb
  have he := (neg_le_of_abs_le hb).trans' (neg_le_neg (mul_le_mul_of_nonneg_right err hv.le))
  have hl := lower v
  change 0 < fderiv ℝ h x v
  nlinarith only [he, hl, mul_pos hc (sq_pos_of_pos hv)]

end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
