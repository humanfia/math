import Submission.Lib.CliffordInteriorJets.Symbol

/-! # The angular jet in terms of the graph's own derivatives -/
open Submission.Lib.CliffordGraph Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordElliptic
open Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordInteriorJets

variable {g : Scalar}

def shear (w : Pl) : Pl := (w.1 - w.2^2, w.2)

theorem angular_eq_shear (g : Scalar) (w : Pl) : angular g w = -g (shear w) := rfl

theorem shear_lift (z : Pl) : shear (z.1 + z.2^2, z.2) = z :=
  Prod.ext (add_sub_cancel_right _ _) rfl

theorem hasFDerivAt_shear (w : Pl) :
    HasFDerivAt shear ((ContinuousLinearMap.fst ℝ ℝ ℝ - (2*w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) w := by
  have h1 : HasFDerivAt (fun w : Pl => w.1 - w.2^2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - (2*w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).pow 2)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    norm_num
  exact h1.prodMk hasFDerivAt_snd

theorem fderiv_angular (hg : Differentiable ℝ g) (w v : Pl) :
    fderiv ℝ (angular g) w v = -fderiv ℝ g (shear w) (v.1 - 2 * w.2 * v.2, v.2) := by
  have h : HasFDerivAt (fun w => -g (shear w)) _ w :=
    ((hg (shear w)).hasFDerivAt.comp w (hasFDerivAt_shear w)).neg
  have he : angular g = fun w => -g (shear w) := rfl
  rw [he, h.fderiv]
  simp [mul_assoc]

theorem dr_angular (hg : Differentiable ℝ g) :
    dr (angular g) = angular (fun z => fderiv ℝ g z (1,0)) := by
  funext w
  change fderiv ℝ (angular g) w (1,0) = -fderiv ℝ g (shear w) (1,0)
  rw [fderiv_angular hg]
  simp

theorem dt_angular (hg : Differentiable ℝ g) :
    dt (angular g) = fun w => angular (fun z => fderiv ℝ g z (0,1)) w -
      2 * w.2 * angular (fun z => fderiv ℝ g z (1,0)) w := by
  funext w
  change fderiv ℝ (angular g) w (0,1) = -fderiv ℝ g (shear w) (0,1)
    - 2 * w.2 * -fderiv ℝ g (shear w) (1,0)
  rw [fderiv_angular hg]
  have e : ((0:ℝ) - 2 * w.2 * 1, (1:ℝ)) = (-(2*w.2)) • ((1:ℝ),(0:ℝ)) + ((0:ℝ),(1:ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]
  ring

theorem fderiv_combo {F H : Pl → ℝ} {w : Pl} (hF : DifferentiableAt ℝ F w)
    (hH : DifferentiableAt ℝ H w) (v : Pl) :
    fderiv ℝ (fun w : Pl => F w - 2 * w.2 * H w) w v =
      fderiv ℝ F w v - 2 * v.2 * H w - 2 * w.2 * fderiv ℝ H w v := by
  have h : HasFDerivAt (fun w : Pl => F w - 2 * w.2 * H w) _ w := hF.hasFDerivAt.sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).const_mul 2).mul hH.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem smooth_dir (hg : ContDiff ℝ ∞ g) (v : Pl) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

theorem dd_apply (hg : ContDiff ℝ ∞ g) (z a b : Pl) :
    fderiv ℝ (fun z => fderiv ℝ g z b) z a = dd g z a b := by
  have h := ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) b z)
  rw [h.fderiv]
  simp

/-- All six entries of the angular jet at the lifted point. -/
theorem jet_angular (hg : ContDiff ℝ ∞ g) (z : Pl) :
    jet (angular g) (z.1 + z.2^2, z.2) =
      ⟨-g z, -fderiv ℝ g z (1,0), 2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1),
        -dd g z (1,0) (1,0),
        4*z.2*dd g z (1,0) (1,0) - dd g z (0,1) (1,0) - dd g z (1,0) (0,1),
        -dd g z (0,1) (0,1) + 2*z.2*dd g z (1,0) (0,1) + 2*z.2*dd g z (0,1) (1,0)
          - 4*z.2^2*dd g z (1,0) (1,0) + 2*fderiv ℝ g z (1,0)⟩ := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h1 := smooth_dir hg (1,0)
  have h2 := smooth_dir hg (0,1)
  have d1 : Differentiable ℝ (fun z => fderiv ℝ g z (1,0)) := h1.differentiable (by simp)
  have d2 : Differentiable ℝ (fun z => fderiv ℝ g z (0,1)) := h2.differentiable (by simp)
  have a1 : Differentiable ℝ (angular (fun z => fderiv ℝ g z (1,0))) :=
    (angular_smooth h1).differentiable (by simp)
  have a2 : Differentiable ℝ (angular (fun z => fderiv ℝ g z (0,1))) :=
    (angular_smooth h2).differentiable (by simp)
  set w : Pl := (z.1 + z.2^2, z.2) with hw
  have hs : shear w = z := shear_lift z
  have hw2 : w.2 = z.2 := rfl
  have e0 : angular g w = -g z := by rw [angular_eq_shear, hs]
  have ea : dr (angular g) w = -fderiv ℝ g z (1,0) := by
    rw [dr_angular hd, angular_eq_shear, hs]
  have eb : dt (angular g) w = 2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1) := by
    rw [dt_angular hd]
    simp only [angular_eq_shear, hs, hw2]
    ring
  have ec : dr (dr (angular g)) w = -dd g z (1,0) (1,0) := by
    rw [dr_angular hd, dr_angular d1, angular_eq_shear, hs, dd_apply hg]
  have ed1 : dt (dr (angular g)) w = -dd g z (0,1) (1,0) + 2*z.2*dd g z (1,0) (1,0) := by
    rw [dr_angular hd, dt_angular d1]
    simp only [angular_eq_shear, hs, hw2, dd_apply hg]
    ring
  have ed2 : dr (dt (angular g)) w = -dd g z (1,0) (0,1) + 2*z.2*dd g z (1,0) (1,0) := by
    rw [dt_angular hd]
    change fderiv ℝ _ w (1,0) = _
    rw [fderiv_combo (a2 w) (a1 w)]
    change dr (angular fun z => fderiv ℝ g z (0,1)) w - 2 * (0:ℝ) * _ -
      2 * w.2 * dr (angular fun z => fderiv ℝ g z (1,0)) w = _
    rw [dr_angular d2, dr_angular d1]
    simp only [angular_eq_shear, hs, hw2, dd_apply hg]
    ring
  have ee : dt (dt (angular g)) w = -dd g z (0,1) (0,1) + 2*z.2*dd g z (1,0) (0,1)
      + 2*z.2*dd g z (0,1) (1,0) - 4*z.2^2*dd g z (1,0) (1,0) + 2*fderiv ℝ g z (1,0) := by
    rw [dt_angular hd]
    change fderiv ℝ _ w (0,1) = _
    rw [fderiv_combo (a2 w) (a1 w)]
    change dt (angular fun z => fderiv ℝ g z (0,1)) w - 2 * (1:ℝ) * _ -
      2 * w.2 * dt (angular fun z => fderiv ℝ g z (1,0)) w = _
    rw [dt_angular d2, dt_angular d1]
    simp only [angular_eq_shear, hs, hw2, dd_apply hg]
    ring
  delta jet
  rw [e0, ea, eb, ec, ed1, ed2, ee]
  congr 1
  ring

end Submission.Lib.CliffordInteriorJets
