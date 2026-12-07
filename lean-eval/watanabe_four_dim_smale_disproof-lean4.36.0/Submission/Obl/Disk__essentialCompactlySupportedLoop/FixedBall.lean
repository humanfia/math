import Submission.Lib.DiffeomorphismLoops
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Compactly supported contractions in a prescribed ball

A loop supported in a ball of positive radius admits a smooth based contraction
with common compact support exactly when it admits one supported in that same
ball. First shrink the initial loop by a smooth family of dilations. Run the
given contraction only after the dilation is small enough to fit its support.
-/

namespace Submission.Obl.Disk__essentialCompactlySupportedLoop

open Submission.Lib.DiffeomorphismLoops
open scoped Manifold ContDiff

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => unitInterval

/-- The family acts as the identity off the closed ball of radius `r` about zero. -/
def SupportedInBall {P : Type*} (r : ℝ) (g : P → Equiv.Perm V) : Prop :=
  ∀ b y, r < ‖y‖ → g b y = y

theorem compactSupport_iff_exists_radius {P : Type*} (g : P → Equiv.Perm V) :
    HasCommonCompactSupport g ↔ ∃ r : ℝ, 0 < r ∧ SupportedInBall r g := by
  constructor
  · rintro ⟨K, hK, hfix⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : V)
    refine ⟨max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro b y hy
    apply hfix
    intro h
    have := Metric.mem_closedBall.mp (hR h)
    rw [dist_zero_right] at this
    exact hy.not_ge (this.trans (le_max_right _ _))
  · rintro ⟨r, -, h⟩
    refine ⟨Metric.closedBall 0 r, isCompact_closedBall _ _, fun b y hy ↦ h b y ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

private def dilate (a : ℝ) (ha : a ≠ 0) (g : Equiv.Perm V) : Equiv.Perm V where
  toFun y := a • g (a⁻¹ • y)
  invFun y := a • g.symm (a⁻¹ • y)
  left_inv y := by simp [smul_smul, ha]
  right_inv y := by simp [smul_smul, ha]

private theorem dilate_refl (a : ℝ) (ha : a ≠ 0) :
    dilate a ha (Equiv.refl V) = Equiv.refl V := by
  ext y
  simp [dilate, smul_smul, ha]

private def delay (t : I) : I :=
  ⟨Real.smoothTransition (2 * t - 1),
   Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem smooth_delay : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ delay := by
  have coe_smooth := contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : I ↦ Real.smoothTransition (2 * t - 1)) :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contMDiff_const.mul coe_smooth).sub contMDiff_const)
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨h.continuous.subtype_mk _, h⟩

private theorem delay_zero : delay 0 = 0 := by
  apply Subtype.ext
  simp [delay]

private theorem delay_one : delay 1 = 1 := by
  apply Subtype.ext
  norm_num [delay]

/-- Compress a contraction into a prescribed positive support ball of its initial loop. -/
theorem compactContraction_iff_inBall (f : EuclideanLoop) {r : ℝ} (hr : 0 < r)
    (hf : SupportedInBall r f.perm) :
    (∃ h : Deformation f, h.IsContraction ∧ HasCommonCompactSupport h.perm) ↔
    ∃ h : Deformation f, h.IsContraction ∧ SupportedInBall r h.perm := by
  constructor
  · rintro ⟨h, hfinal, hcompact⟩
    obtain ⟨R, hR, hsupport⟩ := (compactSupport_iff_exists_radius h.perm).mp hcompact
    let d := r / max r R
    have hmax : 0 < max r R := hr.trans_le (le_max_left _ _)
    have hd : 0 < d := div_pos hr hmax
    have hd_one : d ≤ 1 := (div_le_one hmax).mpr (le_max_left _ _)
    have hdR : d * R ≤ r := calc
      d * R ≤ d * max r R := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
      _ = r := div_mul_cancel₀ r hmax.ne'
    let s (t : I) : ℝ := 1 - (1 - d) * Real.smoothTransition (2 * t)
    have hs_bounds (t : I) : d ≤ s t ∧ s t ≤ 1 := by
      have hlow := Real.smoothTransition.nonneg (2 * t)
      have hupp := Real.smoothTransition.le_one (2 * t)
      dsimp [s]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hd_one) (sub_nonneg.mpr hupp)]
      · linarith [mul_nonneg (sub_nonneg.mpr hd_one) hlow]
    have hs_pos (t : I) : 0 < s t := hd.trans_le (hs_bounds t).1
    have hs_zero : s 0 = 1 := by simp [s]
    have hs_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ s := by
      have coe_smooth := contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)
      exact contMDiff_const.sub (contMDiff_const.mul
        (Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.mul coe_smooth)))
    let perm (b : I × I) := dilate (s b.2) (hs_pos b.2).ne' (h.perm (b.1, delay b.2))
    have smooth_eval (F : I × I × V → V)
        (hF : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞ F) :
        ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞
          (fun z : I × I × V ↦ s z.2.1 • F (z.1, delay z.2.1, (s z.2.1)⁻¹ • z.2.2)) := by
      have htime : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡∂ 1) ∞
          (fun z : I × I × V ↦ z.2.1) := contMDiff_fst.comp contMDiff_snd
      have hscale := hs_smooth.comp htime
      exact hscale.smul (hF.comp (contMDiff_fst.prodMk ((smooth_delay.comp htime).prodMk
        ((hscale.inv₀ (fun z ↦ (hs_pos z.2.1).ne')).smul (contMDiff_snd.comp contMDiff_snd)))))
    let k : Deformation f := {
      perm := perm
      smooth := smooth_eval _ h.smooth
      smooth_inv := smooth_eval _ h.smooth_inv
      initial := by
        intro x
        ext y
        simp [perm, dilate, hs_zero, delay_zero, h.initial]
      left := fun t ↦ by simp only [perm, h.left, dilate_refl]
      right := fun t ↦ by simp only [perm, h.right, dilate_refl] }
    refine ⟨k, fun x ↦ ?_, ?_⟩
    · change dilate (s 1) (hs_pos 1).ne' (h.perm (x, delay 1)) = _
      rw [delay_one, hfinal, dilate_refl]
    · rintro ⟨x, t⟩ y hy
      change s t • h.perm (x, delay t) ((s t)⁻¹ • y) = y
      have fix : h.perm (x, delay t) ((s t)⁻¹ • y) = (s t)⁻¹ • y := by
        have hnorm : ‖(s t)⁻¹ • y‖ = ‖y‖ / s t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs_pos t)), div_eq_inv_mul]
        by_cases ht : 2 * (t : ℝ) ≤ 1
        · have hdelay : delay t = 0 :=
            Subtype.ext (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht))
          rw [hdelay, h.initial]
          apply hf
          rw [hnorm, lt_div_iff₀ (hs_pos t)]
          exact (mul_le_of_le_one_right hr.le (hs_bounds t).2).trans_lt hy
        · have hs : s t = d := by simp [s, Real.smoothTransition.one_of_one_le (le_of_not_ge ht)]
          apply hsupport
          rw [hnorm, lt_div_iff₀ (hs_pos t), hs, mul_comm]
          exact hdR.trans_lt hy
      rw [fix, smul_smul, mul_inv_cancel₀ (hs_pos t).ne', one_smul]
  · rintro ⟨h, hfinal, hsupport⟩
    exact ⟨h, hfinal, (compactSupport_iff_exists_radius h.perm).mpr ⟨r, hr, hsupport⟩⟩

end
end Submission.Obl.Disk__essentialCompactlySupportedLoop
