-- Adapted from: here:o003
import Submission.Lib.MeridianLinks.PlaneMeridians
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# An integral evaluation of the meridian commutator

The two lifts of the second meridian under `u ↦ 1 - 2u²` circle different
punctures. Winding about the puncture `u = 1` distinguishes them.
-/

open Set Complex Polynomial
open scoped Polynomial

namespace Submission.Lib.MeridianWinding

open Submission.Lib.MeridianLinks.PlaneMeridians
noncomputable section

def quadratic (u : ℂ) := 1 - 2 * u ^ 2

/-- The double cover of the twice-punctured plane, punctured at 0 and ±1. -/
abbrev Cover := ↥(quadratic ⁻¹' regular)

def project : C(Cover, Base) :=
  ⟨MapsTo.restrict quadratic _ _ (fun _ h ↦ h),
    (show Continuous quadratic by unfold quadratic; fun_prop).comp continuous_subtype_val |>.subtype_mk _⟩

theorem covering : IsCoveringMap project := by
  let f : ℂ[X] := 1 - 2 * X ^ 2
  have he : f.eval = quadratic := by ext u; simp [f, quadratic]
  have H := f.isCoveringMapOn_eval
  rw [he] at H
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage (f := quadratic)
  apply H.mono
  rintro z hz ⟨u, hu, rfl⟩
  have hd : -(2 * (2 * u)) = 0 := by simpa [f] using hu
  have h0 : u = 0 := by linear_combination -hd / 4
  exact hz.1 (by simp [h0, quadratic])

private abbrev P : ℂ := (Real.pi : ℂ)
private def θ (t : unitInterval) : ℂ :=
  (1 - 2 * (t : ℝ)) * P / 2 + (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * I

private theorem θ_cont : Continuous θ := by unfold θ; fun_prop
private theorem θ_zero : θ 0 = P/2 := by simp [θ]
private theorem θ_one : θ 1 = -(P/2) := by norm_num [θ]; ring

private def a (t : unitInterval) := Complex.sin (θ t / 2)
private def b (t : unitInterval) := Complex.cos (θ t / 2)
private def c : ℂ := Complex.cos ((Real.pi / 4 : ℝ) : ℂ)

private theorem a_project (t) : quadratic (a t) = (meridian false t).val := by
  change 1 - 2 * Complex.sin (θ t / 2) ^ 2 = Complex.cos (θ t)
  rw [← Complex.cos_two_mul_eq_one_sub, show 2 * (θ t / 2) = θ t by ring]

private theorem b_project (t) : quadratic (b t) = (meridian true t).val := by
  change 1 - 2 * Complex.cos (θ t / 2) ^ 2 = Complex.cos (P - θ t)
  rw [Complex.cos_pi_sub, ← show 2 * (θ t / 2) = θ t by ring, Complex.cos_two_mul]
  ring

private theorem b_zero : b 0 = c := by
  unfold b c
  rw [θ_zero]
  congr 1; push_cast; ring

private theorem b_one : b 1 = c := by
  unfold b c
  rw [θ_one, neg_div, Complex.cos_neg]
  congr 1; push_cast; ring

private theorem a_zero : a 0 = c := by
  unfold a c
  rw [θ_zero, show P / 2 / 2 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]

private theorem a_one : a 1 = -c := by
  rw [a, θ_one, neg_div, Complex.sin_neg]
  congr 1
  exact (show Complex.sin (P / 2 / 2) = c by simpa only [a, θ_zero] using a_zero)

private theorem b_mem (t) : quadratic (b t) ∈ regular := by rw [b_project]; exact (meridian true t).prop
private theorem neg_mem {u : ℂ} (h : quadratic u ∈ regular) : quadratic (-u) ∈ regular := by
  simpa [quadratic] using h

/-- The lift of the basepoint on the positive real axis. -/
def basepoint : Cover := ⟨c, b_zero ▸ b_mem 0⟩
private def opposite : Cover := ⟨-c, neg_mem basepoint.prop⟩

private theorem a_mem (t) : quadratic (a t) ∈ regular := by rw [a_project]; exact (meridian false t).prop

private def α : Path basepoint opposite where
  toFun t := ⟨a t, a_mem t⟩
  continuous_toFun := (Complex.continuous_sin.comp (θ_cont.div_const 2)).subtype_mk a_mem
  source' := Subtype.ext a_zero
  target' := Subtype.ext a_one

private def β : Path basepoint basepoint where
  toFun t := ⟨b t, b_mem t⟩
  continuous_toFun := (Complex.continuous_cos.comp (θ_cont.div_const 2)).subtype_mk _
  source' := Subtype.ext b_zero
  target' := Subtype.ext b_one

private def β' : Path opposite opposite where
  toFun t := ⟨-b t, neg_mem (b_mem t)⟩
  continuous_toFun := (Complex.continuous_cos.comp (θ_cont.div_const 2)).neg.subtype_mk _
  source' := Subtype.ext (congrArg Neg.neg b_zero)
  target' := Subtype.ext (congrArg Neg.neg b_one)

/-- The lifted commutator is closed. Its two copies of the second meridian
run on opposite sheets. -/
def lifted : Path basepoint basepoint := (α.trans β').trans (β.trans α).symm

theorem project_basepoint : project basepoint = origin := by
  apply Subtype.ext
  change quadratic c = 0
  rw [← b_zero, b_project, (meridian true).source]; rfl

private theorem project_opposite : project opposite = origin := by
  apply Subtype.ext
  change 1 - 2 * (-c)^2 = 0
  simpa [quadratic] using (show quadratic c = 0 from congrArg Subtype.val project_basepoint)

theorem project_lifted :
    (lifted.map project.continuous).cast project_basepoint.symm project_basepoint.symm = Submission.Lib.MeridianLinks.PlaneMeridians.commutator := by
  have ha : (α.map project.continuous).cast project_basepoint.symm project_opposite.symm = meridian false :=
    Path.ext (funext (fun t ↦ Subtype.ext (a_project t)))
  have hb : (β.map project.continuous).cast project_basepoint.symm project_basepoint.symm = meridian true :=
    Path.ext (funext (fun t ↦ Subtype.ext (b_project t)))
  have hb' : (β'.map project.continuous).cast project_opposite.symm project_opposite.symm = meridian true := by
    apply Path.ext; funext t; apply Subtype.ext
    change quadratic (-b t) = _
    simpa [quadratic] using b_project t
  calc
    _ = (((α.map project.continuous).cast project_basepoint.symm project_opposite.symm).trans
        ((β'.map project.continuous).cast project_opposite.symm project_opposite.symm)).trans
        (((β.map project.continuous).cast project_basepoint.symm project_basepoint.symm).trans
        ((α.map project.continuous).cast project_basepoint.symm project_opposite.symm)).symm := by
      simp only [lifted, Path.map_trans, ← Path.map_symm]
      rfl
    _ = _ := by rw [ha, hb, hb']; rfl

private theorem avoids_one (z : Cover) : 1 - z.val ≠ 0 := by
  intro h
  have hz := z.prop.2
  apply hz
  norm_num [quadratic, (sub_eq_zero.mp h).symm]

/-- The polar angle centered at the puncture on the positive real sheet. -/
def direction : C(Cover, Real.Angle) where
  toFun z := (Complex.arg (1 - z.val) : Real.Angle)
  continuous_toFun := by
    have hc : Continuous (fun z : Cover ↦ 1 - z.val) := continuous_const.sub continuous_subtype_val
    exact continuous_iff_continuousAt.mpr fun z ↦
      (Complex.continuousAt_arg_coe_angle (avoids_one z)).comp (f := fun z : Cover ↦ 1 - z.val) hc.continuousAt

private def w (t : unitInterval) := Complex.sin (θ t / 4)
private def rotated (t : unitInterval) := -I * w t

private theorem w_zero : w 0 = (Real.sin (Real.pi/8) : ℝ) := by
  unfold w; rw [θ_zero, Complex.ofReal_sin]; congr 1; push_cast; ring
private theorem w_one : w 1 = -(Real.sin (Real.pi/8) : ℝ) := by
  unfold w; rw [θ_one, neg_div, Complex.sin_neg, Complex.ofReal_sin]; congr 2; push_cast; ring

private theorem sin_eighth_pos : 0 < Real.sin (Real.pi/8) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem cos_re_pos (t : unitInterval) (d : ℕ) (hd : 2 ≤ d) :
    0 < Real.cos (θ t / d).re := by
  have hre : (θ t).re = (1 - 2 * (t : ℝ)) * Real.pi / 2 := by
    simp [θ, Complex.mul_re, Complex.mul_im, div_ofNat_re]
  have hθ : - (Real.pi / 2) ≤ (θ t).re ∧ (θ t).re ≤ Real.pi / 2 := by
    rw [hre]
    constructor <;> nlinarith [mul_nonneg t.2.1 Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr t.2.2) Real.pi_pos.le]
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < d := by linarith
  have he : (θ t / d).re = (θ t).re / d := by
    simp
  rw [he]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · apply (lt_div_iff₀ hDpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) Real.pi_pos.le, hθ.1, Real.pi_pos]
  · apply (div_lt_iff₀ hDpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) Real.pi_pos.le, hθ.2, Real.pi_pos]

private theorem sin_im (z : ℂ) : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.mul_im, Complex.mul_re]

private theorem cos_re (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.mul_im, Complex.mul_re]

private theorem rotated_slit (t : unitInterval) : rotated t ∈ Complex.slitPlane := by
  by_cases h₀ : t = 0
  · subst t; right; simpa only [rotated, w_zero, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, neg_ne_zero] using sin_eighth_pos.ne'
  by_cases h₁ : t = 1
  · subst t; right; simpa only [rotated, w_one, neg_mul_neg, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using sin_eighth_pos.ne'
  left
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e ↦ h₀ (Subtype.ext e.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ h₁ (Subtype.ext e))
  have him : (θ t / 4).im = (t : ℝ) * (1 - (t : ℝ)) / 4 := by
    simp [θ, Complex.mul_im, Complex.mul_re, div_ofNat_im]
  have hi : 0 < Real.sinh (θ t / 4).im := by
    rw [Real.sinh_pos_iff, him]; exact div_pos (mul_pos ht₀ (sub_pos.mpr ht₁)) (by norm_num)
  have hc := cos_re_pos t 4 (by norm_num)
  simpa [rotated, w, Complex.mul_re, sin_im] using mul_pos hc hi

private theorem b_pos (t : unitInterval) : 0 < (b t).re := by
  have h := mul_pos (cos_re_pos t 2 (by norm_num)) (Real.cosh_pos (θ t / 2).im)
  exact (cos_re _).symm ▸ h

private theorem rotated_cont : Continuous rotated :=
  continuous_const.mul (Complex.continuous_sin.comp (θ_cont.div_const 4))

private theorem rotatedArg_cont : Continuous (fun t ↦ Complex.arg (rotated t)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (Complex.continuousAt_arg (rotated_slit t)).comp (f := rotated) rotated_cont.continuousAt

private def angleLift : C(unitInterval, ℝ) :=
  ⟨fun t ↦ 2 * (Complex.arg (rotated t) + Real.pi / 2),
    continuous_const.mul (rotatedArg_cont.add continuous_const)⟩

private theorem angleLift_zero : angleLift 0 = 0 := by
  change 2 * (Complex.arg (-I * w 0) + Real.pi / 2) = 0
  rw [w_zero, Complex.arg_mul_real sin_eighth_pos _, Complex.arg_neg_I]
  ring

private theorem angleLift_one : angleLift 1 = 2 * Real.pi := by
  change 2 * (Complex.arg (-I * w 1) + Real.pi / 2) = _
  rw [w_one, neg_mul_neg, Complex.arg_mul_real sin_eighth_pos _, Complex.arg_I]
  ring

private theorem angleLift_spec (t : unitInterval) : (angleLift t : Real.Angle) = direction (β t) := by
  have hw : 1 - b t = ((2 : ℝ) : ℂ) * w t ^ 2 := by
    unfold b w
    rw [show θ t / 2 = 2 * (θ t / 4) by ring, Complex.cos_two_mul_eq_one_sub]
    push_cast; ring
  have hr : I * rotated t = w t := by
    rw [rotated, ← mul_assoc]; simp
  have ha := Complex.arg_mul_coe_angle I_ne_zero (Complex.slitPlane_ne_zero (rotated_slit t))
  rw [hr, Complex.arg_I] at ha
  change ((2 * (Complex.arg (rotated t) + Real.pi / 2) : ℝ) : Real.Angle) =
    (Complex.arg (1 - b t) : Real.Angle)
  rw [hw, Complex.arg_real_mul _ (by norm_num), Complex.arg_pow_coe_angle, ha, two_nsmul,
    two_mul, Real.Angle.coe_add, Real.Angle.coe_add]
  abel

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Winding of loops in the double cover about the missing point 1. -/
def period (x : Cover) : FundamentalGroup Cover x →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (p := 2 * Real.pi) (direction x)).toMonoidHom.comp
    (FundamentalGroup.map direction x)

private theorem eval_path {x : Cover} (γ : Path x x) (f : C(unitInterval, ℝ))
    (hf : ∀ t, (f t : Real.Angle) = direction (γ t)) :
    (((period x (.of (.mk γ))).toAdd : ℤ) : ℝ) = (f 1 - f 0) / (2 * Real.pi) :=
  AddCircle.windingNumber_eq_div (p := 2 * Real.pi) (γ.map direction.continuous) f (funext hf)

private theorem period_β : period basepoint (.of (.mk β)) = Multiplicative.ofAdd 1 := by
  have h := eval_path β angleLift angleLift_spec
  rw [angleLift_one, angleLift_zero, sub_zero, div_self Real.two_pi_pos.ne'] at h
  exact_mod_cast h

private theorem other_slit (t : unitInterval) : 1 - (β' t).val ∈ slitPlane := by
  left
  change 0 < (1 - -b t).re
  simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re]
  linarith [b_pos t]

private theorem period_β' : period opposite (.of (.mk β')) = 1 := by
  let f : C(unitInterval, ℝ) := ⟨fun t ↦ Complex.arg (1 - (β' t).val),
    continuous_iff_continuousAt.mpr fun t ↦
      (Complex.continuousAt_arg (other_slit t)).comp (f := fun t ↦ 1 - (β' t).val)
        (continuous_const.sub (continuous_subtype_val.comp β'.continuous)).continuousAt⟩
  have h := eval_path β' f fun _ ↦ rfl
  have he : f 1 = f 0 := congrArg (fun z : Cover ↦ Complex.arg (1 - z.val)) (β'.target.trans β'.source.symm)
  rw [he, sub_self, zero_div] at h
  exact_mod_cast h

/-- The meridian commutator has unit integral winding in the double cover. -/
theorem period_lifted : period basepoint (.of (.mk lifted)) = Multiplicative.ofAdd (-1) := by
  let iso : FundamentalGroup Real.Angle (direction opposite) ≃* Multiplicative ℤ := AddCircle.windingNumberIso (p := 2 * Real.pi) (direction opposite)
  have ho : FundamentalGroup.fromPath (.mk (β'.map direction.continuous)) = 1 := by
    apply iso.injective
    rw [map_one]
    exact period_β'
  have ho' : Path.Homotopic.Quotient.mk (β'.map direction.continuous) = .refl (direction opposite) :=
    congrArg CategoryTheory.End.asHom ho
  have hq : Path.Homotopic.Quotient.mk (lifted.map direction.continuous) =
      (Path.Homotopic.Quotient.mk (β.map direction.continuous)).symm := by
    simp only [lifted, Path.trans_symm, Path.map_trans, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ho',
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  let e : FundamentalGroup Real.Angle (direction basepoint) ≃* Multiplicative ℤ := AddCircle.windingNumberIso (p := 2 * Real.pi) (direction basepoint)
  change e (FundamentalGroup.fromPath (.mk (lifted.map direction.continuous))) = _
  rw [hq]
  change e (FundamentalGroup.fromPath (.mk (β.map direction.continuous)))⁻¹ = _
  rw [map_inv, show e (FundamentalGroup.fromPath (.mk (β.map direction.continuous))) =
    Multiplicative.ofAdd 1 from period_β]
  rfl

private theorem mapOfEq_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hp : IsCoveringMap p) {x : X} {y : Y} (h : p x = y) :
    Function.Injective (FundamentalGroup.mapOfEq p h) := by
  subst y
  intro a b hab
  apply CategoryTheory.End.ext
  apply hp.injective_path_homotopic_map x x
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at hab
  exact congrArg CategoryTheory.End.asHom hab

/-- The projected meridian word itself has infinite order in the
fundamental group of the twice-punctured plane. -/
theorem commutator_infinite_order : ¬ IsOfFinOrder (FundamentalGroup.fromPath
    (.mk Submission.Lib.MeridianLinks.PlaneMeridians.commutator)) := by
  let f := FundamentalGroup.mapOfEq project project_basepoint
  have hproj : f (FundamentalGroup.fromPath (.mk lifted)) = FundamentalGroup.fromPath
      (.mk Submission.Lib.MeridianLinks.PlaneMeridians.commutator) := by
    dsimp only [f]
    rw [FundamentalGroup.mapOfEq_apply]
    change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (lifted.map project.continuous)).cast _ _) = _
    rw [← Path.Homotopic.Quotient.mk_cast, project_lifted]
  rw [← hproj, (mapOfEq_injective covering project_basepoint).isOfFinOrder_iff]
  rintro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have e := congrArg (period basepoint) he
  rw [map_pow, period_lifted, map_one] at e
  have hzero := congrArg Multiplicative.toAdd e
  simp at hzero
  omega

end
end Submission.Lib.MeridianWinding
