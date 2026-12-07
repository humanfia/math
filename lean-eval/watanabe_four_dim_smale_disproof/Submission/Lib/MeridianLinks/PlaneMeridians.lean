import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

namespace Submission.Lib.MeridianLinks.PlaneMeridians

open Set Complex Polynomial
open scoped Polynomial

noncomputable section

/-- The twice-punctured plane for the two meridians. -/
def regular : Set ℂ := {z | z ≠ 1 ∧ z ≠ -1}
abbrev Base := ↥regular
def origin : Base := ⟨0, by norm_num [regular]⟩

/-- The Chebyshev cubic has simple branching at the two punctures. -/
private def T : ℂ[X] := 4 * X ^ 3 - 3 * X
private def cubic (z : ℂ) := 4 * z^3 - 3*z
private theorem eval_T (z : ℂ) : T.eval z = cubic z := by simp [T, cubic]

private theorem cubic_cover : IsCoveringMapOn cubic regular := by
  have h := T.isCoveringMapOn_eval
  rw [funext eval_T] at h
  apply h.mono
  rintro z ⟨h₁, h₂⟩ ⟨w, hw, rfl⟩
  have hw' : (12 : ℂ) * w^2 - 3 = 0 := by
    simp [T, pow_succ] at hw
    linear_combination hw
  have hp : (2*w-1)*(2*w+1) = 0 := by linear_combination (1/3 : ℂ) * hw'
  rcases mul_eq_zero.mp hp with hp | hp
  · apply h₂
    have : w = 1/2 := by linear_combination hp/2
    norm_num [cubic, this]
  · apply h₁
    have : w = -(1/2) := by linear_combination hp/2
    norm_num [cubic, this]

private abbrev Cover := ↥(cubic ⁻¹' regular)
private def proj : Cover → Base := MapsTo.restrict cubic _ _ (fun _ h ↦ h)
private theorem covering : IsCoveringMap proj := cubic_cover.isCoveringMap_restrictPreimage

private abbrev P : ℂ := (Real.pi : ℂ)

/-- A small detour in the cosine coordinate connecting π/2 to -π/2.
Its cosine is a meridian, and its negative gives the other meridian. -/
private def angle (t : unitInterval) : ℂ :=
  (1 - 2 * (t : ℝ)) * P / 2 + (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * I

private theorem angle_cont : Continuous angle := by unfold angle; fun_prop
private theorem angle_zero : angle 0 = P / 2 := by simp [angle]
private theorem angle_one : angle 1 = -(P / 2) := by norm_num [angle]; ring
private theorem cos_half : Complex.cos (P / 2) = 0 := Complex.cos_pi_div_two

private theorem angle_regular (t : unitInterval) : Complex.cos (angle t) ∈ regular := by
  by_cases h0 : t = 0
  · subst t; rw [angle_zero, cos_half]; exact origin.2
  by_cases h1 : t = 1
  · subst t; rw [angle_one, Complex.cos_neg, cos_half]; exact origin.2
  have ht₀ : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e ↦ h0 (Subtype.ext e.symm))
  have ht₁ : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun e ↦ h1 (Subtype.ext e))
  have hIm : (angle t).im ≠ 0 := by
    have im : (angle t).im = (t : ℝ) * (1 - (t : ℝ)) := by
      simp [angle, div_ofNat_im, mul_re, mul_im]
    rw [im]; exact (mul_pos ht₀ (sub_pos.mpr ht₁)).ne'
  constructor
  · intro h; obtain ⟨k, hk⟩ := Complex.cos_eq_one_iff.mp h
    apply hIm; rw [← hk]; simp
  · intro h; obtain ⟨k, hk⟩ := Complex.cos_eq_neg_one_iff.mp h
    apply hIm; rw [← hk]; simp

private def turn (s : Bool) (t : unitInterval) := if s then P - angle t else angle t
private theorem turn_cont (s) : Continuous (turn s) := by
  cases s
  · exact angle_cont
  · exact continuous_const.sub angle_cont
private theorem turn_zero (s) : turn s 0 = P/2  := by
  cases s
  · exact angle_zero
  · change P - angle 0 = _
    rw [angle_zero]; ring

private theorem turn_regular (s) (t) : Complex.cos (turn s t) ∈ regular := by
  cases s with
  | false => exact angle_regular t
  | true =>
    rw [show turn true t = P - angle t from rfl, Complex.cos_pi_sub]
    obtain ⟨h₁, h₂⟩ := angle_regular t
    exact ⟨fun h ↦ h₂ (neg_eq_iff_eq_neg.mp h), fun h ↦ h₁ (neg_inj.mp h)⟩

def meridian (s : Bool) : Path origin origin where
  toFun t := ⟨_, turn_regular s t⟩
  continuous_toFun := (Complex.continuous_cos.comp (turn_cont s)).subtype_mk _
  source' := by
    apply Subtype.ext
    change Complex.cos (turn s 0) = 0
    rw [turn_zero, cos_half]
  target' := by
    apply Subtype.ext
    change Complex.cos (turn s 1) = 0
    cases s
    · change Complex.cos (angle 1) = 0
      rw [angle_one, Complex.cos_neg, cos_half]
    · change Complex.cos (P - angle 1) = 0
      rw [Complex.cos_pi_sub, angle_one, Complex.cos_neg, cos_half, neg_zero]

private def root (z : ℂ) (k : ℤ) : ℂ := Complex.cos ((z + (k : ℂ) * (2*P)) / 3)

private theorem cubic_root (z : ℂ) (k : ℤ) : cubic (root z k) = Complex.cos z := by
  rw [cubic, root, ← Complex.cos_three_mul, show 3 * ((z + (k : ℂ) * (2*P))/3) = z + (k : ℂ) * (2*P) by ring]
  exact Complex.cos_add_int_mul_two_pi z k

private def sheet (k : ℤ) : proj ⁻¹' {origin} :=
  ⟨⟨root (P/2) k, by rw [mem_preimage, cubic_root, cos_half]; exact origin.2⟩,
    Subtype.ext ((cubic_root _ _).trans cos_half)⟩

private def lift (s : Bool) (k : ℤ) : C(unitInterval, Cover) where
  toFun t := ⟨root (turn s t) k, by rw [mem_preimage, cubic_root]; exact turn_regular s t⟩
  continuous_toFun := (Complex.continuous_cos.comp (((turn_cont s).add continuous_const).div_const _)).subtype_mk _

private def flipSheet (s : Bool) (k : ℤ) : ℤ := if s then -(k+1) else -k

private theorem root_end (s : Bool) (k : ℤ) :
    root (turn s 1) k = root (P/2) (flipSheet s k) := by
  cases s <;> unfold root turn flipSheet <;> simp only [angle_one, Bool.false_eq_true,
    ite_false, ite_true, Int.cast_neg, Int.cast_add, Int.cast_one] <;>
    rw [← Complex.cos_neg ((P / 2 + _)/3)] <;> congr 1 <;> ring

private theorem monodromy (s : Bool) (k : ℤ) :
    covering.monodromy (.mk (meridian s)) (sheet k) = sheet (flipSheet s k) := by
  apply Subtype.ext
  rw [covering.monodromy_eq_apply_one (Γ := lift s k)
    (show proj ∘ (lift s k) = meridian s from funext fun t ↦ Subtype.ext (cubic_root _ _))
    (show lift s k 0 = (sheet k).1 from Subtype.ext (congrArg (root · k) (turn_zero s)))]
  exact Subtype.ext (root_end _ _)

private theorem distinct_sheets : sheet (-1) ≠ sheet 1 := by
  intro h
  have he := congrArg (fun e : proj ⁻¹' {origin} ↦ (e.val.val : ℂ)) h
  change root (P/2) (-1) = root (P/2) 1 at he
  have h₁ : root (P/2) (-1) = 0 := by
    unfold root
    rw [show (P/2 + ((-1 : ℤ) : ℂ) * (2*P)) / 3 = -(P/2) by push_cast; ring,
      Complex.cos_neg, cos_half]
  have h₂ : root (P/2) 1 = -Complex.cos ((Real.pi / 6 : ℝ) : ℂ) := by
    unfold root
    rw [show (P/2 + ((1 : ℤ) : ℂ) * (2*P)) / 3 = P - ((Real.pi/6 : ℝ) : ℂ) by
      push_cast; ring, Complex.cos_pi_sub]
  rw [h₁, h₂, ← Complex.ofReal_cos, Real.cos_pi_div_six] at he
  have hn : (0 : ℝ) = -(Real.sqrt 3 / 2) := by exact_mod_cast he
  have hp : 0 < Real.sqrt 3 := by positivity
  linarith

theorem meridians_do_not_commute :
    ¬ ((meridian false).trans (meridian true)).Homotopic ((meridian true).trans (meridian false)) := by
  intro h
  have he := congrArg (fun q ↦ covering.monodromy q (sheet 0)) (Path.Homotopic.Quotient.eq.mpr h)
  simp only [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply, monodromy] at he
  exact distinct_sheets he

/-- The commutator of meridians about the two punctures. -/
def commutator : Path origin origin :=
  ((meridian false).trans (meridian true)).trans ((meridian true).trans (meridian false)).symm

theorem commutator_nontrivial : ¬ commutator.Homotopic (Path.refl origin) := by
  intro h
  let a := (meridian false).trans (meridian true)
  let b := (meridian true).trans (meridian false)
  have he := (Path.Homotopic.Quotient.eq.mpr h)
  change Path.Homotopic.Quotient.mk (a.trans b.symm) = _ at he
  have hf := congrArg (fun q ↦ q.trans (Path.Homotopic.Quotient.mk b)) he
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] at hf
  exact meridians_do_not_commute (Path.Homotopic.Quotient.eq.mp hf)

/-- Keep the puncture on the opposite side of the imaginary axis. -/
def kept (s : Bool) : ℂ := if s then 1 else -1

def fill (s : Bool) : C(Base, {z : ℂ // z ≠ kept s}) :=
  ⟨fun z ↦ ⟨z.val, by cases s; exact z.prop.2; exact z.prop.1⟩, continuous_subtype_val.subtype_mk _⟩

private theorem meridian_re_nonneg (t : unitInterval) : 0 ≤ (Complex.cos (angle t)).re := by
  have hr : (angle t).re = (1-2*(t : ℝ)) * Real.pi / 2 := by
    simp [angle, Complex.mul_re, Complex.mul_im, div_ofNat_re]
  have hcos : 0 ≤ Real.cos (angle t).re := by
    apply Real.cos_nonneg_of_mem_Icc
    rw [hr]
    constructor <;> nlinarith [mul_nonneg t.2.1 Real.pi_pos.le,
      mul_nonneg (sub_nonneg.mpr t.2.2) Real.pi_pos.le]
  rw [Complex.cos_eq]
  simpa [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh,
    Complex.mul_re, Complex.mul_im] using mul_nonneg hcos (Real.cosh_pos (angle t).im).le

private theorem scaled_avoids (s : Bool) (t : unitInterval) (r : ℝ) (hr : 0 ≤ r) :
    (r : ℂ) * (meridian s t).val ≠ kept s := by
  have h := mul_nonneg hr (meridian_re_nonneg t)
  intro he
  have h' := congrArg Complex.re he
  cases s
  · change ((r : ℂ) * Complex.cos (angle t)).re = (-1 : ℂ).re at h'
    simp at h'; linarith
  · change ((r : ℂ) * Complex.cos (P - angle t)).re = (1 : ℂ).re at h'
    rw [Complex.cos_pi_sub] at h'
    simp at h'; linarith

private theorem filled_meridian_null (s : Bool) :
    ((meridian s).map (fill s).continuous).Homotopic (Path.refl (fill s origin)) := by
  refine ⟨{ toFun := fun z ↦ ⟨_, scaled_avoids s z.2 (1 - (z.1 : ℝ)) (sub_nonneg.mpr z.1.2.2)⟩
            continuous_toFun := Continuous.subtype_mk ?_ _
            map_zero_left := fun t ↦ Subtype.ext (by
              change (((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * (meridian s t).val) = (meridian s t).val
              simp)
            map_one_left := fun t ↦ Subtype.ext (by simp [fill, origin])
            prop' := ?_ }⟩
  · have hm : Continuous (fun z : unitInterval × unitInterval ↦ (meridian s z.2).val) :=
      continuous_subtype_val.comp ((meridian s).continuous.comp continuous_snd)
    fun_prop
  · intro u t ht
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl <;>
      apply Subtype.ext <;> simp [fill, origin]
    · exact Or.inr (congrArg Subtype.val (meridian s).source)
    · exact Or.inr (congrArg Subtype.val (meridian s).target)

/-- Filling either puncture kills the commutator. -/
theorem commutator_null_after_fill (s : Bool) :
    (commutator.map (fill s).continuous).Homotopic (Path.refl (fill s origin)) := by
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr (filled_meridian_null s)
  simp only [Path.Homotopic.Quotient.mk_refl] at h
  simp only [commutator, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.mk_symm]
  cases s <;> rw [h] <;> simp

end
end Submission.Lib.MeridianLinks.PlaneMeridians
