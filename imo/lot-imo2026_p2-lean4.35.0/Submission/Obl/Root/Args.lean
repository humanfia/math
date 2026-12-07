import Mathlib
import ChallengeDeps

/-! Lemmas about `Complex.arg` used to extract directed angle information from unsigned
angle equalities. -/

namespace Submission.Obl.Root

open Complex
open scoped ComplexConjugate
open scoped RealInnerProductSpace

/-- `InnerProductGeometry.angle a b` (unoriented) is `|arg (a * conj b)|`. -/
lemma angle_eq_abs_arg_mul_conj {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    InnerProductGeometry.angle a b = |(a * conj b).arg| := by
  have hb' : conj b ≠ 0 := by intro h; exact hb (by simpa using congrArg conj h)
  have hbb : b * conj b = (Complex.normSq b : ℝ) := Complex.mul_conj b
  have hpos : (0:ℝ) < Complex.normSq b := Complex.normSq_pos.mpr hb
  rw [← Complex.angle_mul_right hb' a b, hbb]
  rw [Complex.angle_eq_abs_arg (mul_ne_zero ha hb') (by exact_mod_cast hpos.ne')]
  congr 1
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  rw [Complex.arg_mul_real (inv_pos.mpr hpos)]

/-- If two nonzero complex numbers have arguments of equal absolute value and their
imaginary parts have the same (nonzero) sign, then their arguments are equal. -/
lemma arg_eq_of_abs_arg_eq_of_im_same_sign {p q : ℂ}
    (habs : |p.arg| = |q.arg|)
    (hsign : (0 < p.im ∧ 0 < q.im) ∨ (p.im < 0 ∧ q.im < 0)) : p.arg = q.arg := by
  rcases abs_eq_abs.mp habs with h | h
  · exact h
  · exfalso
    have hp0 : p ≠ 0 := by rintro rfl; simp at hsign
    have hq0 : q ≠ 0 := by rintro rfl; simp at hsign
    have hq' : q.arg = -p.arg := by linarith
    have hsp : Real.sin p.arg = p.im / ‖p‖ := Complex.sin_arg p
    have hsq : Real.sin q.arg = q.im / ‖q‖ := Complex.sin_arg q
    have hpn : (0:ℝ) < ‖p‖ := norm_pos_iff.mpr hp0
    have hqn : (0:ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
    rcases hsign with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have h1 : 0 < Real.sin p.arg := by rw [hsp]; positivity
      have h2 : 0 < Real.sin q.arg := by rw [hsq]; positivity
      rw [hq', Real.sin_neg] at h2
      linarith
    · have h1 : Real.sin p.arg < 0 := by rw [hsp]; exact div_neg_of_neg_of_pos hp hpn
      have h2 : Real.sin q.arg < 0 := by rw [hsq]; exact div_neg_of_neg_of_pos hq hqn
      rw [hq', Real.sin_neg] at h2
      linarith

/-- If two nonzero complex numbers have arguments of equal absolute value and their
imaginary parts have opposite (nonzero) signs, then their arguments are opposite. -/
lemma arg_eq_neg_of_abs_arg_eq_of_im_opposite {p q : ℂ}
    (habs : |p.arg| = |q.arg|)
    (hsign : (0 < p.im ∧ q.im < 0) ∨ (p.im < 0 ∧ 0 < q.im)) : p.arg = -q.arg := by
  rcases abs_eq_abs.mp habs with h | h
  · exfalso
    have hp0 : p ≠ 0 := by rintro rfl; simp at hsign
    have hq0 : q ≠ 0 := by rintro rfl; simp at hsign
    have hsp : Real.sin p.arg = p.im / ‖p‖ := Complex.sin_arg p
    have hsq : Real.sin q.arg = q.im / ‖q‖ := Complex.sin_arg q
    have hpn : (0:ℝ) < ‖p‖ := norm_pos_iff.mpr hp0
    have hqn : (0:ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
    rcases hsign with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have h1 : 0 < Real.sin p.arg := by rw [hsp]; positivity
      have h2 : Real.sin q.arg < 0 := by rw [hsq]; exact div_neg_of_neg_of_pos hq hqn
      rw [← h] at h2
      linarith
    · have h1 : Real.sin p.arg < 0 := by rw [hsp]; exact div_neg_of_neg_of_pos hp hpn
      have h2 : 0 < Real.sin q.arg := by rw [hsq]; positivity
      rw [← h] at h2
      linarith
  · exact h

/-- If `angle a b = angle c b` and the oriented cross terms `Im (a * conj b)` and
`Im (c * conj b)` have the same nonzero sign, then `a` is a positive real multiple of `c`. -/
lemma exists_pos_real_mul_of_angle_eq_same_side {a b c d : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hang : InnerProductGeometry.angle a b = InnerProductGeometry.angle c d)
    (hsign : (0 < (a * conj b).im ∧ 0 < (c * conj d).im) ∨
             ((a * conj b).im < 0 ∧ (c * conj d).im < 0)) :
    ∃ m : ℝ, 0 < m ∧ a * conj b = m * (c * conj d) := by
  have hb' : conj b ≠ 0 := by intro h; exact hb (by simpa using congrArg conj h)
  have hd' : conj d ≠ 0 := by intro h; exact hd (by simpa using congrArg conj h)
  have hp : a * conj b ≠ 0 := mul_ne_zero ha hb'
  have hq : c * conj d ≠ 0 := mul_ne_zero hc hd'
  have habs : |(a * conj b).arg| = |(c * conj d).arg| := by
    rw [← angle_eq_abs_arg_mul_conj ha hb, ← angle_eq_abs_arg_mul_conj hc hd, hang]
  have harg : (a * conj b).arg = (c * conj d).arg :=
    arg_eq_of_abs_arg_eq_of_im_same_sign habs hsign
  have hmu : ((‖c * conj d‖ : ℂ) / (‖a * conj b‖ : ℂ)) * (a * conj b) = c * conj d :=
    (Complex.arg_eq_arg_iff hp hq).mp harg
  have h1 : (0:ℝ) < ‖a * conj b‖ := norm_pos_iff.mpr hp
  have h2 : (0:ℝ) < ‖c * conj d‖ := norm_pos_iff.mpr hq
  have hx : (‖a * conj b‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hy : (‖c * conj d‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hlam : ((‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ)) *
      ((‖c * conj d‖ : ℂ) / (‖a * conj b‖ : ℂ)) = 1 := by
    rw [div_mul_div_comm, mul_comm (‖c * conj d‖ : ℂ) (‖a * conj b‖ : ℂ),
      div_self (mul_ne_zero hx hy)]
  have hfinal : a * conj b = ((‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ)) * (c * conj d) := by
    calc a * conj b = 1 * (a * conj b) := by ring
      _ = (((‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ)) *
            ((‖c * conj d‖ : ℂ) / (‖a * conj b‖ : ℂ))) * (a * conj b) := by rw [hlam]
      _ = ((‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ)) *
            (((‖c * conj d‖ : ℂ) / (‖a * conj b‖ : ℂ)) * (a * conj b)) := by ring
      _ = ((‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ)) * (c * conj d) := by rw [hmu]
  refine ⟨‖a * conj b‖ / ‖c * conj d‖, div_pos h1 h2, ?_⟩
  have hcoe : ((‖a * conj b‖ / ‖c * conj d‖ : ℝ) : ℂ) =
      (‖a * conj b‖ : ℂ) / (‖c * conj d‖ : ℂ) := by push_cast; try ring
  rw [hcoe]
  exact hfinal

/-- If `angle a b = angle c d` and the oriented cross terms `Im (a * conj b)` and
`Im (c * conj d)` have opposite nonzero signs, then `a * conj b` is a positive real
multiple of the conjugate of `c * conj d`. -/
lemma exists_pos_real_mul_conj_of_angle_eq_opposite_side {a b c d : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hang : InnerProductGeometry.angle a b = InnerProductGeometry.angle c d)
    (hsign : (0 < (a * conj b).im ∧ (c * conj d).im < 0) ∨
             ((a * conj b).im < 0 ∧ 0 < (c * conj d).im)) :
    ∃ m : ℝ, 0 < m ∧ a * conj b = m * conj (c * conj d) := by
  have hb' : conj b ≠ 0 := by intro h; exact hb (by simpa using congrArg conj h)
  have hd' : conj d ≠ 0 := by intro h; exact hd (by simpa using congrArg conj h)
  have hp : a * conj b ≠ 0 := mul_ne_zero ha hb'
  have hq : c * conj d ≠ 0 := mul_ne_zero hc hd'
  have habs : |(a * conj b).arg| = |(c * conj d).arg| := by
    rw [← angle_eq_abs_arg_mul_conj ha hb, ← angle_eq_abs_arg_mul_conj hc hd, hang]
  have harg : (a * conj b).arg = -((c * conj d).arg) :=
    arg_eq_neg_of_abs_arg_eq_of_im_opposite habs hsign
  have hqne : (c * conj d).arg ≠ Real.pi := by
    intro hpi
    have h2 : (a * conj b).arg = -Real.pi := by rw [harg, hpi]; try ring
    have h3 := Complex.neg_pi_lt_arg (a * conj b)
    rw [h2] at h3
    linarith
  have harg' : (a * conj b).arg = (conj (c * conj d)).arg := by
    rw [Complex.arg_conj, if_neg hqne]; exact harg
  have hjam : conj (c * conj d) ≠ 0 := by
    intro h; exact hq (by simpa using congrArg conj h)
  have hmu : ((‖conj (c * conj d)‖ : ℂ) / (‖a * conj b‖ : ℂ)) * (a * conj b) =
      conj (c * conj d) :=
    (Complex.arg_eq_arg_iff hp hjam).mp harg'
  have h1 : (0:ℝ) < ‖a * conj b‖ := norm_pos_iff.mpr hp
  have h2 : (0:ℝ) < ‖conj (c * conj d)‖ := norm_pos_iff.mpr hjam
  have hx : (‖a * conj b‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hy : (‖conj (c * conj d)‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hlam : ((‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ)) *
      ((‖conj (c * conj d)‖ : ℂ) / (‖a * conj b‖ : ℂ)) = 1 := by
    rw [div_mul_div_comm, mul_comm (‖conj (c * conj d)‖ : ℂ) (‖a * conj b‖ : ℂ),
      div_self (mul_ne_zero hx hy)]
  have hfinal : a * conj b = ((‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ)) *
      conj (c * conj d) := by
    calc a * conj b = 1 * (a * conj b) := by ring
      _ = (((‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ)) *
            ((‖conj (c * conj d)‖ : ℂ) / (‖a * conj b‖ : ℂ))) * (a * conj b) := by rw [hlam]
      _ = ((‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ)) *
            (((‖conj (c * conj d)‖ : ℂ) / (‖a * conj b‖ : ℂ)) * (a * conj b)) := by ring
      _ = ((‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ)) * conj (c * conj d) := by rw [hmu]
  refine ⟨‖a * conj b‖ / ‖conj (c * conj d)‖, div_pos h1 h2, ?_⟩
  have hcoe : ((‖a * conj b‖ / ‖conj (c * conj d)‖ : ℝ) : ℂ) =
      (‖a * conj b‖ : ℂ) / (‖conj (c * conj d)‖ : ℂ) := by push_cast; try ring
  rw [hcoe]
  exact hfinal

/-- Conjugation preserves unoriented angles. -/
lemma angle_conj_conj (u v : ℂ) :
    InnerProductGeometry.angle (conj u) (conj v) = InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle]
  have h1 : inner ℝ (conj u) (conj v) = inner ℝ u v := by
    rw [Complex.inner, Complex.inner]
    simp [Complex.conj_conj, mul_comm]
  have h2 : ‖conj u‖ = ‖u‖ := norm_conj u
  have h3 : ‖conj v‖ = ‖v‖ := norm_conj v
  rw [h1, h2, h3]

end Submission.Obl.Root
