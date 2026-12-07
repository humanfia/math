import Submission.Obl.br3_fixed_shape_cap_standardization.Geometry
import Submission.Obl.br3_fixed_shape_cap_standardization.Estimates
import Submission.Obl.br3_fixed_shape_cap_standardization.Information

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

set_option linter.unusedVariables false

/-- The cap bound in the frozen statement, with the four inequalities in their original order. -/
def CapMassBound {n : ℕ} (e γ L : ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ) (h : ℝ) : Prop :=
  ∀ B A : ℝ, ∀ R Z W : ℂ, 0 ≤ B → B ≤ A → A ≤ L → ‖R‖ = 1 →
    ∑ i ∈ univ.filter (fun i =>
      |((V i - Z) * R).re| ≤ e ^ B ∧ |((V i - Z) * R).im| ≤ e ^ A ∧
      |((A₀ i - W) * R).re| ≤ e ^ B ∧ |((A₀ i - W) * R).im| ≤ e ^ A), μ i ≤
      e ^ ((1 + γ) * B + (1 - γ) * A - h)

theorem precision_log {e : ℝ} (he : 0 < e) (t : ℝ) :
    Real.log (1 / e ^ t) = t * Real.log (1 / e) := by
  simp only [one_div, Real.log_inv, Real.log_rpow he]
  ring

theorem scale_width {e : ℝ} (he : 0 < e) (B t U : ℝ) :
    e ^ B * (e ^ t) ^ U = e ^ (B + t * U) := by
  rw [← Real.rpow_mul he.le, Real.rpow_add he]

theorem scale_shape_widths {e t : ℝ} (he : 0 < e) (ht : t ≠ 0) (B A : ℝ) :
    e ^ B * (e ^ t) ^ ((A - B) / t) = e ^ A ∧
    e ^ B * (e ^ t) ^ ((A - B) / t + 1) = e ^ (A + t) := by
  rw [scale_width he, scale_width he]
  constructor <;> congr 1 <;> field_simp <;> ring

theorem scale_level {e t lam : ℝ} (he : 0 < e) (he1 : e < 1)
    (ht : t ≠ 0) (hlam : 0 < lam) (γ B h U W : ℝ) :
    (e ^ t) ^ ((1 + γ) * U + (1 - γ) * W -
        (h - 2 * B + Real.log (1 / lam) / Real.log (1 / e)) / t) =
      e ^ ((1 + γ) * (B + t * U) + (1 - γ) * (B + t * W) - h) / lam := by
  have heLog : Real.log e ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one he he1.ne
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos he t), Real.log_rpow he,
    Real.rpow_def_of_pos he]
  conv_rhs => rw [← Real.exp_log hlam, ← Real.exp_sub]
  congr 1
  simp only [one_div, Real.log_inv]
  field_simp
  <;> ring

theorem rescale_center {s : ℝ} (hs : s ≠ 0) (o z : ℂ) :
    rescale s o (o + s • z) = z := by
  simp [rescale, smul_smul, hs]

/-- Global cap bounds pull back to a conditional cell with the exact entropy correction. -/
theorem capMassBound_localize {n : ℕ} {e t γ B A L h lam : ℝ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 < t) (hlam : 0 < lam)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hAL : A + t ≤ L)
    (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ) (P : Fin n → Prop) [DecidablePred P]
    (v₀ a₀ : ℂ) (hμ : ∀ i, 0 ≤ μ i) (hroot : CapMassBound e γ L μ V A₀ h) :
    CapMassBound (e ^ t) γ (1 + (A - B) / t)
      (fun i => if P i then μ i / lam else 0)
      (fun i => if P i then rescale (e ^ B) v₀ (V i) else 0)
      (fun i => if P i then rescale (e ^ B) a₀ (A₀ i) else 0)
      ((h - 2 * B + Real.log (1 / lam) / Real.log (1 / e)) / t) := by
  classical
  intro U W R Z X hU hUW hW hR
  let Z' := v₀ + e ^ B • Z
  let X' := a₀ + e ^ B • X
  have hs : 0 < e ^ B := Real.rpow_pos_of_pos he B
  have hdepth : B + t * W ≤ L := by
    have hh := mul_le_mul_of_nonneg_left hW ht.le
    have heq : B + t * (1 + (A - B) / t) = A + t := by field_simp; ring
    linarith
  have hcap := hroot (B + t * U) (B + t * W) R Z' X'
    (by positivity) (by nlinarith) hdepth hR
  have hpull (i : Fin n) (hi : P i)
      (hc :
        |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).re| ≤ (e ^ t) ^ U ∧
        |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).im| ≤ (e ^ t) ^ W ∧
        |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).re| ≤ (e ^ t) ^ U ∧
        |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).im| ≤ (e ^ t) ^ W) :
      |((V i - Z') * R).re| ≤ e ^ (B + t * U) ∧
      |((V i - Z') * R).im| ≤ e ^ (B + t * W) ∧
      |((A₀ i - X') * R).re| ≤ e ^ (B + t * U) ∧
      |((A₀ i - X') * R).im| ≤ e ^ (B + t * W) := by
    simp only [if_pos hi] at hc
    have hz : rescale (e ^ B) v₀ Z' = Z := rescale_center hs.ne' v₀ Z
    have hx : rescale (e ^ B) a₀ X' = X := rescale_center hs.ne' a₀ X
    have hv : InRectangle (rescale (e ^ B) v₀ (V i))
        (rescale (e ^ B) v₀ Z') R ((e ^ t) ^ U) ((e ^ t) ^ W) := by
      rw [hz]; exact ⟨hc.1, hc.2.1⟩
    have ha : InRectangle (rescale (e ^ B) a₀ (A₀ i))
        (rescale (e ^ B) a₀ X') R ((e ^ t) ^ U) ((e ^ t) ^ W) := by
      rw [hx]; exact ⟨hc.2.2.1, hc.2.2.2⟩
    have hv' := (rectangle_rescale_iff hs v₀ (V i) Z' R _ _).mp hv
    have ha' := (rectangle_rescale_iff hs a₀ (A₀ i) X' R _ _).mp ha
    simp only [scale_width he] at hv' ha'
    exact ⟨hv'.1, hv'.2, ha'.1, ha'.2⟩
  have hsum :
      (∑ i ∈ univ.filter (fun i =>
        |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).re| ≤ (e ^ t) ^ U ∧
        |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).im| ≤ (e ^ t) ^ W ∧
        |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).re| ≤ (e ^ t) ^ U ∧
        |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).im| ≤ (e ^ t) ^ W),
        (if P i then μ i / lam else 0)) ≤
      (∑ i ∈ univ.filter (fun i =>
        |((V i - Z') * R).re| ≤ e ^ (B + t * U) ∧
        |((V i - Z') * R).im| ≤ e ^ (B + t * W) ∧
        |((A₀ i - X') * R).re| ≤ e ^ (B + t * U) ∧
        |((A₀ i - X') * R).im| ≤ e ^ (B + t * W)), μ i) / lam := by
    rw [sum_div]
    rw [sum_filter, sum_filter]
    apply sum_le_sum
    intro i _
    have hμi := hμ i
    by_cases hi : P i
    · by_cases hc :
          |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).re| ≤ (e ^ t) ^ U ∧
          |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - Z) * R).im| ≤ (e ^ t) ^ W ∧
          |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).re| ≤ (e ^ t) ^ U ∧
          |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) - X) * R).im| ≤ (e ^ t) ^ W
      · rw [if_pos hc, if_pos hi, if_pos (hpull i hi hc)]
      · rw [if_neg hc]
        split_ifs <;> positivity
    · simp only [if_neg hi]
      split_ifs <;> positivity
  exact hsum.trans (by
    rw [scale_level he he1 ht.ne' hlam]
    exact div_le_div_of_nonneg_right hcap hlam.le)

end Submission.Obl.br3_fixed_shape_cap_standardization

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

/-- Apply the normalized theorem in one cell and clear its probability
and precision normalizations. -/
theorem local_cell_bound {n m : ℕ} {e t γ δ E B A L h : ℝ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hAL : A + t ≤ L) (hE : (A - B) / t ≤ E)
    (hunit : UnitCase γ δ E (e ^ t))
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (c : Fin m → ℝ) (r z w : Fin m → ℂ)
    (P : Fin n → Prop) [DecidablePred P] (v₀ a₀ : ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : ∀ i, μ i = ∑ j, p i j)
    (hnorm : ∀ i, P i → ‖rescale (e ^ B) v₀ (V i)‖ ≤ 2 ∧
      ‖rescale (e ^ B) a₀ (A₀ i)‖ ≤ 2)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B + t)) (e ^ (A + t)))
    (hroot : CapMassBound e γ L μ V A₀ h)
    (hlam : 0 < ∑ i, ∑ j, if P i then p i j else 0) :
    (∑ i, ∑ j, if P i then p i j else 0) * Real.log (1 / e) *
      ((1 + γ) * B + (1 - γ) * A - h - γ * t - δ * t) ≤
      logTransport (fun i j => if P i then p i j else 0)
        (fun i => if P i then μ i else 0)
        (fun j => ∑ i, if P i then p i j else 0) c := by
  classical
  let p₀ : Fin n → Fin m → ℝ := fun i j => if P i then p i j else 0
  let μ₀ : Fin n → ℝ := fun i => if P i then μ i else 0
  let ν₀ : Fin m → ℝ := fun j => ∑ i, p₀ i j
  let lam : ℝ := ∑ i, ∑ j, p₀ i j
  have hlam' : 0 < lam := hlam
  have hp₀ : ∀ i j, 0 ≤ p₀ i j := by
    intro i j
    dsimp [p₀]
    split_ifs
    · exact hp i j
    · exact le_rfl
  have hμ₀ : ∀ i, μ₀ i = ∑ j, p₀ i j := by
    intro i
    by_cases hi : P i <;> simp [p₀, μ₀, hi, hrow]
  have hμ : ∀ i, 0 ≤ μ i := fun i => by rw [hrow]; exact sum_nonneg (fun j _ => hp i j)
  have hnorm' : ∀ i,
      ‖(if P i then rescale (e ^ B) v₀ (V i) else 0)‖ ≤ 2 ∧
      ‖(if P i then rescale (e ^ B) a₀ (A₀ i) else 0)‖ ≤ 2 := by
    intro i
    by_cases hi : P i
    · simpa only [if_pos hi] using hnorm i hi
    · simp [hi]
  have hcomp' : ∀ i j, 0 < p₀ i j / lam →
      |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - rescale (e ^ B) v₀ (z j)) * r j).re| ≤ 1 ∧
      |(((if P i then rescale (e ^ B) v₀ (V i) else 0) - rescale (e ^ B) v₀ (z j)) * r j).im| ≤
        (e ^ t) ^ ((A - B) / t) ∧
      |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) +
        c j • (if P i then rescale (e ^ B) v₀ (V i) else 0) -
        rescale (e ^ B) (a₀ + c j • v₀) (w j)) * r j).re| ≤ e ^ t ∧
      |(((if P i then rescale (e ^ B) a₀ (A₀ i) else 0) +
        c j • (if P i then rescale (e ^ B) v₀ (V i) else 0) -
        rescale (e ^ B) (a₀ + c j • v₀) (w j)) * r j).im| ≤
        (e ^ t) ^ ((A - B) / t + 1) := by
    intro i j hij
    have hpij₀ : 0 < p₀ i j := (div_pos_iff_of_pos_right hlam').mp hij
    have hi : P i := by by_contra hn; simp [p₀, hn] at hpij₀
    have hpij : 0 < p i j := by simpa [p₀, hi] using hpij₀
    obtain ⟨hv, ha⟩ := hcompat i j hpij
    have hwidth := scale_shape_widths he ht.ne' B A
    have hv' : InRectangle (rescale (e ^ B) v₀ (V i))
        (rescale (e ^ B) v₀ (z j)) (r j) 1 ((e ^ t) ^ ((A - B) / t)) := by
      apply (rectangle_rescale_iff (Real.rpow_pos_of_pos he B) _ _ _ _ _ _).mpr
      simpa only [mul_one, hwidth.1] using hv
    have ha' : InRectangle (rescale (e ^ B) a₀ (A₀ i) + c j • rescale (e ^ B) v₀ (V i))
        (rescale (e ^ B) (a₀ + c j • v₀) (w j)) (r j) (e ^ t)
        ((e ^ t) ^ ((A - B) / t + 1)) := by
      apply (rectangle_rescale_transport_iff (Real.rpow_pos_of_pos he B) _ _ _ _ _ _ _ _ _).mpr
      simpa only [← Real.rpow_add he, hwidth.2] using ha
    simp only [if_pos hi]
    exact ⟨hv'.1, hv'.2, ha'.1, ha'.2⟩
  have hroot' := capMassBound_localize he he1 ht hlam' hB hBA hAL μ V A₀ P v₀ a₀ hμ hroot
  have hroot'' : CapMassBound (e ^ t) γ (1 + (A - B) / t)
      (fun i => μ₀ i / lam)
      (fun i => if P i then rescale (e ^ B) v₀ (V i) else 0)
      (fun i => if P i then rescale (e ^ B) a₀ (A₀ i) else 0)
      ((h - 2 * B + Real.log (1 / lam) / Real.log (1 / e)) / t) := by
    simpa only [μ₀, ite_div, zero_div] using hroot'
  have hlocal := hunit ((A - B) / t) (div_nonneg (sub_nonneg.mpr hBA) ht.le) hE
    n m (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam) (fun j => ν₀ j / lam)
    (fun i => if P i then rescale (e ^ B) v₀ (V i) else 0)
    (fun i => if P i then rescale (e ^ B) a₀ (A₀ i) else 0) c r
    (fun j => rescale (e ^ B) v₀ (z j))
    (fun j => rescale (e ^ B) (a₀ + c j • v₀) (w j))
    ((h - 2 * B + Real.log (1 / lam) / Real.log (1 / e)) / t)
    (fun i j => div_nonneg (hp₀ i j) hlam'.le)
    (by simp only [← sum_div]; exact div_self hlam'.ne')
    (fun i => by rw [← sum_div, ← hμ₀])
    (fun j => by rw [← sum_div]) hnorm' hc hsep hcomp' hroot''
  change (1 - γ) * ((A - B) / t) -
      logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
        (fun j => ν₀ j / lam) c / Real.log (1 / e ^ t) ≤ _ at hlocal
  have hinfo := logTransport_normalize p₀ μ₀ ν₀ c hp₀ hμ₀ (fun _ => rfl) hlam' rfl
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  rw [precision_log he] at hlocal
  have hloglam : Real.log (1 / lam) = -Real.log lam := by simp
  rw [hloglam] at hlocal
  have hh := mul_le_mul_of_nonneg_left hlocal
    (show 0 ≤ lam * (t * Real.log (1 / e)) by positivity)
  have hleft : lam * (t * Real.log (1 / e)) *
      ((1 - γ) * ((A - B) / t) -
        logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
          (fun j => ν₀ j / lam) c / (t * Real.log (1 / e))) =
      lam * Real.log (1 / e) * (1 - γ) * (A - B) -
        lam * logTransport (fun i j => p₀ i j / lam) (fun i => μ₀ i / lam)
          (fun j => ν₀ j / lam) c := by
    field_simp
    <;> ring
  have hright : lam * (t * Real.log (1 / e)) *
      ((h - 2 * B + -Real.log lam / Real.log (1 / e)) / t + γ + δ) =
      lam * Real.log (1 / e) * (h - 2 * B + γ * t + δ * t) - lam * Real.log lam := by
    field_simp
    <;> ring
  rw [hleft, hright] at hh
  change lam * Real.log (1 / e) * _ ≤ logTransport p₀ μ₀ ν₀ c
  nlinarith only [hh, hinfo]

end Submission.Obl.br3_fixed_shape_cap_standardization
