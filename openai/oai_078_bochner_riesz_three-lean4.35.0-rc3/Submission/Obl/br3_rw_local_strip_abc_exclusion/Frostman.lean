import Submission.Obl.br3_rw_local_strip_abc_exclusion.Model

set_option autoImplicit false

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

open Finset

/-- A probability Frostman estimate extends above the unit radius. -/
theorem nc_above_unit {α : Type*} [DecidableEq α] (S : Finset α) (μ f : α → ℝ)
    {r s T : ℝ} (hμ : ∀ x ∈ S, 0 ≤ μ x) (hprob : (∑ x ∈ S, μ x) = 1)
    (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hnc : ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ x ∈ S.filter (fun x => |f x-z| ≤ R), μ x ≤ T * R ^ s)
    (z R : ℝ) (hrR : r ≤ R) :
    ∑ x ∈ S.filter (fun x => |f x-z| ≤ R), μ x ≤ T * R ^ s := by
  classical
  by_cases hR : R ≤ 1
  · exact hnc z R hrR hR
  have hR' : 1 ≤ R := (not_le.mp hR).le
  have hRpow : 1 ≤ R ^ s := Real.one_le_rpow hR' hs
  calc
    (∑ x ∈ S.filter (fun x => |f x-z| ≤ R), μ x) ≤ ∑ x ∈ S, μ x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hμ x hx)
    _ = 1 := hprob
    _ ≤ T * R ^ s := by nlinarith

/-- Frostman transfer from the anchor points to their cell endpoints. -/
theorem tagMass_nc {r h b : ℝ} (hr : 0 < r) (hr1 : r < 1) (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (Y : Finset E2) (μ : E2 → ℝ)
    (hμ : ∀ y ∈ Y, 0 ≤ μ y) (hprob : (∑ y ∈ Y, μ y) = 1)
    (hnc : ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ y ∈ Y.filter (fun y => |y 0-z| ≤ R), μ y ≤ r ^ (-5*h) * R ^ b) :
    ∀ z ρ : ℝ, r/10 ≤ ρ → ρ ≤ 1 →
      ∑ n ∈ (cellTags r Y).filter (fun n => |tagPos r false n-z| ≤ ρ), tagMass r μ Y n ≤
        100 * r ^ (-5*h) * ρ ^ b := by
  classical
  have hT : 1 ≤ r ^ (-5*h) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith)
  intro z ρ hρ hρ1
  have hρ0 : 0 < ρ := (div_pos hr (by norm_num : (0:ℝ)<10)).trans_le hρ
  have hnear := sum_tagMass_near_le hr false μ Y hμ z ρ
  simp only [Bool.false_eq_true, ↓reduceIte, hprob, div_one] at hnear
  have hnc' := nc_above_unit Y μ (fun y => y 0) hμ hprob hT hb hnc z (ρ+r) (by linarith)
  have hball : ρ+r ≤ 11*ρ := by linarith
  have hp : (ρ+r) ^ b ≤ 11 * ρ ^ b := by
    calc
      (ρ+r) ^ b ≤ (11*ρ) ^ b := Real.rpow_le_rpow (by positivity) hball hb
      _ = (11:ℝ) ^ b * ρ ^ b := Real.mul_rpow (by norm_num) hρ0.le
      _ ≤ 11 * ρ ^ b := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 11 by norm_num) hb1)
        (Real.rpow_nonneg hρ0.le _)
  have hpow : 0 ≤ r ^ (-5*h) := Real.rpow_nonneg hr.le _
  calc
    _ ≤ r ^ (-5*h) * (ρ+r) ^ b := hnear.trans hnc'
    _ ≤ r ^ (-5*h) * (11*ρ ^ b) := mul_le_mul_of_nonneg_left hp hpow
    _ ≤ 100 * r ^ (-5*h) * ρ ^ b := by
      nlinarith only [mul_nonneg hpow (Real.rpow_nonneg hρ0.le b)]

/-- Frostman transfer under the normalized nearby-direction change of coordinates. -/
theorem slopeMass_nc {r h g u : ℝ} (hr : 0 < r) (hr1 : r < 1) (hh : 0 ≤ h)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (K : Finset ℕ) (v ω : ℕ → ℝ)
    (hω : ∀ k ∈ K, 0 ≤ ω k) (hprob : (∑ k ∈ K, ω k) = 1)
    (hnc : ∀ z R : ℝ, r ≤ R → R ≤ 1 →
      ∑ k ∈ K.filter (fun k => |(u-v k)/r-z| ≤ R), ω k ≤ r ^ (-5*h) * R ^ g) :
    ∀ z ρ : ℝ, r/10 ≤ ρ → ρ ≤ 1 →
      ∑ k ∈ K.filter (fun k => |(u-v k)/(10*r)-z| ≤ ρ), ω k ≤
        100 * r ^ (-5*h) * ρ ^ g := by
  classical
  have hT : 1 ≤ r ^ (-5*h) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith)
  intro z ρ hρ hρ1
  have hρ0 : 0 < ρ := (div_pos hr (by norm_num : (0:ℝ)<10)).trans_le hρ
  have hnc' := nc_above_unit K ω (fun k => (u-v k)/r) hω hprob hT hg hnc
    (10*z) (10*ρ) (by linarith)
  have hfilter : K.filter (fun k => |(u-v k)/(10*r)-z| ≤ ρ) =
      K.filter (fun k => |(u-v k)/r-10*z| ≤ 10*ρ) := by
    apply filter_congr
    intro k hk
    have hid : (u-v k)/r-10*z = 10*((u-v k)/(10*r)-z) := by field_simp
    rw [hid, abs_mul, abs_of_pos (show (0:ℝ)<10 by norm_num)]
    constructor <;> intro h <;> linarith
  rw [hfilter]
  have hp : (10*ρ) ^ g ≤ 10 * ρ ^ g := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤10) hρ0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hρ0.le _)
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 10 by norm_num) hg1
  have hpow : 0 ≤ r ^ (-5*h) := Real.rpow_nonneg hr.le _
  calc
    _ ≤ r ^ (-5*h) * (10*ρ) ^ g := hnc'
    _ ≤ r ^ (-5*h) * (10*ρ ^ g) := mul_le_mul_of_nonneg_left hp hpow
    _ ≤ 100 * r ^ (-5*h) * ρ ^ g := by
      nlinarith only [mul_nonneg hpow (Real.rpow_nonneg hρ0.le g)]

end Submission.Obl.br3_rw_local_strip_abc_exclusion
