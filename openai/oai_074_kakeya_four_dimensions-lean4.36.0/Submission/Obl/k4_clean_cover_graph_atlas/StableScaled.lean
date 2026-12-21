-- Adapted from this LOT tree, o173, session x0598, commit 73bbfb73,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/StableScaled.lean (namespace renamed).

import Submission.Obl.k4_clean_cover_graph_atlas.StableScale

namespace Submission.Obl.k4_clean_cover_graph_atlas

open MvPolynomial

/-- Stable normalized sheets retain the anchor derivative scale within a factor two,
while their fit estimate applies throughout the same real unit ball. -/
theorem exists_stable_scaled_sheet (h : stableSheets) :
    ∃ C : ℕ, 20 ≤ C ∧ ∀ A a_fit a : ℝ, 2 ≤ A → 0 < a_fit →
      ∀ b c : MvPolynomial (Fin 3) ℝ, b.totalDegree ≤ 1 → c.totalDegree ≤ 2 →
      (∀ e, |(b * b - MvPolynomial.C (4 * a) * c).coeff e| ≤ A) →
      |a| * a_fit ≤ A ^ (-20 : ℝ) →
      ∀ (u0 : Real3) (w0 : ℝ), ‖u0‖ ≤ A →
        |a * w0 ^ 2 + eval (fun j => u0 j) b * w0 + eval (fun j => u0 j) c| ≤ a_fit * A →
        A ^ (-1 : ℝ) ≤ |2 * a * w0 + eval (fun j => u0 j) b| →
        |2 * a * w0 + eval (fun j => u0 j) b| ≤ A →
        ∃ F : RealSheet 2, ∀ x : Real3, ‖x‖ ≤ 1 →
          let u := u0 + (A ^ (-(C : ℝ)) / 8) • x
          let w := (F.f (emb x)).re
          (a * w ^ 2 + eval (fun j => u j) b * w + eval (fun j => u j) c = 0) ∧
          |2 * a * w0 + eval (fun j => u0 j) b| / 2 ≤ |2 * a * w + eval (fun j => u j) b| ∧
          |2 * a * w + eval (fun j => u j) b| ≤ 2 * |2 * a * w0 + eval (fun j => u0 j) b| ∧
          0 < (2 * a * w + eval (fun j => u j) b) * (2 * a * w0 + eval (fun j => u0 j) b) ∧
          ∀ v : ℝ, |a * v ^ 2 + eval (fun j => u j) b * v + eval (fun j => u j) c| ≤ a_fit * A →
            0 < (2 * a * v + eval (fun j => u j) b) * (2 * a * w0 + eval (fun j => u0 j) b) →
            |v - w| ≤ a_fit * A ^ (C : ℝ) := by
  obtain ⟨C, hC, hstable⟩ := exists_stable_normalized_sheet h
  refine ⟨C, hC, ?_⟩
  intro A a_fit a hA ha_fit b c hb hc hcoeff ha u0 w0 hu0 hvalue hslo hshi
  obtain ⟨F, hF⟩ := hstable A a_fit a hA ha_fit b c hb hc hcoeff ha u0 w0 hu0 hvalue hslo hshi
  have hApos : 0 < A := by linarith
  have hAone : 1 ≤ A := by linarith
  let r := A ^ (-(C : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hApos _
  have hrle : r ≤ (A ^ 20)⁻¹ := by
    have hpow : A ^ (-20 : ℝ) = (A ^ 20)⁻¹ := by
      rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hApos.le, Real.rpow_natCast]
    rw [← hpow]
    have hCreal : (20 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    exact Real.rpow_le_rpow_of_exponent_le hAone (by linarith)
  refine ⟨F, ?_⟩
  intro x hx
  let u := u0 + (r / 8) • x
  let w := (F.f (emb x)).re
  obtain ⟨hroot, _, _, hsign, hfit⟩ := hF x hx
  have hu : ‖u - u0‖ < (A ^ 20)⁻¹ := by
    have he : ‖u - u0‖ = (r / 8) * ‖x‖ := by
      simp only [u, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r / 8)]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ r / 8)
    simp only [mul_one] at hh
    have hlt : r / 8 < r := by linarith
    exact (hh.trans_lt hlt).trans_le hrle
  obtain ⟨hlo, hhi⟩ := stable_root_derivative_scale hA b c hb hc hcoeff ha
    u0 u w0 w hu0 hu hvalue hslo hroot
  exact ⟨hroot, hlo, hhi, hsign, hfit⟩

end Submission.Obl.k4_clean_cover_graph_atlas
