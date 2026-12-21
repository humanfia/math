import Submission.Obl.k4_contact_regular_quadratic_reconstruction.PowerCalibration

namespace Submission.Obl.k4_contact_regular_quadratic_reconstruction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContactNormalization

noncomputable section

/-- The native jets on an arbitrary affine sheet have a fixed power budget
on every original witness law with a fixed power mass floor. -/
theorem MeshCalibration.affine_sheet_jet_power_budget {C : ℝ}
    (hcal : MeshCalibration C) (hC : 1 ≤ C)
    {N B H : ℝ} (hN : 2 ≤ N) (hCN : C ≤ N) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hvalue : 3 * H ≤ N ^ B)
    {Ω : Type*} [MeasurableSpace Ω] (σ : Measure Ω) [IsFiniteMeasure σ]
    (X : Ω → Fin 4 → ℝ) (hX : Measurable (fun p => X p ∘ Fin.castSucc))
    (L : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (hmass : ENNReal.ofReal (N ^ (-B)) ≤ σ univ)
    (hcap : ∀ q : Fin 3 → ℤ,
      σ {p | (fun i : Fin 3 =>
        ⌊X p i.castSucc / N ^ (-(calibrationPower C B + 1))⌋) = q} ≤
          ENNReal.ofReal (N ^ B * (N ^ (-(calibrationPower C B + 1))) ^ (3 : ℕ)))
    (htrace : ∀ᵐ p ∂σ,
      (∀ i : Fin 3, |X p i.castSucc| ≤ N ^ B) ∧
      |eval (X p) P| ≤ H ∧ |eval (X p) (pderiv (3 : Fin 4) P)| ≤ H ∧
      |eval (X p) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ H ∧
      |eval (X p) (affineBase L) - X p 3| ≤ 1) :
    (∀ e, |(affineSheetRestriction L P).coeff e| ≤ N ^ (calibrationPower C B + B)) ∧
    (∀ e, |(affineSheetRestriction L (pderiv (3 : Fin 4) P)).coeff e| ≤
      N ^ (calibrationPower C B + B)) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 1 ≤ N := by linarith only [hN]
  obtain ⟨hjet₀, hjet₁⟩ := hcal.affine_sheet_jet_coefficients σ X hX L P hP
    (Real.one_le_rpow hN1 (by linarith only [hB]))
    (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _) hH
    (Real.rpow_pos_of_pos hN0 _) (calibration_power_mesh_small hN hC hCN hB)
    hmass hcap htrace
  have hbudget : C * (1 + N ^ B) ^ C * (1 + N ^ B / N ^ (-B)) ^ (6 : ℕ) *
      (3 * H) ≤ N ^ (calibrationPower C B + B) := by
    calc
      _ ≤ N ^ calibrationPower C B * N ^ B :=
        mul_le_mul (calibration_loss_le_power hN hC hCN hB) hvalue (by positivity) (by positivity)
      _ = _ := (Real.rpow_add hN0 _ _).symm
  exact ⟨fun e => (hjet₀ e).trans hbudget, fun e => (hjet₁ e).trans hbudget⟩

end

end Submission.Obl.k4_contact_regular_quadratic_reconstruction
