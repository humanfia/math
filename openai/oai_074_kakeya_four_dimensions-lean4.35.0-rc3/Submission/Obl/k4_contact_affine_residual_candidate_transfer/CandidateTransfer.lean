import Submission.Obl.k4_contact_affine_residual_candidate_transfer.MeshCalibration

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open MeasureTheory MvPolynomial Set
open Submission.Lib.K4ContactNormalization

/-- The three bounds required on the entire original time block. -/
def FullFit (b : Fin 6 → ℝ) (I : Set ℝ) (Q : MvPolynomial (Fin 4) ℝ)
    (H a : ℝ) : Prop :=
  ∀ t ∈ I, |eval (point b t) Q| ≤ H * a ∧
    |eval (point b t) (pderiv 3 Q)| ≤ H ∧
    |eval (point b t) (pderiv 3 (pderiv 3 Q))| ≤ H / a

theorem FullFit.mono {b : Fin 6 → ℝ} {I : Set ℝ} {Q : MvPolynomial (Fin 4) ℝ}
    {H H' a : ℝ} (h : FullFit b I Q H a) (hHH' : H ≤ H') (ha : 0 < a) :
    FullFit b I Q H' a := by
  intro t ht
  obtain ⟨hv, hd, hdd⟩ := h t ht
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right hHH' ha.le), hd.trans hHH',
    hdd.trans (div_le_div_of_nonneg_right hHH' ha.le)⟩

/-- A subpower factor in affine accuracy is charged to the fitting allowance,
while the physical target width stays unchanged. -/
theorem FullFit.reduce_width {b : Fin 6 → ℝ} {I : Set ℝ}
    {Q : MvPolynomial (Fin 4) ℝ} {H J a : ℝ}
    (h : FullFit b I Q H (J * a)) (hH : 0 ≤ H) (hJ : 1 ≤ J) (ha : 0 < a) :
    FullFit b I Q (H * J) a := by
  have hHmul : H ≤ H * J := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ hH
  have haJ : a ≤ J * a := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ ha.le
  intro t ht
  obtain ⟨hv, hd, hdd⟩ := h t ht
  refine ⟨by simpa only [mul_assoc] using hv, hd.trans hHmul, ?_⟩
  exact hdd.trans ((div_le_div_of_nonneg_left hH ha haJ).trans
    (div_le_div_of_nonneg_right hHmul ha.le))

/-- Fine affine prediction produces the exact original quadratic fit. The
candidate is corrected using the original true test. -/
theorem corrected_fullFit (F : MvPolynomial (Fin 4) ℝ) (hF : F.totalDegree ≤ 2)
    (L : Fin 4 → ℝ) (b : Fin 6 → ℝ) (I : Set ℝ)
    {H J a c : ℝ} (hH : 0 ≤ H) (hJ : 1 ≤ J) (ha : 0 < a) (hc : 0 < c)
    (hca : J * c ≤ a) (hfit : FullFit b I F H a)
    (hclose : ∀ t ∈ I, |eval (point b t) (affineBase L) - point b t 3| ≤ J * c) :
    FullFit b I (baseCalibratedTest F (affineSheetRestriction L F)) (2 * H * J) c := by
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have h := affine_correction_full_fit L F hF b I ha (mul_pos hJ0 hc) hca hH hfit hclose
  exact FullFit.reduce_width h (mul_nonneg (by norm_num) hH) hJ hc

/-- The unchanged original mass of a successful fine predictor lies in the
original candidate event, including its original hidden-derivative threshold.
No normalization by successful-entry mass occurs here. -/
theorem correction_preserves_original_event_mass {α : Type*} [MeasurableSpace α]
    (ρ : Measure (α × ℝ)) (b : α → Fin 6 → ℝ) (B : Set α) (I : Set ℝ)
    (F : MvPolynomial (Fin 4) ℝ) (hF : F.totalDegree ≤ 2) (L : Fin 4 → ℝ)
    {H J a c H' threshold : ℝ} (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (ha : 0 < a) (hc : 0 < c) (hca : J * c ≤ a) (hH' : 2 * H * J ≤ H')
    (hfit : ∀ l ∈ B, FullFit (b l) I F H a)
    (hnondeg : ∀ᵐ p ∂ρ, p.1 ∈ B → p.2 ∈ I →
      threshold ≤ |eval (point (b p.1) p.2) (pderiv 3 F)|)
    (E : Set (α × ℝ))
    (hE : ∀ᵐ p ∂ρ, p ∈ E → p.1 ∈ B ∧ p.2 ∈ I ∧
      ∀ t ∈ I, |eval (point (b p.1) t) (affineBase L) - point (b p.1) t 3| ≤ J * c) :
    ρ E ≤ ρ {p | p.1 ∈ B ∧ p.2 ∈ I ∧
      FullFit (b p.1) I (baseCalibratedTest F (affineSheetRestriction L F)) H' c ∧
      threshold ≤ |eval (point (b p.1) p.2)
        (pderiv 3 (baseCalibratedTest F (affineSheetRestriction L F)))|} := by
  apply measure_mono_ae
  filter_upwards [hE, hnondeg] with p hp hn hpE
  obtain ⟨hpB, hpI, hpL⟩ := hp hpE
  refine ⟨hpB, hpI, ?_, ?_⟩
  · exact (corrected_fullFit F hF L (b p.1) I hH hJ ha hc hca
      (hfit p.1 hpB) hpL).mono hH' hc
  · simpa only [pderiv_baseCalibratedTest] using hn hpB hpI

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
