import Submission.Obl.k4_contact_regular_quadratic_reconstruction.HomogeneousCalibration
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.FrozenCellCaps
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.AffineResidual

namespace Submission.Obl.k4_contact_regular_quadratic_reconstruction

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContactNormalization
open Submission.Obl.k4_stable_native_signal_oscillation
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

/-- The accepted frozen-cell bound applies to a shifted test and the
original native signal. Its numerator may contain an original velocity bin.
The two native base jets are exactly the ones calibrated by original mass. -/
theorem shifted_regular_native_cell_cap
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S T : Set Ω) (hST : S ⊆ T)
    (b : Ω → Fin 6 → ℝ) (time : Ω → ℝ)
    (L : Fin 4 → ℝ) (G P : MvPolynomial (Fin 4) ℝ)
    (hG : G.totalDegree ≤ 2) (hP : P.totalDegree ≤ 2)
    {K a A R δ : ℝ} (hK : 1 ≤ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hGγ : ∀ e, |(restrictBase G).coeff e| ≤ A)
    (hGβ : ∀ e, |(restrictBase (pderiv (3 : Fin 4) G)).coeff e| ≤ A)
    (hPγ : ∀ e, |(affineSheetRestriction L P).coeff e| ≤ A)
    (hPβ : ∀ e, |(affineSheetRestriction L (pderiv (3 : Fin 4) P)).coeff e| ≤ A)
    (hmesh : 216 * A * R ^ 2 * (1 + (1 : ℝ)) * δ ≤ a ∧
      216 * A * R ^ 2 * (1 + (1 : ℝ)) * δ ≤ (2 * K)⁻¹)
    (hbase : ∀ p ∈ S, ∀ i : Fin 3, |point (b p) (time p) i.castSucc| ≤ R)
    (hclose : ∀ p ∈ S, ∀ p' ∈ S, ∀ i : Fin 3,
      |point (b p') (time p') i.castSucc - point (b p) (time p) i.castSucc| ≤ δ)
    (hhidden : ∀ p ∈ S,
      |point (b p) (time p) 3 - eval (point (b p) (time p)) (affineBase L)| ≤ 1)
    (hfit : ∀ p ∈ S,
      |eval (point (residualCoeff L 1 (b p)) (time p)) G| ≤ K * a ∧
      K⁻¹ ≤ |eval (point (residualCoeff L 1 (b p)) (time p)) (pderiv (3 : Fin 4) G)|)
    (hfirst : ∀ p ∈ S, |eval (point (b p) (time p)) (pderiv (3 : Fin 4) P)| ≤ K)
    (hcurv : |curvature P (3 : Fin 4)| ≤ K)
    (cap : ENNReal)
    (hcap : ∀ j : ℤ, μ {p | p ∈ T ∧
      ⌊eval (point (b p) (time p)) P / a⌋ = j} ≤ cap) :
    μ S ≤ ENNReal.ofReal (320 * K ^ 3) * cap := by
  let base := fun p : Ω => point (b p) (time p) ∘ Fin.castSucc
  let hidden := fun p : Ω => point (b p) (time p) 3 -
    eval (point (b p) (time p)) (affineBase L)
  let native := fun p : Ω => eval (point (b p) (time p)) P
  let P' := Submission.Obl.k4_contact_fine_labels_from_coarse_cover.translatedTest L P
  have hid (p : Ω) : Fin.snoc (base p) (hidden p) =
      point (residualCoeff L 1 (b p)) (time p) :=
    (Submission.Obl.k4_contact_fine_labels_from_coarse_cover.point_residualCoeff_one
      L (b p) (time p)).symm
  have hev (p : Ω) : eval (Fin.snoc (base p) (hidden p)) P' = native p := by
    rw [hid]
    exact Submission.Obl.k4_contact_fine_labels_from_coarse_cover.eval_translatedTest_residual
      L P (b p) (time p)
  have hpd (p : Ω) : eval (Fin.snoc (base p) (hidden p)) (pderiv (3 : Fin 4) P') =
      eval (point (b p) (time p)) (pderiv (3 : Fin 4) P) := by
    rw [hid]
    exact Submission.Obl.k4_contact_fine_labels_from_coarse_cover.eval_pderiv_translatedTest_residual
      L P (b p) (time p)
  apply Submission.Obl.k4_contact_fine_labels_from_coarse_cover.original_frozen_cell_cap
    μ S T hST base hidden native G P' hG
    ((Submission.Obl.k4_contact_fine_labels_from_coarse_cover.translatedTest_degree L P).trans hP)
    hK ha ha1 hA hR hδ hδ1 (by norm_num : (0 : ℝ) ≤ 1) hGγ hGβ
  · simpa only [P', Submission.Obl.k4_contact_fine_labels_from_coarse_cover.restrictBase_translatedTest]
      using hPγ
  · simpa only [P', Submission.Obl.k4_contact_fine_labels_from_coarse_cover.restrictBase_pderiv_translatedTest]
      using hPβ
  · exact hmesh
  · exact hbase
  · exact hclose
  · exact hhidden
  · intro p hp
    simpa only [hid] using hfit p hp
  · intro p hp
    refine ⟨(hev p).symm, ?_⟩
    rw [hpd]
    exact hfirst p hp
  · simpa only [P', Submission.Obl.k4_contact_fine_labels_from_coarse_cover.curvature_translatedTest L P hP]
      using hcurv
  · exact hcap

end

end Submission.Obl.k4_contact_regular_quadratic_reconstruction
