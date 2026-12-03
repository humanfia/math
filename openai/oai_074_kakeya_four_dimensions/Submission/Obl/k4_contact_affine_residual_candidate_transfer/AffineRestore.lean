import Submission.Obl.k4_contact_affine_residual_candidate_transfer.OriginalCorrection
import Submission.Obl.k4_contact_affine_residual_candidate_transfer.CandidateTransfer

namespace Submission.Obl.k4_contact_affine_residual_candidate_transfer

open Set MeasureTheory Filter MvPolynomial
open Submission.Lib.K4ContactNormalization
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_critical_switching_state_preparation

/-- A fine affine predictor on an original source gives the complete original
quadratic certificate. Its coefficient exponent is fixed before choosing
the source, its true test, its predictor or its fitting allowance. -/
theorem original_quadratic_of_fine_affine (hmesh : MeshCalibration)
    {α : Type} [MeasurableSpace α] (D : Data α) (p : Parameters D)
    (h1 : D.Basic) (h2 : D.Caps) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ k in atTop,
      ∀ (F : MvPolynomial (Fin 4) ℝ) (L : Fin 4 → ℝ) (A : Set α) (I : Set ℝ)
        (E : Set (α × ℝ)) (a c J H threshold : ℝ),
      F.totalDegree ≤ 2 → MeasurableSet E →
      ENNReal.ofReal (D.N k ^ (-B)) ≤ D.ρ k E →
      0 < a → a ≤ 1 → 0 < c → 1 ≤ J → J * c ≤ a → 2 * D.K k * J ≤ H →
      (∀ l ∈ A, D.fit k (D.K k) a F l I) →
      (∀ᵐ x ∂D.ρ k, x.1 ∈ A → x.2 ∈ I →
        threshold ≤ |eval (D.x k x.1 x.2) (pderiv 3 F)|) →
      (∀ x ∈ E, x.1 ∈ A ∧ x.2 ∈ I ∧ ∀ t ∈ I,
        |eval (D.x k x.1 t) (affineBase L) - (D.x k x.1 t) 3| ≤ J * c) →
      ∃ Q : MvPolynomial (Fin 4) ℝ, Q.totalDegree ≤ 2 ∧
        (∀ e, |Q.coeff e| ≤ D.N k ^ R * (1 + coeffL1 F + coeffL1 (D.P k)) ^ R) ∧
        pderiv 3 Q = pderiv 3 F ∧ pderiv 3 (pderiv 3 Q) = pderiv 3 (pderiv 3 F) ∧
        D.ρ k E ≤ D.ρ k {x | x.1 ∈ A ∧ x.2 ∈ I ∧ D.fit k H c Q x.1 I ∧
          threshold ≤ |eval (D.x k x.1 x.2) (pderiv 3 Q)|} := by
  obtain ⟨R, hR, hcoef⟩ := original_correction_uniform_coefficients hmesh D p h1 h2 hB
  refine ⟨R, hR, ?_⟩
  filter_upwards [hcoef] with k hk
  intro F L A I E a c J H threshold hF hE hmass ha ha₁ hc hJ hca hH hfit hnondeg hsource
  let τ := (D.ρ k).restrict E
  have hτ : τ ≤ D.μ k := Measure.restrict_le_self.trans (h1 k).2.2.2.2.1
  have hτmass : ENNReal.ofReal (D.N k ^ (-B)) ≤ τ univ := by
    simpa only [τ, Measure.restrict_apply_univ] using hmass
  have htrace : ∀ᵐ x ∂τ, |eval (D.x k x.1 x.2) F| ≤ D.K k * a ∧
      |eval (D.x k x.1 x.2) (pderiv 3 F)| ≤ D.K k ∧
      |eval (D.x k x.1 x.2) (pderiv 3 (pderiv 3 F))| ≤ D.K k / a ∧
      |eval (D.x k x.1 x.2) (affineBase L) - (D.x k x.1 x.2) 3| ≤ a := by
    filter_upwards [ae_restrict_mem hE] with x hx
    obtain ⟨hxA, hxI, hxL⟩ := hsource x hx
    obtain ⟨hf, hd, hdd⟩ := hfit x.1 hxA x.2 hxI
    exact ⟨hf, hd, hdd, (hxL x.2 hxI).trans hca⟩
  obtain ⟨hdeg, hcoeff, hd, hdd⟩ := hk τ hτ hτmass F L a hF ha ha₁ htrace
  refine ⟨baseCalibratedTest F (affineSheetRestriction L F), hdeg, hcoeff, hd, hdd, ?_⟩
  have hK : 0 ≤ D.K k := (by norm_num : (0 : ℝ) ≤ 1).trans (p.subpower.1 k)
  exact correction_preserves_original_event_mass (D.ρ k) (D.b k) A I F hF L hK hJ
    ha hc hca hH hfit hnondeg (E := E) (Filter.Eventually.of_forall hsource)

end Submission.Obl.k4_contact_affine_residual_candidate_transfer
