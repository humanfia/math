import Submission.Obl.Root.MeasurableMatrixCalculus
import Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.Separation
import Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.MatrixLp

open MeasureTheory Filter
open scoped BigOperators Topology

namespace Submission.Obl.Root.MeasurableSeparation

open Submission.Obl.Entropy__two_eigenvalue_matrix_bridge
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses (MatrixLp)

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
local instance : MeasurableSpace (Matrix n n ℝ) := inferInstanceAs (MeasurableSpace (n → n → ℝ))
local instance : BorelSpace (Matrix n n ℝ) := inferInstanceAs (BorelSpace (n → n → ℝ))
variable {μ : Measure Ω}

/-- Closed spectral projectors remain measurable for merely measurable
Hermitian fields, by the accepted continuous ramp approximation. -/
theorem measurable_cut {A : Ω → Matrix n n ℝ} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j)) (t : ℝ) (i j : n) :
    Measurable (fun x => cfc (cut t) (A x) i j) := by
  have hm (k : ℕ) : Measurable (fun x => cfc (cutRamp t k) (A x) i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      (MeasurableMatrixCalculus.measurable_cfc hA hAm (continuous_cutRamp t k)))
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro x
  have heq : (fun k => cfc (cutRamp t k) (A x) i j) =ᶠ[atTop]
      (fun _ => cfc (cut t) (A x) i j) :=
    (cfc_cutRamp_eventually (hA x) t).mono fun k hk => congrArg (fun M : Matrix n n ℝ => M i j) hk
  exact tendsto_const_nhds.congr' heq.symm

theorem cut_memLp_top {A : Ω → Matrix n n ℝ} (hA : ∀ x, (A x).IsHermitian)
    (hAm : ∀ i j, Measurable (fun x => A x i j)) (t : ℝ) :
    MatrixLp μ ⊤ (fun x => cfc (cut t) (A x)) := by
  intro i j
  apply memLp_top_of_bound (measurable_cut hA hAm t i j).aestronglyMeasurable (Fintype.card n : ℝ)
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, mul_one] using cfc_entry_bound (hA x) (cut t) zero_le_one
    (fun _ => cut_abs_le _ _) i j

theorem iterComm_memLp {L Z : Ω → Matrix n n ℝ}
    (hL : MatrixLp μ ⊤ L) (hZ : MatrixLp μ 2 Z) (k : ℕ) :
    MatrixLp μ 2 (fun x => iterComm (L x) k (Z x)) := by
  induction k with
  | zero => exact hZ
  | succ k ih => exact (hL.mul ih).sub (ih.mul hL)

/-- The discontinuous spectral separation sum is integrable for bounded
measurable A and an L2 field Z. -/
theorem integrable_separation {A Z : Ω → Matrix n n ℝ}
    (hA : ∀ x, (A x).IsHermitian) (hAm : ∀ i j, Measurable (fun x => A x i j))
    {R : ℝ} (hAb : ∀ᵐ x ∂μ, ∀ i j, |A x i j| ≤ R)
    (hZ : MatrixLp μ 2 Z) {v : ℝ → ℝ} (hv : Continuous v) :
    Integrable (fun x => ∑ i, ∑ j,
      gapWeight v ((hA x).eigenvalues i) ((hA x).eigenvalues j) *
        (((hA x).eigenvectorUnitary : Matrix n n ℝ).transpose * Z x *
          (hA x).eigenvectorUnitary) i j ^ 2) μ := by
  have hL : MatrixLp μ ⊤ (fun x => cfc v (A x)) :=
    MeasurableMatrixCalculus.memLp_top_cfc hA hAm hAb hv
  have hI (k) := iterComm_memLp hL hZ k
  have hE (k) : Integrable (fun x => squareEnergy (iterComm (cfc v (A x)) k (Z x))) μ :=
    (hI k).integrable_squares
  have hP (t : ℝ) := cut_memLp_top (μ := μ) hA hAm t
  have hPE (t : ℝ) (k : ℕ) : Integrable (fun x => squareEnergy
      (cfc (cut t) (A x) * iterComm (cfc v (A x)) k (Z x) * cfc (cut t) (A x))) μ :=
    (((hP t).mul (t := 2) (hI k)).mul (t := 2) (hP t)).integrable_squares
  have hM : Integrable (fun x => momentEnergy (cfc v (A x)) (Z x)) μ :=
    ((hE 1).add ((hE 2).div_const 30)).add ((hE 3).div_const 1680)
  have hPM (t : ℝ) : Integrable (fun x =>
      projectedMomentEnergy (cfc (cut t) (A x)) (cfc v (A x)) (Z x)) μ :=
    ((hPE t 1).add ((hPE t 2).div_const 30)).add ((hPE t 3).div_const 1680)
  have hsep : Integrable (fun x => separationEnergy v (A x) (Z x)) μ :=
    (((hM.add ((hPM (-3)).const_mul (19/100))).add
      ((hPM (-2)).const_mul (19/100))).add ((hPM (-1)).const_mul (3/10))).div_const 16
  convert hsep using 1
  funext x
  exact (separationEnergy_eigenbasis (hA x) v (Z x)).symm

end Submission.Obl.Root.MeasurableSeparation
