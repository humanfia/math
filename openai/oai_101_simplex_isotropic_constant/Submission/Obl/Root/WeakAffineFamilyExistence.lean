import Submission.Obl.Root.WeakAffineFamily
import Submission.Obl.Root.GaussianRegularTransport
import Submission.Obl.Root.AffineContractionBounds

open Set MeasureTheory ProbabilityTheory
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential

variable {m : ℕ} [Nonempty (Fin m)]
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The entire weak affine transport family exists for every regular potential.
All transport regularity and contraction fields are conclusions of the proof. -/
theorem exists_weakAffineTransportFamily {V : E → ℝ} (hV : Regular V) :
    Nonempty (WeakAffineTransportFamily V) := by
  classical
  obtain ⟨c,C,hc,hcC,hbounds⟩ := uniform_hessian_bounds hV.1
  have hC : 0 < C := hc.trans_le hcC
  have hV2 : ContDiff ℝ 2 V :=
    hV.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  let W (p : NormalizationParameters m) :=
    AffinePotential.transform (normalizedPotential V p.1) (positiveMatrixEquiv p.2) 0
  let M (p : NormalizationParameters m) := ‖(positiveMatrixEquiv p.2 : E →L[ℝ] E)‖
  let N (p : NormalizationParameters m) := ‖((positiveMatrixEquiv p.2).symm : E →L[ℝ] E)‖
  have hM (p) : 0 < M p := (positiveMatrixEquiv p.2).norm_pos
  have hN (p) : 0 < N p := (positiveMatrixEquiv p.2).symm.norm_pos
  have hW (p) : Regular (W p) :=
    AffinePotential.regular_transform (InterpolationEntropy.regular_normalizedPotential hV p.1.property) _ _
  have hWb (p : NormalizationParameters m) : ∀ x v,
      c/(M p)^2*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ (W p)) x v v ∧
      fderiv ℝ (fderiv ℝ (W p)) x v v ≤ C*(N p)^2*‖v‖^2 := by
    have hU := InterpolationEntropy.regular_normalizedPotential hV p.1.property
    apply hessian_bounds_transform
      (hU.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))) hc hC.le (hM p)
    · intro x v
      simpa only [hessian_normalizedPotential hV2,hessian_potential hV2] using
        hbounds p.1 p.1.property x v
    · exact le_rfl
    · exact le_rfl
  have hex (p : NormalizationParameters m) := exists_bilipschitz_gaussian_transport (hW p)
    (div_pos hc (sq_pos_of_pos (hM p))) (mul_pos hC (sq_pos_of_pos (hN p))) (hWb p)
  choose φ e hcφ hφ he heinv hLip hLipinv hlaw hlawinv hmono using hex
  refine ⟨{
    potential := φ
    transport := e
    transport_eq := he
    contDiff := hφ
    convex := hcφ
    law := ?_
    lowerConstant := (4*Real.sqrt C)⁻¹
    upperConstant := 4/Real.sqrt c
    lower_pos := by positivity
    upper_nonneg := by positivity
    lipschitz := ?_
    strong_monotone := ?_ }⟩
  · intro p
    rw [← he p]
    simpa only [W,AffinePotential.density_transform] using hlaw p
  · intro p
    have hk : 4*Real.sqrt (1/(c/(M p)^2)) = (4/Real.sqrt c)*‖p.2.val‖ := by
      rw [one_div_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hM p).le]
      dsimp only [M]
      rw [positiveMatrixEquiv_norm]
      change 4*(‖p.2.val‖/Real.sqrt c) = (4/Real.sqrt c)*‖p.2.val‖
      ring
    simpa only [he p,hk] using hLip p
  · intro p r hr hP x y
    have hNr : N p ≤ r⁻¹ := positiveMatrixEquiv_symm_norm_le p.2 hr hP
    have hri : r ≤ (N p)⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ (hN p)).mpr
      have hh := (le_div_iff₀ hr).mp (show N p ≤ 1/r by simpa only [one_div] using hNr)
      nlinarith
    have hk : (4*Real.sqrt C)⁻¹*r ≤ (4*Real.sqrt (C*(N p)^2))⁻¹ := by
      rw [Real.sqrt_mul hC.le,Real.sqrt_sq (hN p).le]
      calc
        (4*Real.sqrt C)⁻¹*r ≤ (4*Real.sqrt C)⁻¹*(N p)⁻¹ :=
          mul_le_mul_of_nonneg_left hri (by positivity)
        _ = (4*(Real.sqrt C*N p))⁻¹ := by simp only [mul_inv_rev]; ring
    have hh := (mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x-y‖)).trans (hmono p x y)
    simpa only [he p] using hh

end Submission.Obl.Root
