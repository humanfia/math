/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/TemplateDataBounds.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette
import Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripGeometryBudget

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open Set
open Submission.Lib.K4ChartLifting Submission.Lib.K4VelocityStrips
open scoped BigOperators RealInnerProductSpace

noncomputable section

theorem offset_le_of_codeRange {K U : ℝ} (hK : 1 ≤ K) (hU : 0 ≤ U)
    {c : ℤ × ℤ} (hc : c ∈ FiniteSlopePalette.codeRange K U) :
    |CoarsePlaneAssignments.offset K c| ≤ 3 + 2 * U := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hnorm := CoarsePlaneAssignments.one_le_norm_rawNormal K c
  have hnormp : 0 < ‖CoarsePlaneAssignments.rawNormal K c‖ := zero_lt_one.trans_le hnorm
  have hinv : ‖CoarsePlaneAssignments.rawNormal K c‖⁻¹ ≤ 1 := (inv_le_one₀ hnormp).mpr hnorm
  have hc2 := (Finset.mem_product.mp hc).2
  rw [Finset.mem_Icc] at hc2
  have hcabs : |(c.2 : ℝ)| ≤ (FiniteSlopePalette.codeRadius K U : ℝ) := by
    rw [abs_le]
    constructor
    · exact_mod_cast hc2.1
    · exact_mod_cast hc2.2
  have hR : (FiniteSlopePalette.codeRadius K U : ℝ) ≤ 2 * K * (1 + U) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * K * (1 + U))).le
  have hquot : (FiniteSlopePalette.codeRadius K U : ℝ) / K ≤ 3 + 2 * U := by
    apply (div_le_iff₀ hKp).mpr
    nlinarith
  calc
    _ = ‖CoarsePlaneAssignments.rawNormal K c‖⁻¹ * (|(c.2 : ℝ)| / K) := by
      rw [CoarsePlaneAssignments.offset, abs_mul, abs_inv, abs_norm, abs_div, abs_of_pos hKp]
    _ ≤ 1 * (|(c.2 : ℝ)| / K) := mul_le_mul_of_nonneg_right hinv (by positivity)
    _ ≤ (FiniteSlopePalette.codeRadius K U : ℝ) / K := by
      rw [one_mul]
      exact div_le_div_of_nonneg_right hcabs hKp.le
    _ ≤ _ := hquot

theorem ceil_one_add_le {U : ℝ} (hU : 0 ≤ U) : (⌈1 + U⌉₊ : ℝ) ≤ U + 2 := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 1 + U by linarith)
  linarith

/-- Actual slack costs at most a fixed quadratic power under one template
refinement. The radius may be arbitrarily small. -/
theorem local_frame_slack_bound {κ U K : ℝ} (hκ : 1 ≤ κ) (hU : 0 ≤ U)
    (hK : 1 ≤ K) (hUK : 2 * U ≤ K) :
    κ * (2 * (κ + (1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹)) ≤ 10 * κ ^ 2 := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hUquot : U / K ≤ 1 := (div_le_one hKp).mpr (by linarith)
  have hInv : K⁻¹ ≤ 1 := (inv_le_one₀ hKp).mpr hK
  have hwidth : (1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹ ≤ 4 := by
    calc
      _ ≤ (U + 3) * K⁻¹ := mul_le_mul_of_nonneg_right (by linarith [ceil_one_add_le hU]) (inv_nonneg.mpr hKp.le)
      _ = U / K + 3 * K⁻¹ := by ring
      _ ≤ 4 := by linarith
  nlinarith

/-- The local determinant multiplier is a small radius times only the
actual incoming chart slack. -/
theorem local_determinant_factor_bound {κ U K : ℝ} (hκ : 1 ≤ κ) (hU : 0 ≤ U)
    (hUκ : U ≤ 2 * κ) (hK : 0 < K) :
    κ * (1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹ ≤ 5 * κ ^ 2 * K⁻¹ := by
  have hh : κ * (1 + (⌈1 + U⌉₊ : ℝ)) ≤ 5 * κ ^ 2 := by
    have hc := ceil_one_add_le hU
    nlinarith
  exact mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hK.le)

theorem local_frame_entry_factor_bound {κ U K : ℝ} (hκ : 1 ≤ κ) (hU : 0 ≤ U)
    (hK : 1 ≤ K) (hUK : 2 * U ≤ K) :
    2 * (κ + (1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹ +
      κ⁻¹ + ((1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹)⁻¹) ≤ 2 * (κ + 5 + K) := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hwidth : (1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹ ≤ 4 := by
    have hUquot : U / K ≤ 1 := (div_le_one hKp).mpr (by linarith)
    have hInv : K⁻¹ ≤ 1 := (inv_le_one₀ hKp).mpr hK
    calc
      _ ≤ (U + 3) * K⁻¹ := mul_le_mul_of_nonneg_right (by linarith [ceil_one_add_le hU]) (inv_nonneg.mpr hKp.le)
      _ = U / K + 3 * K⁻¹ := by ring
      _ ≤ 4 := by linarith
  have hInvκ : κ⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hκ)).mpr hκ
  have hlast : ((1 + (⌈1 + U⌉₊ : ℝ)) * K⁻¹)⁻¹ ≤ K := by
    rw [mul_inv, inv_inv]
    have hi : (1 + (⌈1 + U⌉₊ : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hi hKp.le
  linarith

end

end Submission.Lib.K4PotentialStripAtlas
