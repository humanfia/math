import Submission.P2M.Context_86e59abfec484b2593899c89288f34b5
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_axis_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
                                                               
                                                         
                                                                            
                                                                   
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution {b : ℝ} (hb : 0 < b) (hbhalf : b < 1 / 2) :
    let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
    let U := complexCenteredEndpointMap (axisPoint b)
    let A₁ := complexifyPoint (axisPoint (-1 / 2))
    let A₂ := complexifyPoint (axisPoint (1 / 2))
    μ ∈ Set.Ioo 0 1 ∧
      A₁ ∈ complexEndpointFlipDomain (axisPoint b) ∧
      A₂ ∈ complexEndpointFlipDomain (axisPoint b) ∧
      U A₁ = A₁ ∧ U A₂ = A₂ ∧
      (∀ v : AffinePoint, fderiv ℂ U A₁ v = (-v.1, (μ : ℂ) * v.2)) ∧
      (∀ v : AffinePoint, fderiv ℂ U A₂ v = (-v.1, (μ : ℂ)⁻¹ * v.2)) := by
  dsimp only
  let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
  have hden : 0 < 1 + 2 * b := by linarith
  have hnum : 0 < 1 - 2 * b := by linarith
  have hμ : μ ∈ Set.Ioo 0 1 := by
    constructor
    · exact div_pos hnum hden
    · exact (div_lt_one hden).mpr (by linarith)
  have hlneg : -1 / 2 - b < 0 := by linarith
  have hrpos : 0 < 1 / 2 - b := by linarith
  have hl : axisPoint (-1 / 2) ∈ flipDomain (axisPoint b) := by
    change 0 < ‖axisPoint (-1 / 2) - axisPoint b‖ ∧
      ‖axisPoint (-1 / 2) - axisPoint b‖ < 1
    rw [(endpointFlip_axis_formulas (-1 / 2) b).1, abs_of_neg hlneg]
    constructor <;> linarith
  have hr : axisPoint (1 / 2) ∈ flipDomain (axisPoint b) := by
    change 0 < ‖axisPoint (1 / 2) - axisPoint b‖ ∧
      ‖axisPoint (1 / 2) - axisPoint b‖ < 1
    rw [(endpointFlip_axis_formulas (1 / 2) b).1, abs_of_pos hrpos]
    constructor <;> linarith
  have hderiv (x : ℝ) (hxb : x ≠ b) (v : AffinePoint) :
      fderiv ℂ (complexCenteredEndpointMap (axisPoint b))
        (complexifyPoint (axisPoint x)) v =
          (-v.1, (((|x - b| : ℝ) : ℂ)⁻¹ - 1) * v.2) := by
    have hd := complexEndpointFlip_axis_derivative hxb
    have hn := hd.1.hasFDerivAt.neg
    change fderiv ℂ (-complexEndpointFlip (axisPoint b))
      (complexifyPoint (axisPoint x)) v = _
    rw [hn.fderiv]
    change -(fderiv ℂ (complexEndpointFlip (axisPoint b))
      (complexifyPoint (axisPoint x)) v) = _
    rw [hd.2]
    ext <;> simp
    ring
  refine ⟨hμ, (complexEndpointFlip_real_compatibility hl).1,
    (complexEndpointFlip_real_compatibility hr).1, ?_, ?_, ?_, ?_⟩
  · change -complexEndpointFlip (axisPoint b) (complexifyPoint (axisPoint (-1 / 2))) = _
    rw [(complexEndpointFlip_real_compatibility hl).2,
      (endpointFlip_axis_formulas (-1 / 2) b).2.1 (by linarith)]
    ext <;> norm_num [complexifyPoint, axisPoint]
  · change -complexEndpointFlip (axisPoint b) (complexifyPoint (axisPoint (1 / 2))) = _
    rw [(complexEndpointFlip_real_compatibility hr).2,
      (endpointFlip_axis_formulas (1 / 2) b).2.2 (by linarith)]
    ext <;> norm_num [complexifyPoint, axisPoint]
  · intro v
    rw [hderiv (-1 / 2) (by linarith) v, abs_of_neg hlneg]
    have heq : ((-(-1 / 2 - b))⁻¹ - 1 : ℝ) = μ := by
      rw [show -(-1 / 2 - b) = (1 + 2 * b) / 2 by ring]
      dsimp [μ]
      field_simp
      ring
    have hc : (((-(-1 / 2 - b) : ℝ) : ℂ)⁻¹ - 1) = (μ : ℂ) := by
      exact_mod_cast heq
    rw [hc]
  · intro v
    rw [hderiv (1 / 2) (by linarith) v, abs_of_pos hrpos]
    have heq : ((1 / 2 - b)⁻¹ - 1 : ℝ) = μ⁻¹ := by
      dsimp [μ]
      field_simp
      ring
    have hc : (((1 / 2 - b : ℝ) : ℂ)⁻¹ - 1) = (μ : ℂ)⁻¹ := by
      exact_mod_cast heq
    rw [hc]

