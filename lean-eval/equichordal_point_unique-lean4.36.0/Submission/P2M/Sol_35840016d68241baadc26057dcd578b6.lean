import Submission.P2M.Context_1caab2749c3349adb057c8c1bba0143e
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_hasStrictFDerivAt
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlipDerivative_eigenvalues
                                                         
                                                                              
                                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_35840016d68241baadc26057dcd578b6.solution {o x : ℝ} (hxo : x ≠ o) :
    DifferentiableAt ℂ (complexEndpointFlip (axisPoint o))
      (complexifyPoint (axisPoint x)) ∧
    ∀ v : AffinePoint,
      fderiv ℂ (complexEndpointFlip (axisPoint o))
        (complexifyPoint (axisPoint x)) v =
          (v.1, (1 - ((|x - o| : ℝ) : ℂ)⁻¹) * v.2) := by
  let O := axisPoint o
  let z := complexifyPoint (axisPoint x)
  let r : ℝ := |x - o|
  have hrpos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hxo)
  have hq : complexSquaredRadius O z = (r : ℂ) ^ 2 := by
    dsimp [O, z, r, complexSquaredRadius, complexifyPoint, axisPoint]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    simp
  have hslit : complexSquaredRadius O z ∈ Complex.slitPlane := by
    rw [hq, ← Complex.ofReal_pow, Complex.ofReal_mem_slitPlane]
    exact sq_pos_of_pos hrpos
  have hroot : Complex.sqrt (complexSquaredRadius O z) = (r : ℂ) := by
    rw [hq, Complex.sqrt]
    exact Complex.sq_cpow_two_inv (by exact_mod_cast hrpos)
  have hd := complexEndpointFlip_hasStrictFDerivAt hslit
  have hrne : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hqne : complexSquaredRadius O z ≠ 0 := by rw [hq]; exact pow_ne_zero _ hrne
  have heigen := complexEndpointFlipDerivative_eigenvalues hqne
  have hrad : z - complexifyPoint O = ((x - o : ℝ) : ℂ) • ((1, 0) : AffinePoint) := by
    ext <;> simp [O, z, complexifyPoint, axisPoint]
  have hhorizontal : complexEndpointFlipDerivative O z (1, 0) = (1, 0) := by
    have h := heigen.1
    rw [hrad, map_smul] at h
    have hne : ((x - o : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hxo
    exact (smul_right_injective _ hne) h
  have hvertical : complexEndpointFlipDerivative O z (0, 1) =
      (0, (1 - (r : ℂ)⁻¹)) := by
    have h := heigen.2 ((0, 1) : AffinePoint) (by
      simp [complexRadialLinearForm, O, z, complexifyPoint, axisPoint])
    rw [hroot] at h
    have hc : -(1 - (r : ℂ)) / (r : ℂ) = 1 - (r : ℂ)⁻¹ := by
      field_simp
      ring
    rw [hc] at h
    simpa using h
  refine ⟨hd.hasFDerivAt.differentiableAt, ?_⟩
  intro v
  change fderiv ℂ (complexEndpointFlip O) z v = _
  rw [hd.hasFDerivAt.fderiv]
  have hv : v = v.1 • ((1, 0) : AffinePoint) + v.2 • ((0, 1) : AffinePoint) := by
    ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hhorizontal, hvertical]
  ext <;> simp [r, mul_comm]

