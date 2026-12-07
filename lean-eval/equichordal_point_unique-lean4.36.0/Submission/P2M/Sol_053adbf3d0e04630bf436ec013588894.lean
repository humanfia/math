import Submission.P2M.Context_b64f708d83be473db238e774b6346b38
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Theorems.Thm_Geometry_Equichordal_complexSquaredRadius_flip
                                                               
                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

namespace Geometry.Equichordal

private theorem complex_sq_mem_slitPlane_of_re_pos {x : ℂ}
    (hx : 0 < x.re) : x ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : x.im = 0
  · left
    simp only [pow_two, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_pos hx hx
  · right
    simp only [pow_two, Complex.mul_im]
    intro h
    apply him
    have hprod : (2 * x.re) * x.im = 0 := by nlinarith only [h]
    exact (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (by norm_num) (ne_of_gt hx))

private theorem complexEndpointFlip_maps_domain {O : Plane} {z : AffinePoint}
    (hz : z ∈ complexEndpointFlipDomain O) :
    complexEndpointFlip O z ∈ complexEndpointFlipDomain O := by
  let r : ℂ := Complex.sqrt (complexSquaredRadius O z)
  have hr0 : 0 < r.re := hz.2.1
  have hr1 : r.re < 1 := hz.2.2
  have hs0 : 0 < (1 - r).re := by
    change 0 < 1 - r.re
    linarith
  have hq := complexSquaredRadius_flip (O := O) (z := z) hz.1
  have hsq : (r - 1) ^ 2 = (1 - r) ^ 2 := by ring
  have hslit : complexSquaredRadius O (complexEndpointFlip O z) ∈
      Complex.slitPlane := by
    rw [hq, hsq]
    exact complex_sq_mem_slitPlane_of_re_pos hs0
  have hsqrt : Complex.sqrt
      (complexSquaredRadius O (complexEndpointFlip O z)) = 1 - r := by
    rw [hq, hsq, Complex.sqrt]
    exact Complex.sq_cpow_two_inv hs0
  refine ⟨hslit, ?_, ?_⟩
  · rw [hsqrt]
    change 0 < 1 - r.re
    linarith
  · rw [hsqrt]
    change 1 - r.re < 1
    linarith

private theorem complexEndpointFlip_involutive_on_domain
    {O : Plane} {z : AffinePoint}
    (hz : z ∈ complexEndpointFlipDomain O) :
    complexEndpointFlip O (complexEndpointFlip O z) = z := by
  let q : ℂ := complexSquaredRadius O z
  let r : ℂ := Complex.sqrt q
  have hr0 : 0 < r.re := hz.2.1
  have hr1 : r.re < 1 := hz.2.2
  have hrne : r ≠ 0 := by
    intro hr
    rw [hr] at hr0
    exact (lt_self_iff_false 0).mp hr0
  have hsne : 1 - r ≠ 0 := by
    intro hs
    have : r = 1 := (sub_eq_zero.mp hs).symm
    rw [this] at hr1
    exact (lt_self_iff_false 1).mp hr1
  have hq := complexSquaredRadius_flip (O := O) (z := z) hz.1
  have hs0 : 0 < (1 - r).re := by
    change 0 < 1 - r.re
    linarith
  have hsq : (r - 1) ^ 2 = (1 - r) ^ 2 := by ring
  have hsqrt : Complex.sqrt
      (complexSquaredRadius O (complexEndpointFlip O z)) = 1 - r := by
    rw [hq, hsq, Complex.sqrt]
    exact Complex.sq_cpow_two_inv hs0
  have hdiff : complexEndpointFlip O z - complexifyPoint O =
      (1 - r⁻¹) • (z - complexifyPoint O) := by
    dsimp only [complexEndpointFlip, r, q]
    exact by module
  have hpoint : complexEndpointFlip O z =
      complexifyPoint O + (1 - r⁻¹) • (z - complexifyPoint O) := by
    exact (sub_eq_iff_eq_add.mp hdiff).trans (add_comm _ _)
  rw [complexEndpointFlip, hsqrt, hdiff, smul_smul, hpoint]
  have hscalar :
      (1 - r⁻¹) - (1 - r)⁻¹ * (1 - r⁻¹) = 1 := by
    field_simp [hrne, hsne]
    ring
  calc
    complexifyPoint O + (1 - r⁻¹) • (z - complexifyPoint O) -
          ((1 - r)⁻¹ * (1 - r⁻¹)) •
            (z - complexifyPoint O) =
        complexifyPoint O +
          ((1 - r⁻¹) - (1 - r)⁻¹ * (1 - r⁻¹)) •
            (z - complexifyPoint O) := by module
    _ = complexifyPoint O + (z - complexifyPoint O) := by
      rw [hscalar, one_smul]
    _ = z := by module

end Geometry.Equichordal

theorem _root_.P2M_Sol_053adbf3d0e04630bf436ec013588894.solution (O : Plane) :
    MapsTo (complexEndpointFlip O) (complexEndpointFlipDomain O) (complexEndpointFlipDomain O) ∧
      ∀ z ∈ complexEndpointFlipDomain O, complexEndpointFlip O (complexEndpointFlip O z) = z := by
  exact ⟨fun _ hz => complexEndpointFlip_maps_domain hz,
    fun _ hz => complexEndpointFlip_involutive_on_domain hz⟩

