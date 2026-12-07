import Submission.P2M.Context_fb59e5064a9e43299b47a290dec0222c
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlipDerivative
                                                                         

open LeanEval.Geometry.Equichordal Geometry.Equichordal

namespace Geometry.Equichordal

private theorem sqrt_strictDerivative {q : ℂ} (hq : q ∈ Complex.slitPlane) :
    HasStrictDerivAt Complex.sqrt ((Complex.sqrt q)⁻¹ / 2) q := by
  convert Complex.hasStrictDerivAt_sqrt hq using 1
  rw [Complex.sqrt, neg_div, Complex.cpow_neg, one_div]

end Geometry.Equichordal

theorem _root_.P2M_Sol_48e005d7b48341579c898684caec9e87.solution {O : Plane} {z : AffinePoint}
    (hq : complexSquaredRadius O z ∈ Complex.slitPlane) :
    HasStrictFDerivAt (complexEndpointFlip O) (complexEndpointFlipDerivative O z) z := by
  let r : ℂ := Complex.sqrt (complexSquaredRadius O z)
  have hrne : r ≠ 0 := by
    intro h
    have hs : r ^ 2 = complexSquaredRadius O z := by
      exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
    rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hs
    exact Complex.slitPlane_ne_zero hq hs.symm
  have hqder : HasStrictFDerivAt (complexSquaredRadius O)
      ((2 : ℂ) • complexRadialLinearForm O z) z := by
    have hx := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := z)).sub_const (O 0 : ℂ)
    have hy := (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := z)).sub_const (O 1 : ℂ)
    change HasStrictFDerivAt (fun w : AffinePoint =>
      (w.1 - (O 0 : ℂ)) ^ 2 + (w.2 - (O 1 : ℂ)) ^ 2) _ z
    refine ((hx.pow 2).add (hy.pow 2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    simp [complexRadialLinearForm, two_smul, add_mul]
  have hsqrt := (sqrt_strictDerivative hq).comp_hasStrictFDerivAt z hqder
  have hinv := (hasStrictFDerivAt_inv' (𝕜 := ℂ) hrne).comp z hsqrt
  have hshift : HasStrictFDerivAt (fun w : AffinePoint => w - complexifyPoint O)
      (ContinuousLinearMap.id ℂ AffinePoint) z :=
    (hasStrictFDerivAt_id z).sub_const (complexifyPoint O)
  have hraw := (hasStrictFDerivAt_id (𝕜 := ℂ) z).sub (hinv.smul hshift)
  change HasStrictFDerivAt (fun w : AffinePoint =>
    w - (Complex.sqrt (complexSquaredRadius O w))⁻¹ • (w - complexifyPoint O))
      (complexEndpointFlipDerivative O z) z
  refine hraw.congr_fderiv ?_
  have hsqrtne : Complex.sqrt (complexSquaredRadius O z) ≠ 0 := hrne
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;>
    simp [complexEndpointFlipDerivative, complexRadialLinearForm,
      ContinuousLinearMap.mulLeftRight_apply, r, complexifyPoint] <;>
    field_simp [hsqrtne] <;> ring

