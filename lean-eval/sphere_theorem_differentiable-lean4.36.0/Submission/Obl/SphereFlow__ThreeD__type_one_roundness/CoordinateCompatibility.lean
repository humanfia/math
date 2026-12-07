import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CurvatureIndexAlgebra
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordinateVariation

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation preserves symmetry of a field of bilinear maps. -/
theorem fderiv_symmetric_bilinear
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : F → F →L[ℝ] F →L[ℝ] V} {x : F}
    (hB : HasFDerivAt B (fderiv ℝ B x) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ v w, B y v w = B y w v) (u v w : F) :
    fderiv ℝ B x u v w = fderiv ℝ B x u w v := by
  have h₁ := (hB.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have h₂ := (hB.clm_apply (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const v x)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (hsym.mono (fun y hy => hy v w)))
  have h := DFunLike.congr_fun he u
  simpa using h

/-- The differentiated metric-compatibility identity in a coordinate chart. -/
theorem fderiv_metric_compatibility
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    {Γ : F → F →L[ℝ] F →L[ℝ] F} {x : F}
    (hG : HasFDerivAt G (fderiv ℝ G x) x)
    (hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) x) x)
    (hΓ : HasFDerivAt Γ (fderiv ℝ Γ x) x)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v w,
      fderiv ℝ G y u v w = G y (Γ y u v) w + G y v (Γ y u w))
    (u v w z : F) :
    fderiv ℝ (fderiv ℝ G) x u v w z =
      fderiv ℝ G x u (Γ x v w) z + G x (fderiv ℝ Γ x u v w) z +
        fderiv ℝ G x u w (Γ x v z) + G x w (fderiv ℝ Γ x u v z) := by
  have hleft := ((hD.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).clm_apply (hasFDerivAt_const z x)
  have hΓw := (hΓ.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have hΓz := (hΓ.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const z x)
  have hright := ((hG.clm_apply hΓw).clm_apply (hasFDerivAt_const z x)).add
    ((hG.clm_apply (hasFDerivAt_const w x)).clm_apply hΓz)
  have he := hleft.unique (hright.congr_of_eventuallyEq (hmetric.mono (fun y hy => hy v w z)))
  have h := DFunLike.congr_fun he u
  simp only [add_apply, zero_apply, map_zero, zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h
  linarith


/-- The pointwise second-variation identity for a C² metric and a differentiable,
torsion-free compatible coordinate connection. -/
theorem second_density_eq_index_at
    {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    {Γ : F → F →L[ℝ] F →L[ℝ] F} {x : F}
    (hG : ContDiffAt ℝ 2 G x)
    (hΓ : HasFDerivAt Γ (fderiv ℝ Γ x) x)
    (hgs : ∀ u v, G x u v = G x v u)
    (hΓs : ∀ᶠ y in 𝓝 x, ∀ u v, Γ y u v = Γ y v u)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v w,
      fderiv ℝ G y u v w = G y (Γ y u v) w + G y v (Γ y u w))
    (T J W B C : F) :
    secondDensity G x T J W B C =
      2 * (G x (W + Γ x T J) (W + Γ x T J) -
        G x (coordinateCurvature (Γ x) (fderiv ℝ Γ x) J T T) J) +
      2 * G x (C + fderiv ℝ Γ x T J J + Γ x W J + Γ x J W +
        Γ x T (B + Γ x J J)) T := by
  have hGd := (hG.differentiableAt (by decide)).hasFDerivAt
  have hDd := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
  have hs : ∀ u v w z,
      fderiv ℝ (fderiv ℝ G) x u v w z = fderiv ℝ (fderiv ℝ G) x v u w z := by
    intro u v w z
    exact DFunLike.congr_fun (DFunLike.congr_fun
      ((hG.isSymmSndFDerivAt (by norm_num)) u v) w) z
  exact second_density_eq_index_add_boundary (G x) (fderiv ℝ G x)
    (fderiv ℝ (fderiv ℝ G) x) (Γ x) (fderiv ℝ Γ x) hgs hΓs.self_of_nhds
    (fderiv_symmetric_bilinear hΓ hΓs) hmetric.self_of_nhds
    (fderiv_metric_compatibility hGd hDd hΓ hmetric) hs T J W B C

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
