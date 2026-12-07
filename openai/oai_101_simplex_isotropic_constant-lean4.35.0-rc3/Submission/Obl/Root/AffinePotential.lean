import Submission.Obl.Root.DensityLone

open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.AffinePotential

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

noncomputable def transform (V : E → ℝ) (L : E ≃L[ℝ] E) (b x : E) : ℝ :=
  V (L.symm (x - b)) + Real.log |LinearMap.det L.toLinearMap|

/-- The Hessian transforms by the inverse linear map in both directions. -/
theorem hessian_precomp {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (L : E ≃L[ℝ] E) (b x v : E) :
    fderiv ℝ (fderiv ℝ (fun y => V (L.symm (y - b)))) x v v =
      fderiv ℝ (fderiv ℝ V) (L.symm (x - b)) (L.symm v) (L.symm v) := by
  have hd := hV.differentiable (by norm_num)
  have hd2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have harg (y : E) : HasFDerivAt (fun z => L.symm (z - b))
      (L.symm : E →L[ℝ] E) y := by
    convert! L.symm.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const b) using 1
  have he : fderiv ℝ (fun y => V (L.symm (y - b))) =
      fun y => (fderiv ℝ V (L.symm (y - b))).comp (L.symm : E →L[ℝ] E) :=
    funext fun y => ((hd _).hasFDerivAt.comp y (harg y)).fderiv
  rw [he]
  have hh := (((ContinuousLinearMap.compL ℝ E E ℝ).flip (L.symm : E →L[ℝ] E)).hasFDerivAt.comp x
    ((hd2 _).hasFDerivAt.comp x (harg x))).fderiv
  convert! congrArg (fun A : E →L[ℝ] (E →L[ℝ] ℝ) => A v v) hh using 1


/-- The additive normalization constant does not change the transformed Hessian. -/
theorem hessian_transform {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    (L : E ≃L[ℝ] E) (b x v : E) :
    fderiv ℝ (fderiv ℝ (transform V L b)) x v v =
      fderiv ℝ (fderiv ℝ V) (L.symm (x - b)) (L.symm v) (L.symm v) := by
  have he : fderiv ℝ (transform V L b) =
      fderiv ℝ (fun y => V (L.symm (y - b))) :=
    funext fun y => fderiv_add_const _
  rw [he, hessian_precomp hV]

/-- Positive operator bounds give the exact affine scaling of Hessian bounds. -/
theorem hessian_bounds_precomp_exact {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    {c C M N : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hM : 0 < M)
    (hbounds : ∀ x v : E,
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ C * ‖v‖ ^ 2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (b x v : E) :
    c / M ^ 2 * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun y => V (L.symm (y - b)))) x v v ∧
      fderiv ℝ (fderiv ℝ (fun y => V (L.symm (y - b)))) x v v ≤
        C * N ^ 2 * ‖v‖ ^ 2 := by
  rw [hessian_precomp hV]
  have hn := (L : E →L[ℝ] E).le_opNorm (L.symm v)
  simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at hn
  have hn' : ‖v‖ ≤ M * ‖L.symm v‖ := by
    nlinarith [norm_nonneg (L.symm v),
      mul_le_mul_of_nonneg_right hL (norm_nonneg (L.symm v))]
  have hnsq := pow_le_pow_left₀ (norm_nonneg v) hn' 2
  have hlo : c / M ^ 2 * ‖v‖ ^ 2 ≤ c * ‖L.symm v‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hnsq hc.le]
  have hin := (L.symm : E →L[ℝ] E).le_opNorm v
  simp only [ContinuousLinearEquiv.coe_coe] at hin
  have hin' : ‖L.symm v‖ ≤ N * ‖v‖ := by
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hLi (norm_nonneg v)]
  have hisq := pow_le_pow_left₀ (norm_nonneg (L.symm v)) hin' 2
  have hhi : C * ‖L.symm v‖ ^ 2 ≤ C * N ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hisq (hc.le.trans hcC)]
  exact ⟨hlo.trans (hbounds _ _).1, (hbounds _ _).2.trans hhi⟩

/-- Exact Hessian scaling also holds after adding the density normalization. -/
theorem hessian_bounds_transform_exact {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    {c C M N : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hM : 0 < M)
    (hbounds : ∀ x v : E,
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ C * ‖v‖ ^ 2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (b x v : E) :
    c / M ^ 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (transform V L b)) x v v ∧
      fderiv ℝ (fderiv ℝ (transform V L b)) x v v ≤ C * N ^ 2 * ‖v‖ ^ 2 := by
  rw [hessian_transform hV]
  have hh := hessian_bounds_precomp_exact hV hc hcC hM hbounds L hL hLi b x v
  rwa [hessian_precomp hV] at hh

/-- Uniform operator bounds give uniform Hessian bounds for affine pullbacks. -/
theorem hessian_bounds_precomp {V : E → ℝ} (hV : ContDiff ℝ 2 V)
    {c C M N : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hbounds : ∀ x v : E,
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v ∧
      fderiv ℝ (fderiv ℝ V) x v v ≤ C * ‖v‖ ^ 2)
    (L : E ≃L[ℝ] E) (hL : ‖(L : E →L[ℝ] E)‖ ≤ M)
    (hLi : ‖(L.symm : E →L[ℝ] E)‖ ≤ N) (b x v : E) :
    c / (M + 1) ^ 2 * ‖v‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun y => V (L.symm (y - b)))) x v v ∧
      fderiv ℝ (fderiv ℝ (fun y => V (L.symm (y - b)))) x v v ≤
        C * (N + 1) ^ 2 * ‖v‖ ^ 2 := by
  rw [hessian_precomp hV]
  have hM : 0 ≤ M := (norm_nonneg _).trans hL
  have hn := (L : E →L[ℝ] E).le_opNorm (L.symm v)
  simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at hn
  have hn' : ‖v‖ ≤ (M + 1) * ‖L.symm v‖ := by
    nlinarith [norm_nonneg (L.symm v),
      mul_le_mul_of_nonneg_right hL (norm_nonneg (L.symm v))]
  have hnsq := pow_le_pow_left₀ (norm_nonneg v) hn' 2
  have hlo : c / (M + 1) ^ 2 * ‖v‖ ^ 2 ≤ c * ‖L.symm v‖ ^ 2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < M + 1))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hnsq hc.le]
  have hin := (L.symm : E →L[ℝ] E).le_opNorm v
  simp only [ContinuousLinearEquiv.coe_coe] at hin
  have hin' : ‖L.symm v‖ ≤ (N + 1) * ‖v‖ := by
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hLi (norm_nonneg v)]
  have hisq := pow_le_pow_left₀ (norm_nonneg (L.symm v)) hin' 2
  have hhi : C * ‖L.symm v‖ ^ 2 ≤ C * (N + 1) ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hisq (hc.le.trans hcC)]
  exact ⟨hlo.trans (hbounds _ _).1, (hbounds _ _).2.trans hhi⟩

theorem smoothPotential_precomp {V : E → ℝ} (hV : SmoothPotential V)
    (L : E ≃L[ℝ] E) (b : E) : SmoothPotential (fun x => V (L.symm (x - b))) := by
  obtain ⟨hVc, c, C, hc, hcC, hbounds⟩ := hV
  let a := c / (‖(L : E →L[ℝ] E)‖ + 1) ^ 2
  let B := C * (‖(L.symm : E →L[ℝ] E)‖ + 1) ^ 2
  have ha : 0 < a := div_pos hc (sq_pos_of_pos (by positivity))
  refine ⟨hVc.comp (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)),
    a, max a B, ha, le_max_left _ _, ?_⟩
  intro x v
  have hb := hessian_bounds_precomp
    (hVc.of_le (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
    hc hcC hbounds L le_rfl le_rfl b x v
  exact ⟨hb.1, hb.2.trans
    (mul_le_mul_of_nonneg_right (le_max_right a B) (sq_nonneg ‖v‖))⟩

theorem smoothPotential_transform {V : E → ℝ} (hV : SmoothPotential V)
    (L : E ≃L[ℝ] E) (b : E) : SmoothPotential (transform V L b) :=
  (smoothPotential_precomp hV L b).add_const _

theorem density_transform (V : E → ℝ) (L : E ≃L[ℝ] E) (b : E) :
    density (transform V L b) = affineDensity L b (density V) := by
  funext x
  exact (DensityLone.affineDensity_eq_exp_potential V L b x).symm

/-- Invertible affine transformations preserve all regularity and moment hypotheses. -/
theorem regular_transform {V : E → ℝ} (hV : Regular V)
    (L : E ≃L[ℝ] E) (b : E) : Regular (transform V L b) := by
  refine ⟨smoothPotential_transform hV.1 L b, ?_⟩
  rw [density_transform]
  refine ⟨integrable_affineDensity L b hV.2.1, ?_,
    integrable_second_affineDensity L b (fun x => (Real.exp_pos _).le) hV.2.1 hV.2.2.2.1,
    integrable_entropy_affineDensity L b hV.2.1 hV.2.2.2.2⟩
  rw [integral_affineDensity]
  exact hV.2.2.1

theorem regular_affinePotential {V : E → ℝ} (hV : Regular V)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (L : E ≃L[ℝ] E) (b : E) :
    Regular (DensityLone.affinePotential V θ L b) :=
  regular_transform (InterpolationEntropy.regular_normalizedPotential hV hθ) L b

end Submission.Obl.Root.AffinePotential
