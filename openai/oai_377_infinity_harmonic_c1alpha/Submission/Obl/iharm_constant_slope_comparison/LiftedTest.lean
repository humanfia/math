import Submission.Obl.iharm_constant_slope_comparison.Frame

open Filter
open scoped Topology

namespace Submission.Obl.iharm_constant_slope_comparison

open Submission.Lib.IHarmCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def liftedQuadratic (c₀ c₁ c₂ : ℝ) (x : E) (t : ℝ) (z : E × ℝ) : ℝ :=
  c₀ + c₁ * (z.2 - t) + c₂ * (z.2 - t) ^ 2 + ‖z.1 - x‖ ^ 2 / (2 * (z.2 - t))

lemma liftedQuadratic_contDiffAt (c₀ c₁ c₂ : ℝ) (x : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) : ContDiffAt ℝ 2 (liftedQuadratic c₀ c₁ c₂ x t) z := by
  have hn : ContDiff ℝ 2 (fun w : E × ℝ => ‖w.1 - x‖ ^ 2) :=
    (contDiff_fst.sub contDiff_const).norm_sq ℝ
  unfold liftedQuadratic
  apply ContDiffAt.add
  · fun_prop
  · exact hn.contDiffAt.div (by fun_prop) (mul_ne_zero (by norm_num) hz)

lemma liftedQuadratic_direction (c₀ c₁ c₂ : ℝ) (x : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) :
    spaceTimeDirection (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t) z) =
      ((z.2 - t)⁻¹ • (z.1 - x), 1) := by
  have hcd := liftedQuadratic_contDiffAt c₀ c₁ c₂ x t z hz
  have hpull : fderiv ℝ (fun y : E => liftedQuadratic c₀ c₁ c₂ x t (y, z.2)) z.1 =
      (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ) := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
      Prod.eta] using fderiv_affine_comp (φ := liftedQuadratic c₀ c₁ c₂ x t)
      (ContinuousLinearMap.inl ℝ E ℝ) (0, z.2) z.1 (by
        simpa using hcd.differentiableAt (by norm_num))
  have hF := ((((hasFDerivAt_id (𝕜 := ℝ) z.1).sub_const x).norm_sq.mul_const
    (2 * (z.2 - t))⁻¹).const_add (c₀ + c₁ * (z.2 - t) + c₂ * (z.2 - t) ^ 2))
  simp only [id_eq, ContinuousLinearMap.comp_id] at hF
  have hrestrict : (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t) z).comp
      (ContinuousLinearMap.inl ℝ E ℝ) = (z.2 - t)⁻¹ • innerSL ℝ (z.1 - x) := by
    rw [← hpull]
    change fderiv ℝ (fun y : E => c₀ + c₁ * (z.2 - t) + c₂ * (z.2 - t) ^ 2 +
      ‖y - x‖ ^ 2 / (2 * (z.2 - t))) z.1 = _
    simp only [div_eq_mul_inv]
    rw [hF.fderiv]
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, one_div]
    field_simp
    <;> ring
  simp only [spaceTimeDirection, hrestrict, map_smul]
  rw [(show (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ (z.1 - x)) = z.1 - x from
    (InnerProductSpace.toDual ℝ E).symm_apply_apply (z.1 - x))]

lemma liftedQuadratic_line (c₀ c₁ c₂ : ℝ) (x : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) :
    let q := (z.2 - t)⁻¹ • (z.1 - x)
    (fun s : ℝ => liftedQuadratic c₀ c₁ c₂ x t (z + s • (q, 1))) =
      fun s : ℝ => c₀ + c₁ * (z.2 - t + s) + c₂ * (z.2 - t + s) ^ 2 +
        ‖q‖ ^ 2 / 2 * (z.2 - t + s) := by
  dsimp only
  let r := z.2 - t
  let q := r⁻¹ • (z.1 - x)
  have hq : r • q = z.1 - x := by simp [q, smul_smul, r, hz]
  funext s
  have hspace : (z + s • (q, (1 : ℝ))).1 - x = (r + s) • q := by
    dsimp only [Prod.fst_add, Prod.smul_fst]
    rw [add_smul, hq]
    abel
  have htime : (z + s • (q, (1 : ℝ))).2 - t = r + s := by
    dsimp [r]
    ring
  have hcost : ‖(z + s • (q, (1 : ℝ))).1 - x‖ ^ 2 /
      (2 * ((z + s • (q, (1 : ℝ))).2 - t)) = ‖q‖ ^ 2 / 2 * (r + s) := by
    rw [hspace, htime, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases hzero : r + s = 0
    · simp [hzero]
    · field_simp
      <;> ring
  change c₀ + c₁ * ((z + s • (q, (1 : ℝ))).2 - t) +
    c₂ * ((z + s • (q, (1 : ℝ))).2 - t) ^ 2 + _ = _
  rw [hcost, htime]

lemma liftedQuadratic_hessian (c₀ c₁ c₂ : ℝ) (x : E) (t : ℝ) (z : E × ℝ)
    (hz : z.2 - t ≠ 0) :
    fderiv ℝ (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t)) z
      (spaceTimeDirection (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t) z))
      (spaceTimeDirection (fderiv ℝ (liftedQuadratic c₀ c₁ c₂ x t) z)) = 2 * c₂ := by
  rw [liftedQuadratic_direction c₀ c₁ c₂ x t z hz]
  rw [← deriv2_affine_line z _ (liftedQuadratic_contDiffAt c₀ c₁ c₂ x t z hz)]
  rw [liftedQuadratic_line c₀ c₁ c₂ x t z hz]
  let r := z.2 - t
  let q := r⁻¹ • (z.1 - x)
  have hd (s : ℝ) : HasDerivAt
      (fun s : ℝ => c₀ + c₁ * (r + s) + c₂ * (r + s) ^ 2 + ‖q‖ ^ 2 / 2 * (r + s))
      (c₁ + 2 * c₂ * (r + s) + ‖q‖ ^ 2 / 2) s := by
    convert ((((hasDerivAt_id s).const_add r).const_mul c₁).const_add c₀ |>.add
      ((((hasDerivAt_id s).const_add r).pow 2).const_mul c₂) |>.add
      (((hasDerivAt_id s).const_add r).const_mul (‖q‖ ^ 2 / 2))) using 1
    · funext u
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  rw [show deriv (fun s : ℝ => c₀ + c₁ * (r + s) + c₂ * (r + s) ^ 2 +
      ‖q‖ ^ 2 / 2 * (r + s)) =
        (fun s => c₁ + 2 * c₂ * (r + s) + ‖q‖ ^ 2 / 2) from funext fun s => (hd s).deriv]
  convert (((hasDerivAt_id (0 : ℝ)).const_add r).const_mul (2 * c₂) |>.const_add c₁
    |>.add_const (‖q‖ ^ 2 / 2)).deriv using 1 <;> simp only [id_eq, mul_one]

end Submission.Obl.iharm_constant_slope_comparison
