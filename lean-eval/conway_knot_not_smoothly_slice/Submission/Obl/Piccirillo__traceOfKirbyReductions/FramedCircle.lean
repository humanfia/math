import Submission.Obl.Piccirillo__traceOfKirbyReductions.ProjectedRadial

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric MeasureTheory LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing

noncomputable section

private theorem integral_angle_shift (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ 1/2) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ s : ℝ,
      (∫ y : ℝ, φ.normed volume y * Real.cos (s-y)) = a * Real.cos s ∧
      (∫ y : ℝ, φ.normed volume y * Real.sin (s-y)) = a * Real.sin s := by
  let k := φ.normed volume
  have int (f : ℝ → ℝ) (cf : Continuous f) : Integrable (fun y : ℝ => k y*f y) :=
    ((φ.contDiff_normed (n := ⊤)).continuous.mul cf).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  let a := ∫ y : ℝ, k y*Real.cos y
  have low : 1/2 ≤ a := by
    have cmp (y : ℝ) : k y*(1/2) ≤ k y * Real.cos y := by
      by_cases hy : k y = 0
      · simp [hy]
      have hin : y ∈ ball (0 : ℝ) φ.rOut := by rw [← φ.support_normed_eq (μ := volume)]; exact hy
      have bd := Real.abs_cos_sub_cos_le y 0
      rw [Real.cos_zero,sub_zero,abs_le] at bd
      have hh : |y| < φ.rOut := by simpa [mem_ball,Real.dist_eq] using hin
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
      linarith
    have ineq := integral_mono (φ.integrable_normed.mul_const (1/2)) (int _ Real.continuous_cos) cmp
    simpa [k,a,integral_mul_const,φ.integral_normed] using ineq
  have high : a ≤ 1 := by
    have ineq := integral_mono (int _ Real.continuous_cos) φ.integrable_normed
      (fun y => mul_le_of_le_one_right (φ.nonneg_normed _) (Real.cos_le_one y))
    simpa [a,k,φ.integral_normed] using ineq
  have odd : (∫ y : ℝ, k y*Real.sin y) = 0 := by
    have eq := integral_neg_eq_self (fun y : ℝ => k y*Real.sin y) volume
    simp only [k,φ.normed_neg,Real.sin_neg,mul_neg,integral_neg] at eq
    dsimp [k]; linarith
  refine ⟨a,⟨by linarith,high⟩,?_⟩
  intro s
  constructor
  · have eq (y : ℝ) : k y * Real.cos (s-y) =
        k y * Real.cos y * Real.cos s + k y * Real.sin y * Real.sin s := by rw [Real.cos_sub]; ring
    change (∫ y : ℝ, k y * Real.cos (s-y)) = _
    simp_rw [eq]
    rw [integral_add ((int _ Real.continuous_cos).mul_const _) ((int _ Real.continuous_sin).mul_const _),
      integral_mul_const,integral_mul_const,odd,zero_mul,add_zero]
  · have eq (y : ℝ) : k y * Real.sin (s-y) =
        k y * Real.cos y * Real.sin s - k y * Real.sin y * Real.cos s := by rw [Real.sin_sub]; ring
    change (∫ y : ℝ, k y * Real.sin (s-y)) = _
    simp_rw [eq]
    rw [integral_sub ((int _ Real.continuous_cos).mul_const _) ((int _ Real.continuous_sin).mul_const _),
      integral_mul_const,integral_mul_const,odd,zero_mul,sub_zero]

private theorem frame_formula (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) (k s : ℝ) :
    framedRadial F (fun _ => k) s = F 0 +
      (k*Real.cos s) • F.linear (1,0) + (k*Real.sin s) • F.linear (Complex.I,0) := by
  have eq : ((k • (Circle.exp s : ℂ),0) : ℂ × ℝ) =
      (k*Real.cos s) • ((1 : ℂ),(0 : ℝ)) + (k*Real.sin s) • (Complex.I,0) := by
    apply Prod.ext
    · apply Complex.ext <;>
        simp [Circle.coe_exp,-Complex.ofReal_sin,-Complex.ofReal_cos,
          Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    · simp
  have add (w : ℂ × ℝ) : F w = F.linear w + F 0 := by
    simpa using F.map_vadd (0 : ℂ × ℝ) w
  rw [framedRadial,eq,add,map_add,map_smul,map_smul]
  abel

/-- In any affine frame, centered convolution of the angular clock of a circle
gives another concentric circle, with the same angular clock. -/
theorem mollify_framed_circle (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {k : ℝ} (hk : 0 < k)
    (φ : ContDiffBump (0 : ℝ)) (hφ : φ.rOut ≤ 1/2) :
    ∃ k' ∈ Ioc (0 : ℝ) k, mollify φ (framedRadial F (fun _ => k)) =
      framedRadial F (fun _ => k') := by
  obtain ⟨a,⟨ha,ha'⟩,avg⟩ := integral_angle_shift φ hφ
  refine ⟨k*a,⟨mul_pos hk ha,mul_le_of_le_one_right hk.le ha'⟩,?_⟩
  funext s
  let W := φ.normed volume
  let X := F.linear ((1 : ℂ),(0 : ℝ))
  let Y := F.linear (Complex.I,(0 : ℝ))
  have int (f : ℝ → ℝ) (cf : Continuous f) : Integrable (fun y => W y*f (s-y)) :=
    ((φ.contDiff_normed (n := ⊤)).continuous.mul
      (cf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.mul_right
  have eq (y : ℝ) : W y • framedRadial F (fun _ => k) (s-y) = W y • F 0 +
      (W y * Real.cos (s-y)) • (k • X) + (W y * Real.sin (s-y)) • (k • Y) := by
    rw [frame_formula]
    simp only [smul_add,smul_smul,X,Y]
    simp only [mul_comm,mul_assoc]
  change (∫ y, W y • framedRadial F (fun _ => k) (s-y)) = _
  simp_rw [eq]
  have iC := (int _ Real.continuous_cos).smul_const (k • X)
  have iS := (int _ Real.continuous_sin).smul_const (k • Y)
  have i0 := (φ.integrable_normed (μ := volume)).smul_const (F 0)
  have i01 : Integrable (fun y => W y • F 0 + (W y * Real.cos (s-y)) • (k • X)) := i0.add iC
  dsimp only [W] at i01 iC iS ⊢
  rw [integral_add i01 iS,integral_add i0 iC,φ.integral_normed_smul volume,
    integral_smul_const,integral_smul_const,(avg s).1,(avg s).2,frame_formula]
  simp only [smul_smul,X,Y]
  simp only [mul_comm,mul_assoc]

theorem range_framed_circle (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {k : ℝ} (hk : 0 < k) :
    range (framedRadial F (fun _ => k)) = F '' horizontalCircle k := by
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨_,⟨rfl,?_⟩,rfl⟩
    simp [Prod.norm_def,Real.norm_of_nonneg hk.le,hk.le]
  · rintro ⟨⟨z,h⟩,⟨rfl,hn⟩,rfl⟩
    have nz : ‖z‖ = k := by simpa [Prod.norm_def] using hn
    let u : Circle := ⟨k⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),nz,inv_mul_cancel₀ hk.ne'])⟩
    obtain ⟨s,hs⟩ := Circle.exp_surjective u
    refine ⟨s,congrArg F (Prod.ext ?_ rfl)⟩
    change k • (Circle.exp s : ℂ) = z
    rw [hs]
    change k • (k⁻¹ • z) = z
    rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
