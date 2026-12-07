import Submission.Obl.Piccirillo__traceOfKirbyReductions.ProjectedRadial

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Filter Metric Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__projectVertexStep
open Submission.Lib.ProjectedCurveSmoothing
open scoped Topology unitInterval NNReal

noncomputable section

/-- Distance to the triangular rim along the ray making angle a with the first axis. -/
def triangleRadius (s t a : ℝ) : ℝ := (triangleGauge s t (Circle.exp a,0))⁻¹

private theorem gauge_lipschitz (s t : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z : ℂ => triangleGauge s t (z,0)) := by
  let L₁ : ℂ →L[ℝ] ℝ := (-s⁻¹) • Complex.reCLM
  let L₂ : ℂ →L[ℝ] ℝ := (-t⁻¹) • Complex.imCLM
  let L₃ : ℂ →L[ℝ] ℝ := (1-s-t)⁻¹ • (Complex.reCLM+Complex.imCLM)
  have eq (z : ℂ) : triangleGauge s t (z,0) = max 0 (max (L₁ z) (max (L₂ z) (L₃ z))) := by
    simp only [triangleGauge,abs_zero,L₁,L₂,L₃,smul_apply,
      add_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
    simp only [div_eq_mul_inv,mul_neg,mul_comm]
  simp_rw [eq]
  exact ⟨_,(L₁.lipschitzWith.max (L₂.lipschitzWith.max L₃.lipschitzWith)).const_max 0⟩

theorem triangleRadius_bounds {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    ∃ b > 0, ∃ M ≥ b, ∃ K ≥ 0, (∀ a, triangleRadius s t a ∈ Icc b M) ∧
      ∀ u v, |triangleRadius s t v-triangleRadius s t u| ≤ K*|v-u| := by
  let g (z : Circle) := triangleGauge s t ((z : ℂ),0)
  have pos (z : Circle) : 0 < g z := triangleGauge_pos hs ht hst _ (fun h =>
    z.coe_ne_zero (congrArg Prod.fst h))
  have cont : Continuous g := (triangleGauge_continuous ..).comp
    (continuous_subtype_val.prodMk continuous_const)
  obtain ⟨lo,_,hlo⟩ := isCompact_univ.exists_isMinOn univ_nonempty cont.continuousOn
  obtain ⟨hi,_,hhi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  have lohi := hlo (mem_univ hi)
  obtain ⟨D,hD⟩ := gauge_lipschitz s t
  have hlow := pos lo
  refine ⟨(g hi)⁻¹,inv_pos.mpr (pos hi),(g lo)⁻¹,(inv_anti₀ (pos lo) lohi),
    (D:ℝ)*2/(g lo*g lo),by positivity,?_,?_⟩
  · intro a
    exact ⟨inv_anti₀ (pos _) (hhi (mem_univ _)),inv_anti₀ (pos _) (hlo (mem_univ _))⟩
  · intro u v
    let x := g (Circle.exp v)
    let y := g (Circle.exp u)
    have hx : 0 < x := pos _
    have hy : 0 < y := pos _
    have d : |x-y| ≤ (D:ℝ)* (2*|v-u|) := by
      exact (hD.dist_le_mul (Circle.exp v : ℂ) (Circle.exp u : ℂ)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using meridianAngle_lipschitz u v) D.coe_nonneg)
    change |x⁻¹-y⁻¹| ≤ _
    rw [show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp,abs_div,abs_sub_comm y x,abs_of_pos (mul_pos hx hy)]
    have lb : g lo*g lo ≤ x*y := mul_le_mul (hlo (mem_univ _)) (hlo (mem_univ _))
      (pos lo).le hx.le
    calc
      _ ≤ ((D:ℝ)*(2*|v-u|))/(g lo*g lo) := div_le_div₀ (by positivity) d
          (mul_pos (pos lo) (pos lo)) lb
      _ = _ := by ring

theorem triangleRadius_periodic (s t : ℝ) : Periodic (triangleRadius s t) period := by
  intro a
  simp only [triangleRadius,Circle.periodic_exp a]

private theorem vec_rim {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) (a : ℝ) :
    (triangleRadius s t a • (Circle.exp a : ℂ), (0 : ℝ)) ∈ triangleRim s t := by
  let x : ℂ × ℝ := (Circle.exp a,0)
  have hp := triangleGauge_pos hs ht hst x (fun h => (Circle.exp a).coe_ne_zero (congrArg Prod.fst h))
  rw [triangleRim_eq_level hs ht hst]
  refine ⟨rfl,?_⟩
  have eq : (triangleRadius s t a • (Circle.exp a : ℂ),(0 : ℝ)) = triangleRadius s t a • x :=
    Prod.ext rfl (smul_zero _).symm
  rw [eq,triangleGauge_hom s t (triangleRadius s t a) (show 0 < triangleRadius s t a from inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

/-- The radial clock traverses every point of the actual triangular boundary. -/
theorem range_triangle_radial (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    range (framedRadial F (triangleRadius s t)) = F '' triangleRim s t := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,vec_rim hs ht hst a,rfl⟩
  · rintro ⟨⟨z,h⟩,mem,rfl⟩
    rw [triangleRim_eq_level hs ht hst] at mem
    obtain ⟨rfl,lev⟩ := mem
    have hz : z ≠ 0 := by rintro rfl; simp [triangleGauge] at lev
    let c : Circle := ⟨‖z‖⁻¹ • z, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
    obtain ⟨a,ha⟩ := Circle.exp_surjective c
    have nr := norm_pos_iff.mpr hz
    have he : ((Circle.exp a : ℂ),(0 : ℝ)) = ‖z‖⁻¹ • (z,0) := by
      rw [ha]; exact Prod.ext rfl (smul_zero _).symm
    have rad : triangleRadius s t a = ‖z‖ := by
      rw [triangleRadius,he,triangleGauge_hom s t _ (inv_pos.mpr nr),lev,mul_one,inv_inv]
    refine ⟨a,congrArg F (Prod.ext ?_ rfl)⟩
    change triangleRadius s t a • (Circle.exp a : ℂ) = z
    rw [rad,ha]
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul,mul_inv_cancel₀ nr.ne',one_smul]

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
