import Submission.Obl.Root.AverageRegionEmpty
import Submission.Obl.Root.WeakMidpointGeneral
import Submission.Obl.Root.FenchelBasic

open Set MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma positive_average_det_ne_zero {P Q : E →L[ℝ] E}
    (hP : P.IsPositive) (hQ : Q.IsPositive) (hp : P.det ≠ 0) (hq : Q.det ≠ 0)
    {r : ℝ} (hr : 0 < r) : (r • (P+Q)).det ≠ 0 := by
  have hP' := WeakMidpointDensity.hessianMatrix_posDef hP hp
  have hQ' := WeakMidpointDensity.hessianMatrix_posDef hQ hq
  have hh := ((hP'.add hQ').smul hr).det_pos
  have ht : 0 < (r • (P+Q)).det := by
    simpa only [← WeakMidpointDensity.hessianMatrix_add,
      ← WeakMidpointDensity.hessianMatrix_smul,WeakMidpointDensity.hessianMatrix_det] using hh
  exact ht.ne'

lemma difference_le_norm_increment {φ : E → ℝ} {x h p q : E}
    (hp : ∀ z, φ (x+h)+inner ℝ p (z-(x+h)) ≤ φ z)
    (hq : ∀ z, φ (x-h)+inner ℝ q (z-(x-h)) ≤ φ z) :
    φ (x+h)+φ (x-h)-2*φ x ≤ ‖p-q‖*‖h‖ := by
  have h1 := hp x
  have h2 := hq x
  rw [show x-(x+h) = -h by abel,inner_neg_right] at h1
  rw [show x-(x-h) = h by abel] at h2
  have ht := real_inner_le_norm (p-q) h
  rw [inner_sub_left] at ht
  linarith

/-- The weak Caffarelli finite-difference estimate follows from a.e. within
Hessians and the exact Monge--Ampere equation. No initial transport smoothness
or Lipschitz bound is assumed. -/
theorem second_difference_le_of_weak_hessian
    {φ U V : E → ℝ} (hcφ : ConvexOn ℝ univ φ)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    {α b : ℝ} (hα : 0 ≤ α) (hb : 0 < b)
    (hUb : ∀ x v, fderiv ℝ (fderiv ℝ U) x v v ≤ α*‖v‖^2)
    (hVb : ∀ x v, b*‖v‖^2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    {J : E → E →L[ℝ] E} (hJm : AEStronglyMeasurable J volume)
    {D : Set E} (hD : MeasurableSet D) (hDae : ∀ᵐ x ∂(volume : Measure E), x ∈ D)
    (hdata : ∀ x ∈ D, DifferentiableAt ℝ φ x ∧
      HasFDerivWithinAt (gradient φ) (J x) D x ∧
      (J x).IsPositive ∧ (J x).det ≠ 0 ∧ Real.log |(J x).det| = V (gradient φ x)-U x)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ x, c*‖x‖^2 ≤ φ x)
    {π : Measure (E × E)} {μ : Measure E} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : μ = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-U y))))
    (hfst : Measure.map Prod.fst π = μ)
    (hsnd : Measure.map Prod.snd π = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y))))
    (hR : ∀ᵐ p ∂π, ∀ z, φ p.1+inner ℝ p.2 (z-p.1) ≤ φ z)
    (h : E) {C : ℝ} (hC : 0 < C)
    (hdelta : ∀ x, φ (x+h)+φ (x-h)-2*φ x ≤ C*(1+‖x‖)) (x : E) :
    φ (x+h)+φ (x-h)-2*φ x ≤ 2*Real.sqrt (α/b)*‖h‖^2 := by
  by_cases hh : h = 0
  · simp only [hh,add_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    linarith
  have hH : 0 < ‖h‖ := norm_pos_iff.mpr hh
  by_contra! hbad
  obtain ⟨a,ha,haδ⟩ := exists_between
    (show Real.sqrt (α/b)*‖h‖^2 < (φ (x+h)+φ (x-h)-2*φ x)/2 by linarith)
  have ha0 : 0 < a := (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg ‖h‖)).trans_lt ha
  have hsupport : ∀ y ∈ D, ∀ z, φ y+inner ℝ (gradient φ y) (z-y) ≤ φ z :=
    fun y hy => convex_gradient_tangent hcφ (hdata y hy).1
  have hνabs : (volume : Measure E) ≪ volume.withDensity
      (fun y => ENNReal.ofReal (Real.exp (-V y))) :=
    withDensity_absolutelyContinuous'
      hV.continuous.measurable.neg.exp.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  haveI := hνabs.isOpenPosMeasure
  have hfull : (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (-V y)))).support = univ :=
    Measure.support_eq_univ
  have hfactor := WeakMidpointDensity.generalFactor_gt_one hα hb hH ha
  have hfactor0 : 0 ≤ WeakMidpointDensity.generalFactor α b a ‖h‖ := by linarith
  have hk : (1:ℝ≥0∞) < ENNReal.ofReal (WeakMidpointDensity.generalFactor α b a ‖h‖) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr hfactor
  have he : comparisonRegion φ h a 0 = ∅ := by
    refine comparisonRegion_zero_eq_empty hcφ hV.continuous
      (Submission.Lib.Brenier.ConvexGradientLaw.measurable_gradient φ) hJm hD hDae
      (fun y hy => (hdata y hy).2.1) hsupport ha0.le hc hC hlower hdelta
      ?_ hμ hfst hsnd hfull hR hk ENNReal.ofReal_ne_top ?_
    · intro ε hε y hy
      exact positive_average_det_ne_zero (hdata (y+h) hy.1).2.2.1 (hdata (y-h) hy.2).2.2.1
        (hdata (y+h) hy.1).2.2.2.1 (hdata (y-h) hy.2).2.2.2.1 (by positivity)
    · have hA : IsOpen (comparisonRegion φ h a 0) :=
        comparisonRegion_open (continuousOn_univ.mp (hcφ.continuousOn isOpen_univ)) h a 0
      filter_upwards [ae_restrict_of_ae (shiftedDomain_ae hDae h),
        ae_restrict_mem hA.measurableSet] with y hy hyA
      have hδy : 2*a < φ (y+h)+φ (y-h)-2*φ y := by
        have ht := (mem_comparisonRegion_iff (by norm_num : (0:ℝ) ≤ 0)).mp hyA
        simpa only [add_zero,zero_mul,add_zero] using ht
      have hinc := difference_le_norm_increment (hsupport (y+h) hy.1) (hsupport (y-h) hy.2)
      have hgain := WeakMidpointDensity.midpoint_density_general_linear
        (hdata (y+h) hy.1).2.2.1 (hdata (y-h) hy.2).2.2.1
        (hdata (y+h) hy.1).2.2.2.1 (hdata (y-h) hy.2).2.2.2.1 hV hα hb hH ha hVb
        (gradient φ (y+h)) (gradient φ (y-h))
        (hdata (y+h) hy.1).2.2.2.2 (hdata (y-h) hy.2).2.2.2.2
        (WeakMidpointDensity.source_midpoint_bound hU hUb y h) hδy hinc
      have hg := ENNReal.ofReal_le_ofReal hgain
      simpa only [averagedWeight,averageJacobian,averageMap,add_zero,one_div,
        ENNReal.ofReal_mul hfactor0] using hg
  have hxA : x ∈ comparisonRegion φ h a 0 := by
    apply (mem_comparisonRegion_iff (by norm_num : (0:ℝ) ≤ 0)).mpr
    simp only [add_zero,zero_mul]
    linarith
  rw [he] at hxA
  exact hxA

end Submission.Obl.Root.WeakMongeAmpere
