-- Adapted from this LOT tree, o070/x0183 at fb27250, SmoothSecant.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, SmoothSecant.lean.
-- Adapted from this LOT tree, o060/x0157 at ff6805d, SmoothSecant.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalGraphDerivative
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Uniform time differences for smooth lower-order terms on a cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow

open Set Filter Function MeasureTheory Metric
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
open scoped ContDiff Topology Interval NNReal

variable {W Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivative averaged on the straight segment joining two observations. -/
def meanDerivative (F : W → Y) (p : W × W) : W →L[ℝ] Y :=
  ∫ s in (0:ℝ)..1, fderiv ℝ F (p.1+s • (p.2-p.1))

omit [CompleteSpace Y] in
theorem meanDerivative_smooth {F : W → Y} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (meanDerivative F) := by
  have leg : ContDiff ℝ ∞ (fun p : (W×W)×ℝ => p.1.1+p.2 • (p.1.2-p.1.1)) := by fun_prop
  exact ((hF.fderiv_right (m := ∞) (by simp)).comp leg).parametric_intervalIntegral

theorem meanDerivative_sub {F : W → Y} (hF : ContDiff ℝ ∞ F) (x y : W) :
    meanDerivative F (x,y) (y-x) = F y-F x := by
  let s (t : ℝ) := x+t • (y-x)
  have d (t : ℝ) : HasDerivAt s (y-x) t := by
    simpa only [s,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (y-x)).const_add x
  have df (t : ℝ) := (hF.differentiable (by simp) (s t)).hasFDerivAt.comp_hasDerivAt t (d t)
  have cf : Continuous (fun t => fderiv ℝ F (s t)) :=
    (hF.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))
  change (∫ t in (0:ℝ)..1, fderiv ℝ F (s t)) (y-x) = _
  rw [ContinuousLinearMap.intervalIntegral_apply (cf.intervalIntegrable 0 1)]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t => F (s t)) (fun t _ => df t) ((cf.clm_apply continuous_const).intervalIntegrable 0 1)
  simpa only [s,one_smul,zero_smul,add_zero,add_sub_cancel] using e

/-- A smooth function of a continuous observation and a shrinking translate
inherits one local quarter-Hölder modulus and uniform Cauchy convergence. -/
theorem translated_observations {p : ℝ → W} (cp : Continuous p)
    (qp : LocalQuarters (fun _ : ℕ => p)) {F : W × W → Z} (hF : ContDiff ℝ ∞ F) :
    LocalQuarters (fun n t => F (p t,p (t+timeStep n))) ∧
    LocalCauchy (fun n t => F (p t,p (t+timeStep n))) := by
  have common (r : ℝ) (hr : 0 ≤ r) :
      ∃ (K : ℝ≥0) (D : ℝ), 0 ≤ D ∧
        (∀ n t, t ∈ Icc (-r) r → ‖F (p t,p (t+timeStep n))‖ ≤ D) ∧
        ∀ n m t s, t ∈ Icc (-r) r → s ∈ Icc (-r) r →
          dist (F (p t,p (t+timeStep n))) (F (p s,p (s+timeStep m))) ≤
            K * dist (p t,p (t+timeStep n)) (p s,p (s+timeStep m)) := by
    let U := p '' Icc (-(r+1)) (r+1)
    have hc : IsCompact (U ×ˢ U) := (isCompact_Icc.image cp).prod (isCompact_Icc.image cp)
    have loc := (hF.of_le (by simp : (1 : ℕ∞) ≤ ∞)).locallyLipschitz
    obtain ⟨K,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc loc.locallyLipschitzOn
    obtain ⟨b,bd⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
    have mem (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-r) r) : (p t,p (t+timeStep n)) ∈ U ×ˢ U :=
      ⟨⟨t,(Icc_subset_Icc (by linarith) (by linarith)) ht,rfl⟩,
        ⟨_,abs_le.mp ((abs_add_le ..).trans (add_le_add (abs_le.mpr ht) (timeStep_le n))),rfl⟩⟩
    exact ⟨K,max b 0,le_max_right ..,fun n t ht => (bd _ (mem n t ht)).trans (le_max_left ..),
      fun n m t s ht hs => lip.dist_le_mul _ (mem n t ht) _ (mem m s hs)⟩
  constructor
  · intro r hr
    obtain ⟨K,D,hD,bd,lip⟩ := common r hr
    obtain ⟨a,ha,mod⟩ := qp (r+1) (by linarith)
    refine ⟨max D (K*a),hD.trans (le_max_left ..),fun n => ⟨hD.trans (le_max_left ..),
      fun t ht => (bd n t ht).trans (le_max_left ..),?_⟩⟩
    intro t ht s hs h
    have sub : Icc (-r) r ⊆ Icc (-(r+1)) (r+1) := Icc_subset_Icc (by linarith) (by linarith)
    have a₀ := (mod n).incr t (sub ht) s (sub hs) h
    have a₁ := ((mod n).translate (timeStep_le n)).incr t ht s hs h
    have e := lip n n t s ht hs
    rw [dist_eq_norm,Prod.dist_eq,dist_eq_norm,dist_eq_norm] at e
    exact e.trans ((mul_le_mul_of_nonneg_left (max_le a₀ a₁) K.coe_nonneg).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  · intro r hr
    obtain ⟨K,D,hD,bd,lip⟩ := common r hr
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε he
    let η := ε/((K:ℝ)+1)
    have hη : 0 < η := div_pos he (by positivity)
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (shift_cauchy cp r hr) η hη
    refine ⟨N,fun n hn m hm t ht => ?_⟩
    have e := lip n m t t ht ht
    rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg)] at e
    have d := hN n hn m hm t ht
    have eq : η*((K:ℝ)+1) = ε := div_mul_cancel₀ ε (by positivity)
    exact e.trans_lt (by nlinarith only [mul_le_mul_of_nonneg_left d.le K.coe_nonneg,eq,hη])

omit [NormedSpace ℝ W] in
/-- Include the actual time parameter in the observation with the same
quarter-Hölder modulus on every compact interval. -/
theorem time_observation {p : ℝ → W} (qp : LocalQuarters (fun _ : ℕ => p)) :
    LocalQuarters (fun (_ : ℕ) (t : ℝ) => (p t,t)) := by
  intro r hr
  obtain ⟨a,ha,q⟩ := qp r hr
  let cap := max a (max r 1)
  have c₁ : 1 ≤ cap := (le_max_right r 1).trans (le_max_right ..)
  refine ⟨cap,zero_le_one.trans c₁,fun n => ⟨zero_le_one.trans c₁,?_,?_⟩⟩
  · intro t ht
    exact max_le (((q n).size t ht).trans (le_max_left ..))
      ((abs_le.mpr ht).trans ((le_max_left r 1).trans (le_max_right ..)))
  · intro t ht s hs h
    apply max_le
    · exact ((q n).incr t ht s hs h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · change |t-s| ≤ cap*|t-s|^(1/4:ℝ)
      exact (Real.self_le_rpow_of_le_one (abs_nonneg _) h (by norm_num)).trans
        (le_mul_of_one_le_left (by positivity) c₁)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.SmoothGraphFlow
