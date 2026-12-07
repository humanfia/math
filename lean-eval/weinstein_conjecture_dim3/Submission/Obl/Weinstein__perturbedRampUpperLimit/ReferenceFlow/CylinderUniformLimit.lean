-- Adapted from this LOT tree, o058/x0145 at b6f93b7, CylinderUniformLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderOperator

/-! # Uniform convergence in the full graph norm on the cylinder -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Real Metric
open scoped Topology

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ X] in
theorem uniform_cauchy_norm {u : ℕ → ℝ → X} :
    UniformCauchySeqOn u atTop univ ↔ ∀ ε > (0:ℝ), ∃ N : ℕ,
      ∀ m ≥ N, ∀ n ≥ N, ∀ t, ‖u m t-u n t‖ < ε := by
  simp only [Metric.uniformCauchySeqOn_iff,mem_univ,true_implies,dist_eq_norm]

omit [NormedSpace ℝ X] in
theorem uniform_cauchy_add {u v : ℕ → ℝ → X} (hu : UniformCauchySeqOn u atTop univ)
    (hv : UniformCauchySeqOn v atTop univ) :
    UniformCauchySeqOn (fun n t => u n t+v n t) atTop univ := by
  apply uniform_cauchy_norm.mpr
  intro ε he
  obtain ⟨N,hn⟩ := uniform_cauchy_norm.mp hu (ε/2) (by positivity)
  obtain ⟨M,hm⟩ := uniform_cauchy_norm.mp hv (ε/2) (by positivity)
  refine ⟨max N M,fun i hi j hj t => ?_⟩
  have a := hn i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj) t
  have b := hm i ((le_max_right ..).trans hi) j ((le_max_right ..).trans hj) t
  rw [show u i t+v i t-(u j t+v j t) = (u i t-u j t)+(v i t-v j t) by abel]
  linarith only [norm_add_le (u i t-u j t) (v i t-v j t),a,b]

theorem uniform_cauchy_apply {K : ℕ → ℝ → X →L[ℝ] Y} {u : ℕ → ℝ → X} {R S : ℝ}
    (hK : UniformCauchySeqOn K atTop univ) (hu : UniformCauchySeqOn u atTop univ)
    (kb : ∀ n t, ‖K n t‖ ≤ R) (ub : ∀ n t, ‖u n t‖ ≤ S) :
    UniformCauchySeqOn (fun n t => K n t (u n t)) atTop univ := by
  apply uniform_cauchy_norm.mpr
  intro ε he
  have hr := (norm_nonneg _).trans (kb 0 0)
  have hs := (norm_nonneg _).trans (ub 0 0)
  let d := ε/(R+S+1)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hn⟩ := uniform_cauchy_norm.mp hK d hd
  obtain ⟨M,hm⟩ := uniform_cauchy_norm.mp hu d hd
  refine ⟨max N M,fun i hi j hj t => ?_⟩
  have dk := hn i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj) t
  have du := hm i ((le_max_right ..).trans hi) j ((le_max_right ..).trans hj) t
  have a := ((K i t-K j t).le_opNorm (u i t)).trans (mul_le_mul dk.le (ub i t) (norm_nonneg _) hd.le)
  have b := ((K j t).le_opNorm (u i t-u j t)).trans (mul_le_mul (kb j t) du.le (norm_nonneg _) hr)
  rw [show K i t (u i t)-K j t (u j t) = (K i t-K j t) (u i t)+K j t (u i t-u j t) by simp [sub_apply,map_sub]]
  have D : d*(R+S+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [norm_add_le ((K i t-K j t) (u i t)) (K j t (u i t-u j t)),a,b,D,hd]

theorem interpolation_cauchy (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℕ → ℝ → X} {R : ℝ}
    (xr : ∀ n t, ‖x n t‖ ≤ R) (hj : UniformCauchySeqOn (fun n t => J (x n t)) atTop univ) :
    UniformCauchySeqOn (fun n t => L (x n t)) atTop univ := by
  apply uniform_cauchy_norm.mpr
  intro ε he
  have hr := (norm_nonneg _).trans (xr 0 0)
  let η := ε/(4*R+2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Q,hQ,low⟩ := interpolate_small J L hC hη interp
  let d := ε/(2*(Q+1))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := uniform_cauchy_norm.mp hj d hd
  refine ⟨N,fun i hi j hj t => ?_⟩
  let z := x i t-x j t
  have hz : ‖z‖ ≤ 2*R := by dsimp only [z]; linarith only [norm_sub_le (x i t) (x j t),xr i t,xr j t]
  have hjz : ‖J z‖ ≤ d := by simpa only [z,map_sub] using (hN i hi j hj t).le
  have a := (low z).trans (add_le_add (mul_le_mul_of_nonneg_left hz hη.le) (mul_le_mul_of_nonneg_left hjz hQ))
  change ‖L (x i t)-L (x j t)‖ < ε
  rw [← L.map_sub]
  change ‖L z‖ < ε
  have eq1 : η*(4*R+2)=ε := div_mul_cancel₀ _ (by positivity)
  have eq2 : d*(2*(Q+1))=ε := div_mul_cancel₀ _ (by positivity)
  linarith only [a,eq1,eq2,hη,hd]

theorem CylinderOperator.graph_cauchy {J T : X →L[ℝ] Y} (op : CylinderOperator J T) {x : ℕ → ℝ → X}
    {f : ℕ → ℝ → Y} {H : ℝ} (hH : ∀ n, QuarterBound (f n) H) (flow : ∀ n, Solves J T (x n) (f n))
    (hj : UniformCauchySeqOn (fun n t => J (x n t)) atTop univ) (hf : UniformCauchySeqOn f atTop univ) :
    UniformCauchySeqOn x atTop univ := by
  apply uniform_cauchy_norm.mpr
  intro ε he
  have h0 := (hH 0).nonneg
  let q := ε/(4*H+2)
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨D,hD,est⟩ := op.estimate q hq
  let d := ε/(2*(D+6))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := uniform_cauchy_norm.mp hj d hd
  obtain ⟨M,hM⟩ := uniform_cauchy_norm.mp hf d hd
  refine ⟨max N M,fun i hi j hj t => ?_⟩
  have u (s : ℝ) : ‖J (x i s-x j s)‖ ≤ d := by
    rw [map_sub]
    exact (hN i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj) s).le
  have m (s : ℝ) : ‖f i s-f j s‖ ≤ d := (hM i ((le_max_right ..).trans hi) j ((le_max_right ..).trans hj) s).le
  have mod := (hH i).add (hH j).neg
  have e := est _ _ ((flow i).sub (flow j)) u ((hH i).cont.sub (hH j).cont) m
    mod.nonneg (by simpa only [sub_eq_add_neg] using mod.incr) t
  have eq1 : d*(2*(D+6))=ε := div_mul_cancel₀ _ (by positivity)
  have eq2 : q*(4*H+2)=ε := div_mul_cancel₀ _ (by positivity)
  linarith only [e,eq1,eq2,hd,hq]

omit [NormedSpace ℝ X] in
theorem exists_uniform_limit [CompleteSpace X] {u : ℕ → ℝ → X} (hu : UniformCauchySeqOn u atTop univ) :
    ∃ v : ℝ → X, TendstoUniformly u v atTop := by
  have pt (t : ℝ) := cauchySeq_tendsto_of_complete (hu.cauchySeq (mem_univ t))
  choose v hv using pt
  exact ⟨v,tendstoUniformlyOn_univ.mp (hu.tendstoUniformlyOn_of_tendsto (fun t _ => hv t))⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
