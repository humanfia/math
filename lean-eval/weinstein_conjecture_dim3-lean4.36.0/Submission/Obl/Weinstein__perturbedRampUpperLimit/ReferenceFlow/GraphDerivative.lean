-- Adapted from this LOT tree, o058/x0145 at 5a695ed, GraphDerivative.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.QuadraticDifference
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderUniformLimit

/-! # Strong time differentiability at one elliptic graph order -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Function Set Filter Real Metric MeasureTheory intervalIntegral
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

private def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem step_pos (n : ℕ) : 0 < step n := by dsimp [step]; positivity

private theorem step_le_one (n : ℕ) : |step n| ≤ 1 := by
  rw [abs_of_pos (step_pos n),step,div_le_one (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

private theorem uniform_of_step_bound {Z : Type*} [NormedAddCommGroup Z] {f : ℕ → ℝ → Z} {v : ℝ → Z} {D : ℝ}
    (hb : ∀ n t, ‖f n t-v t‖ ≤ D*|step n|^(1/4:ℝ)) : TendstoUniformly f v atTop := by
  have ht : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun n => D*|step n|^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using (ht.abs.rpow_const_nhds_zero (by norm_num : 0 < (1/4:ℝ))).const_mul D
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with n hn t
  rw [dist_comm,dist_eq_norm]
  exact (hb n t).trans_lt hn

private theorem difference_uniform [CompleteSpace X] {u v : ℝ → X} {G : ℝ} (hv : QuarterBound v G)
    (hu : ∀ t, HasDerivAt u (v t) t) : TendstoUniformly (fun n => difference (step n) u) v atTop :=
  uniform_of_step_bound fun n t => hv.difference_error hu (step_pos n).ne' (step_le_one n) t

private theorem coefficient_uniform (B : W →L[ℝ] W →L[ℝ] Y) {w : ℝ → W} {a : ℝ}
    (hw : QuarterBound w a) :
    TendstoUniformly (fun n => translatedCoefficient B w (step n)) (translatedCoefficient B w 0) atTop := by
  apply uniform_of_step_bound (D := ‖B.flip‖*a)
  intro n t
  have d := hw.incr (t+step n) t (by simpa only [add_sub_cancel_left] using step_le_one n)
  simp only [translatedCoefficient,add_zero,add_sub_add_right_eq_sub,← B.flip.map_sub]
  exact (B.flip.le_opNorm _).trans ((mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans_eq (by
    rw [add_sub_cancel_left,mul_assoc]))

theorem lift_derivative [CompleteSpace X] [CompleteSpace Y] (J : X →L[ℝ] Y) (inj : Injective J)
    {x v : ℝ → X} (cv : Continuous v) (hd : ∀ t, HasDerivAt (fun s => J (x s)) (J (v t)) t) :
    ∀ t, HasDerivAt x (v t) t := by
  have eq : x = fun t => (∫ s in (0:ℝ)..t, v s)+x 0 := by
    funext t
    apply inj
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
      ((J.continuous.comp cv).intervalIntegrable ..)
    rw [map_add,← J.intervalIntegral_comp_comm (cv.intervalIntegrable ..),h,sub_add_cancel]
  intro t
  rw [eq]
  exact (cv.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const _

theorem CylinderOperator.quadratic_derivative [CompleteSpace X] [CompleteSpace Y] {J T : X →L[ℝ] Y}
    (op : CylinderOperator J T) (L : X →L[ℝ] W) (B : W →L[ℝ] W →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℝ → X} {p p' : ℝ → Y} {R P G : ℝ}
    (cx : Continuous x) (xr : ∀ t, ‖x t‖ ≤ R) (pm : ∀ t, ‖p t‖ ≤ P)
    (pd : ∀ t, HasDerivAt p (p' t) t) (pg : QuarterBound p' G)
    (flow : Solves J T x (fun t => B (L (x t)) (L (x t))+p t)) :
    ∃ (v : ℝ → X) (S : ℝ), Continuous v ∧ (∀ t, ‖v t‖ ≤ S) ∧ ∀ t, HasDerivAt x (v t) t := by
  obtain ⟨k,lip⟩ := op.quadratic_lipschitz L B hC interp cx xr pm pd pg flow
  let w (n : ℕ) := difference (step n) x
  have wb (n : ℕ) (t : ℝ) : ‖w n t‖ ≤ (k:ℝ) := difference_bound_of_lip lip (step_pos n).ne' t
  let K n := translatedCoefficient B (fun t => L (x t)) (step n)
  let g n := difference (step n) p
  let f (n : ℕ) (t : ℝ) := K n t (L (w n t))+g n t
  have sol (n : ℕ) : Solves J T (w n) (f n) := flow.quadratic_difference L B (step n)
  have qx := QuarterBound.of_lipschitz xr lip
  have qw := qx.map L
  have qK (n : ℕ) := coefficient_bound B qw (step n)
  have qg (n : ℕ) := pg.of_derivative_difference pd (step_pos n).ne'
  have hpLip : LipschitzWith ⟨G,pg.nonneg⟩ p := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (pd t).differentiableAt)
    intro t
    change ‖deriv p t‖ ≤ G
    rw [(pd t).deriv]
    exact pg.size t
  let vj (t : ℝ) := -(T (x t)+(B (L (x t)) (L (x t))+p t))
  have qj := ((qx.map T).add (((qw.map B).apply qw).add (QuarterBound.of_lipschitz pm hpLip))).neg
  have jconv : TendstoUniformly (fun n t => J (w n t)) vj atTop := by
    simp only [w,map_difference]
    exact difference_uniform qj flow
  have hj := (tendstoUniformlyOn_univ.mpr jconv).uniformCauchySeqOn
  have low := interpolation_cauchy J L hC interp wb hj
  have kconv := (tendstoUniformlyOn_univ.mpr (coefficient_uniform B qw)).uniformCauchySeqOn
  have gc := (tendstoUniformlyOn_univ.mpr (difference_uniform pg pd)).uniformCauchySeqOn
  have lb (n : ℕ) (t : ℝ) : ‖L (w n t)‖ ≤ ‖L‖*k := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (wb n t) (norm_nonneg _))
  have fc : UniformCauchySeqOn f atTop univ :=
    uniform_cauchy_add (uniform_cauchy_apply kconv low (fun n t => (qK n).size t) lb) gc
  let A := ‖B.flip‖*(‖L‖*(max R k))+‖B‖*(‖L‖*(max R k))
  have fm (n : ℕ) (t : ℝ) : ‖f n t‖ ≤ A*(‖L‖*k)+G := by
    have H := ((K n t).le_opNorm _).trans (mul_le_mul ((qK n).size t) (lb n t) (norm_nonneg _) (qK n).nonneg)
    exact (norm_add_le _ _).trans (add_le_add H ((qg n).size t))
  obtain ⟨a,get⟩ := quarter_on_graph J L (M := A*(‖L‖*k)+G) hC k.coe_nonneg interp
  have qlw n := get (w n) (f n) (difference_continuous cx _) (wb n) (fm n) (op.control (sol n))
  have qf n := ((qK n).apply (qlw n)).add (qg n)
  obtain ⟨v,hv⟩ := exists_uniform_limit (op.graph_cauchy qf sol hj fc)
  have cv : Continuous v := hv.continuous (Eventually.frequently (.of_forall fun n => difference_continuous cx (step n)))
  have jv (t : ℝ) : J (v t) = vj t := tendsto_nhds_unique
    (J.continuous.continuousAt.tendsto.comp (hv.tendsto_at t)) (jconv.tendsto_at t)
  refine ⟨v,k,cv,fun t => le_of_tendsto (hv.tendsto_at t).norm (.of_forall fun n => wb n t),?_⟩
  exact lift_derivative J op.injective cv fun t => jv t ▸ flow t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
