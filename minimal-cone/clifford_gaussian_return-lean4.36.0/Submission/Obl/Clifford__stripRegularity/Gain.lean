import Submission.Obl.Clifford__stripRegularity.Holder
/-! From C² to C³ for a linear elliptic equation with C^{1,1/3} data. -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordElliptic
noncomputable section
namespace Submission.Obl.Clifford__stripRegularity

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {u : E → ℝ} {A : E → Symb E} {K C M B : ℝ} {f : E → F}

theorem quot_d (hf : Differentiable ℝ f) (v : E) (t : ℝ) :
    fderiv ℝ (quot v f t) = quot v (fderiv ℝ f) t := by
  funext x
  change fderiv ℝ (fun x => t⁻¹ • diff (t • v) f x) x = _
  have hh : Differentiable ℝ (diff (t • v) f) := by unfold diff; fun_prop
  rw [fderiv_fun_const_smul (hh x),diff_deriv hf]
  rfl

theorem quot_bound (hf : Differentiable ℝ f) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) (x : E) : ‖quot v f t x‖ ≤ M := by
  unfold quot
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ ht]
  simpa [norm_smul,hv,abs_of_pos ht,mul_comm] using diff_bound hf h (t • v) x

theorem quot_osc (hf : Differentiable ℝ f) (h : Osc 3 M (fderiv ℝ f))
    {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) : Osc 3 M (quot v f t) := by
  intro s hs x y hxy
  have hg : Differentiable ℝ (diff (x-y) f) := by unfold diff; fun_prop
  have hd (z) : ‖fderiv ℝ (diff (x-y) f) z‖ ≤ M*s := by
    rw [diff_deriv hf]
    exact h s hs _ _ (by simpa)
  have hh := quot_bound hg hd hv ht y
  simpa only [quot,diff,add_sub_cancel,show y+t • v+(x-y) = x+t • v by abel,smul_sub,
    sub_sub_sub_comm (t⁻¹ • f (x+t • v)) (t⁻¹ • f (y+t • v))] using hh

theorem quot_op (hu : ContDiff ℝ 2 u) (A : E → Symb E) (v x : E) (t : ℝ) :
    op A (quot v u t) x = quot v (op A u) t x - (quot v A t x) (dd u (x+t • v)) := by
  unfold op dd
  rw [quot_d (fd hu),quot_d (sd hu)]
  simp only [quot,diff,map_smul,smul_apply,smul_eq_mul,map_sub,_root_.sub_apply]
  ring

theorem op_osc (hu : ContDiff ℝ 2 u) (ha : Differentiable ℝ A)
    (hf : Differentiable ℝ (op A u))
    (hd : ∀ x, ‖fderiv ℝ A x‖ ≤ K) (hb : ∀ x, ‖dd u x‖ ≤ B)
    (hA : Osc 3 M (fderiv ℝ A)) (hF : Osc 3 C (fderiv ℝ (op A u)))
    {D : ℝ} (hU : Osc 3 D (dd u)) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) :
    Osc 3 (C+(M*B+K*D)) (op A (quot v u t)) := by
  intro s hs x y hxy
  rw [quot_op hu,quot_op hu,sub_sub_sub_comm,add_mul,add_mul]
  apply norm_sub_le_of_le (quot_osc hf hF hv ht s hs _ _ hxy)
  let p := quot v A t x
  let q := quot v A t y
  let a := dd u (x+t • v)
  let b := dd u (y+t • v)
  change ‖p a - q b‖ ≤ _
  rw [show p a - q b = (p-q) a + q (a-b) by rw [map_sub q a b,_root_.sub_apply]; ring]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [mul_right_comm]
    exact ((p-q).le_opNorm a).trans (mul_le_mul (quot_osc ha hA hv ht s hs _ _ hxy)
      (hb _) (by positivity) ((norm_nonneg _).trans (quot_osc ha hA hv ht s hs _ _ hxy)))
  · rw [mul_assoc]
    exact (q.le_opNorm _).trans (mul_le_mul (quot_bound ha hd hv ht y)
      (hU s hs _ _ (by simpa)) (by positivity) ((norm_nonneg (fderiv ℝ A y)).trans (hd y)))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem bound_pos (hk : HasCompactSupport f) (hc : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B,h⟩ := hk.exists_bound_of_continuous hc
  exact ⟨B,(norm_nonneg _).trans (h 0),h⟩

theorem du_cont (hu : ContDiff ℝ 2 u) : Continuous (dd u) :=
  (hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero

theorem gain0 (hu : ContDiff ℝ 2 u) (hk : HasCompactSupport u)
    (ha : Coeff A K) (hf : ContDiff ℝ 1 (op A u))
    (hF : HasCompactSupport (op A u)) :
    ∃ L : ℝ, 0 < L ∧ Approx 3 L (fderiv ℝ u) ∧ Osc 3 (L+L+L) (dd u) := by
  obtain ⟨C,hC,hc⟩ := bound_pos (hF.fderiv ℝ) (hf.continuous_fderiv one_ne_zero)
  obtain ⟨B,hB,hb⟩ := bound_pos (hk.fderiv ℝ) (hu.continuous_fderiv (by decide))
  obtain ⟨L,hL,h⟩ := apriori' ha (n := 1) (by decide) hC hB
  refine ⟨L,hL,h _ hu hk ?_ hb⟩
  intro s hs x y hxy
  exact (mvt (hf.differentiable one_ne_zero) hc x y).trans
    (mul_le_mul_of_nonneg_left (by simpa using hxy) hC)

variable [FiniteDimensional ℝ E]

theorem borders (h : ∀ x, Reg 1 f x) (hk : HasCompactSupport (fderiv ℝ f)) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ Osc 3 M (fderiv ℝ f) ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ D := by
  have hf : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr fun x => (h x).cd
  obtain ⟨M,hM,hm⟩ := osc_global hk (fun x => (h x).df)
  obtain ⟨D,hD,hd⟩ := bound_pos hk (hf.continuous_fderiv one_ne_zero)
  exact ⟨M,D,hM,hD,hm,hd⟩

set_option maxHeartbeats 500000 in
theorem gain1 (hu : ContDiff ℝ 2 u) (hk : HasCompactSupport u)
    (ha : Coeff A K) (hA : ∀ x, Reg 1 A x) (hA' : HasCompactSupport (fderiv ℝ A))
    (hf : ∀ x, Reg 1 (op A u) x) (hF : HasCompactSupport (op A u)) :
    ContDiff ℝ 3 u := by
  have hfa : ContDiff ℝ 1 A := contDiff_iff_contDiffAt.mpr fun x => (hA x).cd
  have hff : ContDiff ℝ 1 (op A u) := contDiff_iff_contDiffAt.mpr fun x => (hf x).cd
  obtain ⟨L,hL,hq,hU⟩ := gain0 hu hk ha hff hF
  obtain ⟨M,D,hM,hD,hM',hD'⟩ := borders hA hA'
  obtain ⟨C,_,hC,_,hC',_⟩ := borders hf (hF.fderiv ℝ)
  have hdk : HasCompactSupport (dd u) := (hk.fderiv ℝ).fderiv ℝ
  have hh := max_point (F := Hess E) (f := dd u) (du_cont hu) hdk
  let B := ‖dd u hh.choose‖
  have hB : 0 ≤ B := norm_nonneg (dd u hh.choose)
  have hB' (x : E) : ‖dd u x‖ ≤ B := hh.choose_spec x
  obtain ⟨P,hP,hP'⟩ := apriori' ha (n := 3) (by decide)
    (C := C+(M*B+D*(L+L+L))) (by positivity) hB
  have hunit (v : E) (hv : ‖v‖ = 1) : ContDiff ℝ 1 (fun x => dd u x v) := by
    obtain ⟨a,_,ha',ha0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
    let t := fun i => (a i)^3
    have ht (i) : 0 < t i := pow_pos (ha' i).1 _
    let w := fun i => quot v u (t i)
    have hw (i) : ContDiff ℝ 2 (w i) := (diff_sm hu (t i • v)).const_smul (t i)⁻¹
    have hwk (i) : HasCompactSupport (w i) := (diff_supp hk (t i • v)).smul_left (f := fun _ => (t i)⁻¹)
    have hwo (i) := op_osc hu (hfa.differentiable one_ne_zero) (hff.differentiable one_ne_zero)
      hD' hB' hM' hC' hU hv (ht i)
    have hwB (i x) : ‖fderiv ℝ (w i) x‖ ≤ B := by
      unfold w
      rw [quot_d (fd hu)]
      exact quot_bound (sd hu) hB' hv (ht i) x
    apply conv (f := fun i => fderiv ℝ (w i))
      (fun i => (hw i).fderiv_right le_rfl) _ (fun i => (hP' _ (hw i) (hwk i) (hwo i) (hwB i)).1)
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [((ha0.const_mul L).eventually
      (gt_mem_nhds (by simpa : L*0 < ε)))] with i hi x
    rw [dist_eq_norm,show fderiv ℝ (w i) = _ from quot_d (fd hu) v (t i)]
    exact (hq _ ⟨(ha' i).1,(ha' i).2.le⟩ x v hv).trans_lt hi
  have hv (v : E) : ContDiff ℝ 1 (fun x => dd u x v) := by
    by_cases h : v = 0
    · simp [h]; exact contDiff_const
    have hp := norm_ne_zero_iff.mpr h
    have h' := hunit (‖v‖⁻¹ • v) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hp])
    simpa [smul_smul,hp] using h'.const_smul ‖v‖
  have hdd : ContDiff ℝ 1 (dd u) :=
    contDiff_iff_contDiffAt.mpr fun x => clm_cd fun v => (hv v).contDiffAt
  exact contDiff_succ_iff_fderiv.mpr ⟨fd hu,by simp,
    contDiff_succ_iff_fderiv.mpr ⟨sd hu,by simp,hdd⟩⟩

end Submission.Obl.Clifford__stripRegularity
