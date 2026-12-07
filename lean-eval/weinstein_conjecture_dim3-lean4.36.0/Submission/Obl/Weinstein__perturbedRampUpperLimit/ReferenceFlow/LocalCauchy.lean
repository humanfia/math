-- Adapted from this LOT tree, o058/x0145 at aa993edc, LocalCauchy.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalFamilies

/-! # Strong graph convergence from physical convergence on compact slabs -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Real Function Metric
open scoped Topology

variable {Z X Y W : Type*} [NormedAddCommGroup Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

def LocalCauchy (u : ℕ → ℝ → Z) : Prop := ∀ r : ℝ, 0 ≤ r → UniformCauchySeqOn u atTop (Icc (-r) r)

private def restrictTime (r t : ℝ) : ℝ := if t ∈ Icc (-r) r then t else 0

private theorem restrictTime_mem {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : restrictTime r t ∈ Icc (-r) r := by
  unfold restrictTime
  split_ifs with h
  · exact h
  · exact ⟨neg_nonpos.mpr hr,hr⟩

private theorem cauchy_restrict {u : ℕ → ℝ → Z} {r : ℝ} (hr : 0 ≤ r) :
    UniformCauchySeqOn u atTop (Icc (-r) r) ↔
      UniformCauchySeqOn (fun n t => u n (restrictTime r t)) atTop univ := by
  simp only [Metric.uniformCauchySeqOn_iff,mem_univ,true_implies]
  constructor
  · intro h ε he
    obtain ⟨N,hn⟩ := h ε he
    exact ⟨N,fun m hm n h t => hn m hm n h _ (restrictTime_mem hr t)⟩
  · intro h ε he
    obtain ⟨N,hn⟩ := h ε he
    exact ⟨N,fun m hm n h t ht => by simpa only [restrictTime,ite_eq_left ht] using hn m hm n h t⟩

theorem LocalCauchy.add {u v : ℕ → ℝ → Z} (hu : LocalCauchy u) (hv : LocalCauchy v) :
    LocalCauchy (fun n t => u n t+v n t) := fun r hr =>
  (cauchy_restrict hr).mpr (uniform_cauchy_add ((cauchy_restrict hr).mp (hu r hr)) ((cauchy_restrict hr).mp (hv r hr)))

theorem LocalCauchy.apply {K : ℕ → ℝ → X →L[ℝ] Y} {u : ℕ → ℝ → X}
    (hK : LocalCauchy K) (hu : LocalCauchy u) (bk : LocalBounds K) (bu : LocalBounds u) :
    LocalCauchy (fun n t => K n t (u n t)) := by
  intro r hr
  obtain ⟨a,_,b⟩ := bk r hr
  obtain ⟨a',_,b'⟩ := bu r hr
  exact (cauchy_restrict hr).mpr (uniform_cauchy_apply ((cauchy_restrict hr).mp (hK r hr))
    ((cauchy_restrict hr).mp (hu r hr)) (fun n t => b n _ (abs_le.mpr (restrictTime_mem hr t)))
    (fun n t => b' n _ (abs_le.mpr (restrictTime_mem hr t))))

theorem LocalCauchy.interpolate (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C : ℝ} (hC : 0 ≤ C)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) {x : ℕ → ℝ → X}
    (bx : LocalBounds x) (hj : LocalCauchy (fun n t => J (x n t))) : LocalCauchy (fun n t => L (x n t)) := by
  intro r hr
  obtain ⟨a,_,b⟩ := bx r hr
  exact (cauchy_restrict hr).mpr (interpolation_cauchy J L hC interp
    (fun n t => b n _ (abs_le.mpr (restrictTime_mem hr t))) ((cauchy_restrict hr).mp (hj r hr)))

theorem LocalCauchy.limit [CompleteSpace Z] {u : ℕ → ℝ → Z} (hu : LocalCauchy u) (cu : ∀ n, Continuous (u n)) :
    ∃ v : ℝ → Z, Continuous v ∧ ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (v t)) := by
  choose v hv using fun t => cauchySeq_tendsto_of_complete
    ((hu |t| (abs_nonneg t)).cauchySeq (show t ∈ Icc (-|t|) |t| from abs_le.mp le_rfl))
  refine ⟨v,continuous_iff_continuousAt.mpr fun t => ?_,hv⟩
  let r := |t|+1
  have lim := (hu r (by dsimp [r]; positivity)).tendstoUniformlyOn_of_tendsto (fun s _ => hv s)
  have c := lim.continuousOn (Eventually.of_forall fun n => (cu n).continuousOn).frequently
  exact c.continuousAt (Icc_mem_nhds (by dsimp [r]; linarith only [neg_abs_le t]) (by dsimp [r]; linarith only [le_abs_self t]))

theorem LocalCylinder.graph_cauchy {J T : X →L[ℝ] Y} (op : LocalCylinder J T) {x : ℕ → ℝ → X} {f : ℕ → ℝ → Y}
    (cf : ∀ n, Continuous (f n)) (qf : LocalQuarters f) (flow : ∀ n, Solves J T (x n) (f n))
    (hj : LocalCauchy (fun n t => J (x n t))) (hf : LocalCauchy f) : LocalCauchy x := by
  intro r hr
  have hr' : 0 ≤ r+1 := by linarith
  obtain ⟨H,hH,q⟩ := qf (r+1) hr'
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  let a := ε/(64*(H+1))
  have ha : 0 < a := by dsimp [a]; positivity
  let h := min 1 (a^4)
  have hh : 0 < h := lt_min zero_lt_one (pow_pos ha _)
  have h1 : h ≤ 1 := min_le_left .. 
  have small : h^(1/4:ℝ) ≤ a := by
    calc
      _ ≤ (a^4)^(1/4:ℝ) := Real.rpow_le_rpow hh.le (min_le_right ..) (by norm_num)
      _ = _ := by simpa only [Nat.cast_ofNat,one_div] using Real.pow_rpow_inv_natCast ha.le (by decide : 4 ≠ 0)
  let D := 1+2*h⁻¹+4
  have hD : 0 < D := by dsimp [D]; positivity
  let d := ε/(2*D)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hn⟩ := Metric.uniformCauchySeqOn_iff.mp (hj (r+1) hr') d hd
  obtain ⟨P,hp⟩ := Metric.uniformCauchySeqOn_iff.mp (hf (r+1) hr') d hd
  refine ⟨max N P,fun i hi j hj t ht => ?_⟩
  have ins {s : ℝ} (hs : |s-t| ≤ h) : s ∈ Icc (-(r+1)) (r+1) := by
    apply abs_le.mp
    have v := abs_add_le (s-t) t
    rw [sub_add_cancel] at v
    linarith only [v,hs,h1,abs_le.mpr ht]
  have ht' := ins (s := t) (by simpa using hh.le)
  have weak (s : ℝ) (hs : |s-t| ≤ h) : ‖J (x i s-x j s)‖ ≤ d := by
    rw [map_sub]
    simpa only [dist_eq_norm] using (hn i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj) s (ins hs)).le
  have fm : ‖f i t-f j t‖ ≤ d := by
    simpa only [dist_eq_norm] using (hp i ((le_max_right ..).trans hi) j ((le_max_right ..).trans hj) t ht').le
  have mod (s : ℝ) (hs : |t-s| ≤ h) :
      ‖(f i t-f j t)-(f i s-f j s)‖ ≤ (2*H)*|t-s|^(1/4:ℝ) := by
    have ps := ins ((abs_sub_comm s t) ▸ hs)
    have v := (q i).incr t ht' s ps (hs.trans h1)
    have w := (q j).incr t ht' s ps (hs.trans h1)
    rw [show (f i t-f j t)-(f i s-f j s) = (f i t-f i s)-(f j t-f j s) by abel]
    linarith only [norm_sub_le (f i t-f i s) (f j t-f j s),v,w]
  have est := op.estimate _ _ ((cf i).sub (cf j)) ((flow i).sub (flow j)) hh hd.le hd.le
    (mul_nonneg zero_le_two hH) weak fm mod
  have dmul : d*(2*D) = ε := div_mul_cancel₀ _ (by positivity)
  have amul : a*(64*(H+1)) = ε := div_mul_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  dsimp only [D] at dmul
  linarith only [est,dmul,amul,mul_le_mul_of_nonneg_left small (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hH),ha,he]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
