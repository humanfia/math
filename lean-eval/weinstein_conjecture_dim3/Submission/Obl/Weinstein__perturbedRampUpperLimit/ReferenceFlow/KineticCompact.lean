-- Adapted from this LOT tree, o058/x0146 at fb4a70a, KineticCompact.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCompact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compactness on entire trajectories with finite kinetic energy -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KineticCompact

open MeasureTheory Set Filter Metric Topology
open scoped Interval

/-- The time integral of a norm satisfies the quadratic mean bound over an interval. -/
theorem integral_sq {f : ℝ → ℝ} (hf : Continuous f) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, f u)^2 ≤ (t-s) * ∫ u in s..t, (f u)^2 := by
  obtain h | rfl := hst.lt_or_eq
  · let A := ∫ u in s..t, f u
    let m := A / (t-s)
    have hm : m * (t-s) = A := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
    have H : 0 ≤ ∫ u in s..t, (f u)^2 - 2*m*f u + m^2 :=
      intervalIntegral.integral_nonneg h.le (fun u _ => by nlinarith [sq_nonneg (f u-m)])
    rw [intervalIntegral.integral_add (f := fun u => (f u)^2 - 2*m*f u) (g := fun _ => m^2)
      (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_sub (f := fun u => (f u)^2) (g := fun u => 2*m*f u)
      ((hf.pow 2).intervalIntegrable ..) ((continuous_const.mul hf).intervalIntegrable ..),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul] at H
    change 0 ≤ (∫ u in s..t, (f u)^2) - 2*m*A + (t-s)*m^2 at H
    have H' := mul_nonneg (sub_nonneg.mpr h.le) H
    change A^2 ≤ _
    calc
      A^2 = (m*(t-s))^2 := by rw [hm]
      _ ≤ (t-s) * ∫ u in s..t, (f u)^2 := by rw [← hm] at H'; nlinarith only [H']
  · simp

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The homogeneous temporal H¹ estimate for a path valued in a Banach space. -/
theorem dist_sq {x v : ℝ → Y} (dx : ∀ s, HasDerivAt x (v s) s) (cv : Continuous v)
    {s t : ℝ} (hst : s ≤ t) :
    dist (x t) (x s)^2 ≤ (t-s) * ∫ u in s..t, ‖v u‖^2 := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun u _ => dx u)
    (cv.intervalIntegrable ..)
  have H := intervalIntegral.norm_integral_le_integral_norm (f := v) (μ := volume) hst
  rw [hf] at H
  rw [dist_eq_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans (integral_sq cv.norm hst)

/-- The global kinetic bound on symmetric slabs gives a single time modulus on the entire line. -/
theorem uniform_time {x v : ℕ → ℝ → Y} (dx : ∀ n s, HasDerivAt (x n) (v n s) s)
    (cv : ∀ n, Continuous (v n)) {K : ℝ}
    (energy : ∀ n T, 0 ≤ T → (∫ u in -T..T, ‖v n u‖^2) ≤ K) :
    UniformEquicontinuous x := by
  have hK : 0 ≤ K := by simpa using energy 0 0 le_rfl
  have step (n : ℕ) {s t : ℝ} (hst : s ≤ t) : dist (x n t) (x n s)^2 ≤ (t-s)*K := by
    let T := |s|+|t|
    have hT : 0 ≤ T := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hs : -T ≤ s := by dsimp [T]; linarith only [neg_abs_le s,abs_nonneg t]
    have ht : t ≤ T := by dsimp [T]; linarith only [le_abs_self t,abs_nonneg s]
    have H := intervalIntegral.integral_mono_interval (f := fun u => ‖v n u‖^2) (μ := volume)
      hs hst ht (.of_forall fun _ => sq_nonneg _) (((cv n).norm.pow 2).intervalIntegrable ..)
    exact (dist_sq (dx n) (cv n) hst).trans (mul_le_mul_of_nonneg_left (H.trans (energy n T hT)) (sub_nonneg.mpr hst))
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε^2/(K+1),by positivity,fun s t hst n => ?_⟩
  have hdt : dist s t * (K+1) < ε^2 := (lt_div_iff₀ (by positivity)).mp hst
  have h : dist (x n s) (x n t)^2 ≤ dist s t * K := by
    rcases le_total s t with le | le
    · rw [dist_comm (x n s),Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)]
      exact step n le
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
      exact step n le
  nlinarith only [h,hdt,(dist_nonneg : 0 ≤ dist s t),(dist_nonneg : 0 ≤ dist (x n s) (x n t)),hε]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Some time on each positive interval has spatial norm controlled by its squared integral. -/
theorem small_slice (f : ℝ → ℝ) (hf : Continuous f) {s d C : ℝ} (hd : 0 < d)
    (energy : (∫ u in s..s+d, (f u)^2) ≤ C) :
    ∃ u ∈ Icc s (s+d), (f u)^2 ≤ C/d := by
  have hsd : s ≤ s+d := by linarith
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsd) (hf.pow 2).continuousOn
  refine ⟨u,hu,(le_div_iff₀ hd).mpr ?_⟩
  have mono := intervalIntegral.integral_mono_on (a := s) (b := s+d) (μ := volume)
    (f := fun _ => (f u)^2) (g := fun r => (f r)^2) hsd intervalIntegrable_const
    ((hf.pow 2).intervalIntegrable ..) (fun r hr => hm hr)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at mono
  simpa only [mul_comm] using mono.trans energy

/-- An integrated spatial graph estimate and time equicontinuity imply strong physical
compactness, even if no common spatial estimate is available at a prescribed time. -/
theorem compact_from_local_energy (J : X →L[ℝ] Y) (compact : IsCompactOperator J)
    (x : ℕ → C(ℝ,X)) (time : Equicontinuous (fun n t => J (x n t)))
    (space : ∀ t : ℝ, ∃ C : ℝ, ∀ n, (∫ u in t..t+1, ‖x n u‖^2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (y : C(ℝ,Y)), StrictMono φ ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n t => J (x (φ n) t)) y atTop K := by
  let z (n : ℕ) : C(ℝ,Y) := ⟨fun t => J (x n t),J.continuous.comp (x n).continuous⟩
  obtain ⟨φ,y,hφ,hy⟩ := FlowCompact.compact_paths_local z time (fun t => by
    let S := range (fun n => z n t)
    refine ⟨closure S, isCompact_iff_totallyBounded_isComplete.mpr ⟨?_,isClosed_closure.isComplete⟩,
      fun n => subset_closure (mem_range_self n)⟩
    apply TotallyBounded.closure
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hm⟩ := Metric.equicontinuousAt_iff.mp (time t) (ε/2) (half_pos hε)
    let d := min (δ/2) 1
    have hd : 0 < d := lt_min (half_pos hδ) one_pos
    have hδ' : d < δ := (min_le_left ..).trans_lt (half_lt_self hδ)
    obtain ⟨C,hC⟩ := space t
    let R := Real.sqrt (max 0 C/d)
    obtain ⟨U,hU,contain⟩ := IsCompactOperator.image_closedBall_subset_compact (f := J.toLinearMap) compact R
    obtain ⟨Q,hQ,hcover⟩ := Metric.totallyBounded_iff.mp hU.totallyBounded (ε/2) (half_pos hε)
    refine ⟨Q,hQ,?_⟩
    rintro _ ⟨n,rfl⟩
    have hsmall := intervalIntegral.integral_mono_interval (f := fun s => ‖x n s‖^2) (μ := volume)
      (a := t) (b := t+d) (c := t) (d := t+1) le_rfl (by linarith) (by gcongr; exact min_le_right ..)
      (.of_forall fun _ => sq_nonneg _) (((x n).continuous.norm.pow 2).intervalIntegrable ..)
    obtain ⟨u,hu,hs⟩ := small_slice (fun s => ‖x n s‖) (x n).continuous.norm hd (hsmall.trans (hC n))
    have bnd : ‖x n u‖ ≤ R := Real.le_sqrt_of_sq_le (hs.trans (div_le_div_of_nonneg_right (le_max_right ..) hd.le))
    have mem := contain ⟨x n u,mem_closedBall_zero_iff.mpr bnd,rfl⟩
    obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp (hcover mem)
    apply mem_iUnion₂.mpr
    refine ⟨q,hq,?_⟩
    have du : dist t u < δ := by rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have ht := hm u (by rwa [dist_comm]) n
    change dist (J (x n u)) q < ε/2 at hq'
    change dist (J (x n t)) q < ε
    linarith only [dist_triangle (J (x n t)) (J (x n u)) q,ht,hq'])
  exact ⟨φ,y,hφ,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hy⟩

theorem compact_from_energy (J : X →L[ℝ] Y) (compact : IsCompactOperator J)
    (x : ℕ → C(ℝ,X)) (time : UniformEquicontinuous (fun n t => J (x n t)))
    (space : ∀ t : ℝ, ∃ C : ℝ, ∀ n, (∫ u in t..t+1, ‖x n u‖^2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (y : C(ℝ,Y)), StrictMono φ ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n t => J (x (φ n) t)) y atTop K :=
  compact_from_local_energy J compact x time.equicontinuous space

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KineticCompact
