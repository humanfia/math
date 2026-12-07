-- Adapted from: here:o005
import Submission.Lib.PolygonRounding.Polygon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace Submission.Lib.PolygonRounding

open LeanEval.KnotTheory Set Filter Function
open scoped Topology ContDiff

noncomputable section

private def transition (s : ℝ) := Real.smoothTransition (2*s - 1/2)

private theorem transition_smooth : ContDiff ℝ ∞ transition := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

private theorem transition_mono : Monotone transition :=
  fun a b h => Real.smoothTransition.monotone (by linarith only [h] : 2*a - 1/2 ≤ 2*b - 1/2)

private theorem transition_left {s : ℝ} (h : s ≤ 1/4) : transition s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem transition_right {s : ℝ} (h : 3/4 ≤ s) : transition s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Smooth increasing traversal of one edge. Its endpoint speeds are both a. -/
private def edgeClock (a s : ℝ) := a*s + (1-a)*transition s

private theorem clock_smooth (a : ℝ) : ContDiff ℝ ∞ (edgeClock a) := by
  exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul transition_smooth)

private theorem clock_mono {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : StrictMono (edgeClock a) :=
  (show StrictMono (fun t : ℝ => a*t) from fun _ _ h => mul_lt_mul_of_pos_left h ha).add_monotone
    (fun _ _ h => mul_le_mul_of_nonneg_left (transition_mono h) (sub_nonneg.mpr h1))

private theorem clock_zero (a : ℝ) : edgeClock a 0 = 0 := by
  simp [edgeClock, transition_left (s := 0) (by norm_num)]

private theorem clock_one (a : ℝ) : edgeClock a 1 = 1 := by
  simp [edgeClock, transition_right (s := 1) (by norm_num)]

private theorem clock_deriv_pos {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (s : ℝ) :
    0 < deriv (edgeClock a) s := by
  have d := ((hasDerivAt_id s).const_mul a).add
    (((transition_smooth.differentiable (by decide)).differentiableAt (x := s)).hasDerivAt.const_mul (1-a))
  have eq : deriv (edgeClock a) s = a*1+(1-a)*deriv transition s := d.deriv
  rw [eq]
  exact add_pos_of_pos_of_nonneg (by simpa using ha)
    (mul_nonneg (sub_nonneg.mpr h1) transition_mono.deriv_nonneg)

/-- Periodically reparametrize the straight edges of a polygon. -/
def edgeTime (speed : ℤ → ℝ) (t : ℝ) := (⌊t⌋ : ℝ) + edgeClock (speed ⌊t⌋) (t - ⌊t⌋)

private theorem time_floor (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) (t : ℝ) :
    ⌊edgeTime speed t⌋ = ⌊t⌋ := by
  have hm := clock_mono (h ⌊t⌋).1 (h ⌊t⌋).2
  have h0 := hm.monotone (sub_nonneg.mpr (Int.floor_le t))
  have h1 := hm (show t - (⌊t⌋ : ℝ) < 1 by linarith only [Int.lt_floor_add_one t])
  rw [clock_zero] at h0
  rw [clock_one] at h1
  exact Int.floor_eq_iff.mpr ⟨le_add_of_nonneg_right h0, add_lt_add_right h1 _⟩

theorem edgeTime_injective (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) : Injective (edgeTime speed) := by
  intro s t he
  have hk : ⌊s⌋ = ⌊t⌋ := by simpa only [time_floor speed h] using congrArg Int.floor he
  simp only [edgeTime,hk,add_right_inj] at he
  exact sub_left_inj.mp ((clock_mono (h _).1 (h _).2).injective he)

theorem edgeTime_mem (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) (n : ℕ) (t : ℝ) :
    edgeTime speed t ∈ Ico 0 (n : ℝ) ↔ t ∈ Ico 0 (n : ℝ) := by
  have mem (x : ℝ) : x ∈ Ico 0 (n : ℝ) ↔ 0 ≤ ⌊x⌋ ∧ ⌊x⌋ < (n : ℤ) := by
    simp only [mem_Ico, Int.floor_nonneg, Int.floor_lt, Int.cast_natCast]
  rw [mem, mem, time_floor speed h]

theorem edgeTime_image (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) (n : ℕ) :
    edgeTime speed '' Ico 0 (n : ℝ) = Ico 0 (n : ℝ) := by
  apply Subset.antisymm (image_subset_iff.mpr fun t => (edgeTime_mem speed h n _).mpr)
  intro y hy
  let k := ⌊y⌋
  have hy0 : 0 ≤ y - k := sub_nonneg.mpr (Int.floor_le _)
  have hy1 : y - (k : ℝ) < 1 := Int.fract_lt_one y
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) (clock_smooth (speed k)).continuous.continuousOn
    (show y - k ∈ Icc _ _ by rw [clock_zero, clock_one]; exact ⟨hy0,hy1.le⟩)
  have hs1 : s < 1 := hs.2.lt_of_ne (fun heq => by rw [heq,clock_one] at he; linarith)
  have hk : ⌊(k : ℝ)+s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith only [hs.1], by linarith only [hs1]⟩
  have ht : edgeTime speed ((k : ℝ) + s) = y := by simp [edgeTime,hk,he]
  exact ⟨_, (edgeTime_mem speed h n _).mp (ht ▸ hy), ht⟩

theorem edgeTime_period {speed : ℤ → ℝ} {n : ℕ} (h : Periodic speed (n : ℤ)) (t : ℝ) :
    edgeTime speed (t+n) = edgeTime speed t + n := by
  simp only [edgeTime, Int.floor_add_natCast, h _, Int.cast_add, Int.cast_natCast, add_sub_add_right_eq_sub]
  ring

theorem edgeTime_int (speed : ℤ → ℝ) (i : ℤ) : edgeTime speed i = i := by
  simp [edgeTime, clock_zero]

private theorem openEdge_time (speed : ℤ → ℝ) {t : ℝ} (ht : (⌊t⌋ : ℝ) < t) :
    edgeTime speed =ᶠ[𝓝 t] fun u => (⌊t⌋ : ℝ) + edgeClock (speed ⌊t⌋) (u - ⌊t⌋) := by
  filter_upwards [Ioo_mem_nhds ht (Int.lt_floor_add_one t)] with u hu
  simp [edgeTime, Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩]

theorem speedPath_corner (v : ℤ → R3) (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) (i : ℤ) :
    (edgePath v ∘ edgeTime speed) =ᶠ[𝓝 (i : ℝ)] fun t => corner (v i)
      (speed (i-1) • (v i - v (i-1))) (speed i • (v (i+1) - v i)) (t-i) := by
  filter_upwards [Ioo_mem_nhds (show (i : ℝ)-1/4 < i by linarith) (show (i : ℝ) < i+1/4 by linarith)]
    with t ht
  simp only [comp_apply, edgePath, time_floor speed h]
  by_cases hh : (i : ℝ) ≤ t
  · have hk : ⌊t⌋ = i := Int.floor_eq_iff.mpr ⟨hh,by linarith only [ht.2]⟩
    rw [corner_of_nonneg _ _ _ (sub_nonneg.mpr hh)]
    simp [edgeTime, hk, edgeClock, transition_left (by linarith only [ht.2] : t-i ≤ 1/4),smul_smul,mul_comm]
  · have hk : ⌊t⌋ = i-1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith only [ht.1],
        by push_cast; linarith only [lt_of_not_ge hh]⟩
    rw [corner_of_nonpos _ _ _ (sub_nonpos.mpr (le_of_not_ge hh))]
    simp only [edgeTime, hk, sub_add_cancel, Int.cast_sub, Int.cast_one, add_sub_cancel_left,
      edgeClock, transition_right (by linarith only [ht.1] : 3/4 ≤ t-((i : ℝ)-1)), mul_one, smul_smul]
    module

theorem speedPath_regular {v : ℤ → R3} (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1)
    {t : ℝ} (ht : (⌊t⌋ : ℝ) < t) (hreg : v (⌊t⌋+1) - v ⌊t⌋ ≠ 0) :
    regularAt (edgePath v ∘ edgeTime speed) t := by
  let k := ⌊t⌋
  let g := fun u : ℝ => edgeClock (speed k) (u - k)
  have hc : ContDiff ℝ ∞ g := (clock_smooth _).comp (contDiff_id.sub contDiff_const)
  have hd : 0 < deriv g t := by
    have d := (((clock_smooth (speed k)).differentiable (by decide)).differentiableAt (x := t-k)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const (k : ℝ))
    have eq : deriv g t = deriv (edgeClock (speed k)) (t-k) * 1 := d.deriv
    rw [eq, mul_one]
    exact clock_deriv_pos (h k).1 (h k).2 (t-k)
  apply regularAt_congr (q := fun u => v k + g u • (v (k+1) - v k))
  · filter_upwards [openEdge_time speed ht, Ioo_mem_nhds ht (Int.lt_floor_add_one t)] with u hu hmem
    have hk : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hmem.1.le,hmem.2⟩
    simp only [comp_apply, edgePath, time_floor speed h, hk]
    rw [hu]
    simp only [k, g, add_sub_cancel_left]
  · refine ⟨contDiffAt_const.add (hc.contDiffAt.smul contDiffAt_const), ?_⟩
    have hd' := ((((hc.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt.smul_const
      (v (k+1) - v k)).const_add (v k)).deriv
    exact hd'.trans_ne (smul_ne_zero hd.ne' hreg)

theorem continuous_speedPath (v : ℤ → R3) (speed : ℤ → ℝ) (h : ∀ i, speed i ∈ Ioc 0 1) :
    Continuous (edgePath v ∘ edgeTime speed) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rcases (Int.floor_le s).lt_or_eq with hs | hs
  · apply ContinuousAt.comp (continuous_edgePath _).continuousAt
    apply ContinuousAt.congr _ (openEdge_time speed hs).symm
    exact continuousAt_const.add ((clock_smooth _).continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const))
  · rw [← hs]
    apply ContinuousAt.congr _ (speedPath_corner v speed h ⌊s⌋).symm
    unfold corner
    fun_prop

end
end Submission.Lib.PolygonRounding
