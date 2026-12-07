import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonClocks

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.PolygonMotion Lib.OrientedPolygonMoves
noncomputable section

def leftTime (n : ℕ) (t : ℝ) : ℝ := (⌊t*n⌋:ℝ)/n
def rightTime (n : ℕ) (t : ℝ) : ℝ := ((⌊t*n⌋:ℝ)+1)/n

/-- Linear interpolation using the two consecutive samples surrounding a real time. -/
def interpolate {E : Type*} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (n : ℕ) (t : ℝ) : E :=
  lineMap (f (leftTime n t)) (f (rightTime n t)) (Int.fract (t*n))

theorem sample_interpolates {f : ℝ → R3} (per : Periodic f 1) {n : ℕ} (hn : 3 ≤ n) :
    loop (sample f n hn) = interpolate f n := by
  funext t
  simp only [loop,sample_length,pl_floor,edgeVelocity,sample_vertex per hn,Int.cast_add,Int.cast_one,
    interpolate,rightTime,leftTime,lineMap_apply_module']
  exact add_comm _ _

theorem time_bounds {n : ℕ} (hn : 0 < n) (t : ℝ) :
    leftTime n t ≤ t ∧ t < rightTime n t ∧ rightTime n t - leftTime n t = 1/(n:ℝ) := by
  have r : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨(div_le_iff₀ r).mpr (Int.floor_le _),(lt_div_iff₀ r).mpr (Int.lt_floor_add_one _),
    by unfold rightTime leftTime; ring⟩

theorem times_in_ball {n : ℕ} (hn : 0 < n) {t s r : ℝ} (mesh : 1/(n:ℝ) < r)
    (near : dist t s ≤ r) : leftTime n t ∈ Metric.ball s (2*r) ∧ rightTime n t ∈ Metric.ball s (2*r) := by
  obtain ⟨lo,hi,len⟩ := time_bounds hn t
  have l : dist (leftTime n t) t < r := by rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lo),neg_sub]; linarith
  have h : dist (rightTime n t) t < r := by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi.le)]; linarith
  simp only [Metric.mem_ball,two_mul]
  exact ⟨(dist_triangle _ t _).trans_lt (add_lt_add_of_lt_of_le l near),
    (dist_triangle _ t _).trans_lt (add_lt_add_of_lt_of_le h near)⟩

/-- Interpolation preserves strict order whenever the four bracketing
samples lie in the same ordered part of the source arc. -/
theorem interpolate_strict {f : ℝ → ℝ} {S : Set ℝ} (h : StrictMonoOn f S)
    {n : ℕ} (hn : 0 < n) {s t : ℝ} (st : s < t)
    (hs : leftTime n s ∈ S ∧ rightTime n s ∈ S) (ht : leftTime n t ∈ S ∧ rightTime n t ∈ S) :
    interpolate f n s < interpolate f n t := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have cpos (u : ℝ) : leftTime n u < rightTime n u :=
    (time_bounds hn u).1.trans_lt (time_bounds hn u).2.1
  have bounds (u : ℝ) (hu : leftTime n u ∈ S ∧ rightTime n u ∈ S) :
      f (leftTime n u) ≤ interpolate f n u ∧ interpolate f n u < f (rightTime n u) := by
    let a := f (leftTime n u)
    let b := f (rightTime n u)
    have ab : a < b := h hu.1 hu.2 (cpos u)
    change a ≤ lineMap a b (Int.fract (u*n)) ∧ lineMap a b (Int.fract (u*n)) < b
    rw [lineMap_apply_module',smul_eq_mul]
    constructor
    · linarith only [mul_nonneg (Int.fract_nonneg (u*n)) (sub_nonneg.mpr ab.le)]
    · linarith only [mul_pos (sub_pos.mpr (Int.fract_lt_one (u*n))) (sub_pos.mpr ab)]
  rcases (Int.floor_mono (mul_le_mul_of_nonneg_right st.le npos.le)).eq_or_lt with e|lt
  · have el : leftTime n s = leftTime n t := by simp only [leftTime,e]
    have er : rightTime n s = rightTime n t := by simp only [rightTime,e]
    have increase : Int.fract (s*n) < Int.fract (t*n) := by
      simp only [Int.fract,e,sub_lt_sub_iff_right]
      exact mul_lt_mul_of_pos_right st npos
    have ends := h ht.1 ht.2 (cpos t)
    simp only [interpolate,el,er,lineMap_apply_module',smul_eq_mul,add_lt_add_iff_right]
    exact mul_lt_mul_of_pos_right increase (sub_pos.mpr ends)
  · have le : rightTime n s ≤ leftTime n t := by
      apply div_le_div_of_nonneg_right _ npos.le
      exact_mod_cast (show ⌊s*n⌋+1 ≤ ⌊t*n⌋ by omega)
    exact (bounds s hs).2.trans_le ((h.monotoneOn hs.2 ht.1 le).trans (bounds t ht).1)

theorem project_interpolate (f : ℝ → R3) (L : R3 →L[ℝ] ℝ) (n : ℕ) (t : ℝ) :
    L (interpolate f n t) = interpolate (L ∘ f) n t := by
  simp only [interpolate,lineMap_apply_module,map_add,map_smul,comp_apply]

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
