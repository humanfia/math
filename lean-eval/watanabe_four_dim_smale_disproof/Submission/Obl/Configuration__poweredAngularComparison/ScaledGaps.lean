import Submission.Obl.Configuration__poweredAngularComparison.ChartCover

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Finset
open Submission.Lib.TetrahedronIntegral
open scoped BigOperators ContDiff

noncomputable section

def weighted (O : Order) (L : Gap → ℝ) (v : Fin 5) : E := WithLp.toLp 2 (fun d ↦
  ∑ j : Fin 4, if j.val < (O.place d v).val then L (d,j) else 0)

def anchored (O : Order) (L : Gap → ℝ) (v : Fin 5) := weighted O L v - weighted O L 0

def numerator (O : Order) (v w : Fin 5) := segment (peak O v w) (O.rank none)
def denominator (O : Order) (v w : Fin 5) := segment (O.rank none) (peak O v w)

def delta (O : Order) (L : Gap → ℝ) (v w : Fin 5) (d : Fin 4) : ℝ :=
  orient O v w d * ∑ j : Fin 4, if crosses O v w (d,j) then L (d,j) else 0

theorem weighted_sub_apply (O : Order) (L : Gap → ℝ) (v w : Fin 5) (d : Fin 4) :
    (weighted O L w - weighted O L v) d = delta O L v w d := by
  change (∑ j : Fin 4, if j.val < (O.place d w).val then L (d,j) else 0) -
    (∑ j : Fin 4, if j.val < (O.place d v).val then L (d,j) else 0) = _
  rw [← Finset.sum_sub_distrib,delta,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if j.val < (O.place d w).val then L (d,j) else 0) - _ =
    (if O.place d v ≤ O.place d w then (1 : ℝ) else -1) *
      (if min (O.place d v).val (O.place d w).val ≤ j.val ∧ j.val < max (O.place d v).val (O.place d w).val then L (d,j) else 0)
  split_ifs <;> first | omega | ring

theorem weighted_delta (O : Order) (L : Gap → ℝ) (v w : Fin 5) (s : Ratios) (c : ℝ)
    (h : ∀ g : Gap, crosses O v w g → L g = c * segment (O.rank (some g)) (peak O v w) s) :
    weighted O L w - weighted O L v = c • unitVector O v w s := by
  ext d
  rw [weighted_sub_apply]
  change orient O v w d * _ = c * (orient O v w d * _)
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hc : crosses O v w (d,j)
    · simp only [ite_eq_left hc,h _ hc]
    · simp only [ite_eq_right hc,mul_zero]

theorem anchored_delta (O : Order) (L : Gap → ℝ) (v w : Fin 5) :
    anchored O L w - anchored O L v = weighted O L w - weighted O L v := by
  simp [anchored]

theorem unitVector_norm (O : Order) {v w : Fin 5} (hvw : v ≠ w) {s : Ratios} (hs : ∀ k, 0 ≤ s k) :
    1 ≤ ‖unitVector O v w s‖ := by
  obtain ⟨⟨d,j⟩,hm,hj⟩ := Finset.exists_mem_eq_sup _ (crossed_nonempty O hvw) (fun g ↦ O.rank (some g))
  have hj' : O.rank (some (d,j)) = peak O v w := hj.symm
  have hc := (Finset.mem_filter.mp hm).2
  let f (k : Fin 4) := if crosses O v w (d,k) then segment (O.rank (some (d,k))) (peak O v w) s else 0
  have hnon (k : Fin 4) : 0 ≤ f k := by dsimp [f]; split_ifs; exacts [segment_nonneg hs _ _,le_rfl]
  have he : f j = 1 := by simp [f,hc,hj',segment_empty le_rfl]
  have hle := Finset.single_le_sum (f := f) (fun k _ ↦ hnon k) (mem_univ j)
  rw [he] at hle
  apply le_trans _ (PiLp.norm_apply_le (unitVector O v w s) d)
  change 1 ≤ ‖orient O v w d * ∑ k, f k‖
  rw [norm_mul,show ‖orient O v w d‖ = 1 by unfold orient; split <;> norm_num,one_mul,
    Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one hle)]
  exact hle

theorem num_or_den (O : Order) (v w : Fin 5) :
    numerator O v w = (fun _ ↦ 1) ∨ denominator O v w = (fun _ ↦ 1) := by
  rcases le_total (O.rank none) (peak O v w) with h | h
  · exact Or.inl (funext (segment_empty h))
  · exact Or.inr (funext (segment_empty h))

theorem cross_triangle (O : Order) {v w y : Fin 5} {g : Gap} (hg : crosses O v w g) :
    crosses O v y g ∨ crosses O y w g := by
  unfold crosses at *
  omega

theorem peak_triangle (O : Order) (v w y : Fin 5) : peak O v w ≤ max (peak O v y) (peak O y w) := by
  apply Finset.sup_le
  intro g hg
  rcases cross_triangle O ((Finset.mem_filter.mp hg).2) (y := y) with h | h
  · exact (rank_le_peak O h).trans (le_max_left ..)
  · exact (rank_le_peak O h).trans (le_max_right ..)

theorem peak_comm (O : Order) (v w : Fin 5) : peak O v w = peak O w v := by
  simp only [peak,crossed,crosses,min_comm (O.place _ v).val (O.place _ w).val,
    max_comm (O.place _ v).val (O.place _ w).val]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
