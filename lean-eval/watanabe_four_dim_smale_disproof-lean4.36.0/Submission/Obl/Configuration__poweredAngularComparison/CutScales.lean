import Submission.Obl.Configuration__poweredAngularComparison.ScaleLimits

/-!
# Leading and bounded vertex positions on a radial face

Set the vanishing ratio to one and separate the gap weights above and below
it. Differences of the leading positions give all crossing directions.
Differences of the bounded positions give the directions of every internal edge.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Finset Set Filter Topology NormedSpace
open Submission.Lib.TetrahedronIntegral
open scoped BigOperators ContDiff

noncomputable section

def reset (k : Fin 16) (s : Ratios) : Ratios := Function.update s k 1
def Simple (k : Fin 16) (s : Ratios) : Prop := s k = 0 ∧ ∀ i, i ≠ k → 0 < s i

theorem reset_pos {k : Fin 16} {s : Ratios} (h : Simple k s) (j : Fin 16) : 0 < reset k s j := by
  by_cases hj : j = k
  · simp [reset,hj]
  · simpa [reset,hj] using h.2 j hj

theorem simple_nonneg {k : Fin 16} {s : Ratios} (h : Simple k s) (j : Fin 16) : 0 ≤ s j := by
  rcases eq_or_ne j k with rfl | hj
  · rw [h.1]
  · exact (h.2 _ hj).le

theorem smooth_reset (k : Fin 16) : ContDiff ℝ ∞ (reset k) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = k
  · simpa [reset,h] using (contDiff_const (c := (1 : ℝ)) : ContDiff ℝ ∞ (fun _ : Ratios ↦ (1 : ℝ)))
  · simpa [reset,h] using (contDiff_apply ℝ (fun _ : Fin 16 ↦ ℝ) i)

theorem segment_reset {k : Fin 16} (a b : ℕ) (s : Ratios) (h : ¬(a ≤ k.val ∧ k.val < b)) :
    segment a b (reset k s) = segment a b s := by
  apply prod_congr rfl
  intro i hi
  have hn : i ≠ k := by intro he; subst i; exact h (Finset.mem_filter.mp hi).2
  exact Function.update_of_ne hn _ _

theorem segment_at_zero {k : Fin 16} {a b : ℕ} {s : Ratios} (hz : s k = 0) (h : a ≤ k.val ∧ k.val < b) :
    segment a b s = 0 :=
  Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨mem_univ _,h⟩) hz

theorem segment_off_pos {k : Fin 16} (a b : ℕ) {s : Ratios} (hs : Simple k s) (h : ¬(a ≤ k.val ∧ k.val < b)) :
    0 < segment a b s := segment_reset a b s h ▸ segment_pos (reset_pos hs) a b

def small (O : Order) (k : Fin 16) (v w : Fin 5) : Prop := (peak O v w).val ≤ k.val
def cutScale (O : Order) (k : Fin 16) (v w : Fin 5) (s : Ratios) := level (O.rank none) (peak O v w) (reset k s)

def highPos (O : Order) (k : Fin 16) (v : Fin 5) (s : Ratios) : E :=
  anchored O (fun g ↦ if k.val < (O.rank (some g)).val then gapSize O g (reset k s) else 0) v

def lowPos (O : Order) (k : Fin 16) (v : Fin 5) (s : Ratios) : E :=
  anchored O (fun g ↦ if (O.rank (some g)).val ≤ k.val then gapSize O g (reset k s) else 0) v

theorem smoothAt_anchored (O : Order) {L : Gap → Ratios → ℝ} {s : Ratios} (h : ∀ g, ContDiffAt ℝ ∞ (L g) s)
    (v : Fin 5) : ContDiffAt ℝ ∞ (fun t ↦ anchored O (fun g ↦ L g t) v) s := by
  have hw (w : Fin 5) : ContDiffAt ℝ ∞ (fun t ↦ weighted O (fun g ↦ L g t) w) s := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp (f := fun t d ↦
      ∑ j : Fin 4, if j.val < (O.place d w).val then L (d,j) t else 0)
    apply contDiffAt_pi.mpr
    intro d
    apply ContDiffAt.sum
    intro j _
    split_ifs
    · exact h _
    · exact contDiffAt_const
  exact (hw v).sub (hw 0)

theorem smoothAt_highPos (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s) (v : Fin 5) :
    ContDiffAt ℝ ∞ (highPos O k v) s := by
  apply smoothAt_anchored
  intro g
  split_ifs
  · exact (smoothAt_level (reset_pos hs) _ _).comp s (smooth_reset k).contDiffAt
  · exact contDiffAt_const

theorem smoothAt_lowPos (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s) (v : Fin 5) :
    ContDiffAt ℝ ∞ (lowPos O k v) s := by
  apply smoothAt_anchored
  intro g
  split_ifs
  · exact (smoothAt_level (reset_pos hs) _ _).comp s (smooth_reset k).contDiffAt
  · exact contDiffAt_const

theorem cutScale_pos (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s) (v w : Fin 5) :
    0 < cutScale O k v w s := level_pos (reset_pos hs) _ _

theorem highPos_zero (O : Order) (k : Fin 16) (s : Ratios) : highPos O k 0 s = 0 := sub_self _
theorem lowPos_zero (O : Order) (k : Fin 16) (s : Ratios) : lowPos O k 0 s = 0 := sub_self _

theorem highPos_eq (O : Order) {k : Fin 16} {v w : Fin 5} (h : small O k v w) (s : Ratios) :
    highPos O k w s = highPos O k v s := by
  apply sub_eq_zero.mp
  rw [highPos,highPos,anchored_delta,← zero_smul ℝ (unitVector O v w s)]
  apply weighted_delta
  intro g hg
  have hl : (O.rank (some g)).val ≤ k.val := (show (O.rank (some g)).val ≤ (peak O v w).val from rank_le_peak O hg).trans h
  simp [not_lt.mpr hl]

theorem lowPos_sub (O : Order) {k : Fin 16} {v w : Fin 5} {s : Ratios} (hs : Simple k s) (h : small O k v w) :
    lowPos O k w s - lowPos O k v s = cutScale O k v w s • unitVector O v w s := by
  rw [lowPos,lowPos,anchored_delta]
  apply weighted_delta
  intro g hg
  have hl := rank_le_peak O hg
  rw [ite_eq_left ((show (O.rank (some g)).val ≤ (peak O v w).val from hl).trans h),gapSize,level_ratio (reset_pos hs) hl,mul_comm,cutScale,
    segment_reset _ _ s (by unfold small at h; omega)]

theorem highPos_sub (O : Order) {k : Fin 16} {v w : Fin 5} {s : Ratios} (hs : Simple k s) (h : ¬small O k v w) :
    highPos O k w s - highPos O k v s = cutScale O k v w s • unitVector O v w s := by
  rw [highPos,highPos,anchored_delta]
  apply weighted_delta
  intro g hg
  rcases lt_or_ge k.val (O.rank (some g)).val with hl | hl
  · rw [ite_eq_left hl,gapSize,level_ratio (reset_pos hs) (rank_le_peak O hg),mul_comm,cutScale,
      segment_reset _ _ s (by omega)]
  · rw [ite_eq_right (not_lt.mpr hl),segment_at_zero hs.1 ⟨hl,lt_of_not_ge h⟩,mul_zero]

theorem highPos_eq_iff (O : Order) {k : Fin 16} {v w : Fin 5} (hn : v ≠ w) {s : Ratios} (hs : Simple k s) :
    highPos O k w s = highPos O k v s ↔ small O k v w := by
  refine ⟨fun he ↦ ?_,fun h ↦ highPos_eq O h s⟩
  by_contra h
  exact smul_ne_zero (cutScale_pos O hs v w).ne' (unitVector_ne O hn (simple_nonneg hs))
    ((highPos_sub O hs h).symm.trans (sub_eq_zero.mpr he))

theorem denominator_face (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s) (v w : Fin 5) :
    denominator O v w s = 0 ↔ (O.rank none).val ≤ k.val ∧ ¬small O k v w := by
  constructor
  · intro he
    by_contra hp
    exact (segment_off_pos (O.rank none) (peak O v w) hs (by simpa [small] using hp)).ne' he
  · rintro ⟨hc,h⟩
    exact segment_at_zero hs.1 ⟨hc,lt_of_not_ge h⟩

theorem small_radius_zero (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s)
    (hfin : k.val < (O.rank none).val) {v w : Fin 5} (h : small O k v w) : radius O v w s = 0 := by
  simp [radius,level,segment_at_zero hs.1 ⟨h,hfin⟩]

theorem level_cutScale (O : Order) {k : Fin 16} {v w : Fin 5} {s : Ratios} (hs : Simple k s)
    (h : (k.val < (O.rank none).val ∧ ¬small O k v w) ∨ ((O.rank none).val ≤ k.val ∧ small O k v w)) :
    level (O.rank none) (peak O v w) s = cutScale O k v w s := by
  unfold cutScale level small at *
  rw [segment_reset _ _ _ (by omega),segment_reset _ _ _ (by omega)]

theorem finite_rationalPoint (O : Order) {k : Fin 16} {s : Ratios} (hs : Simple k s)
    (hfin : k.val < (O.rank none).val) (v : Fin 5) : rationalPoint O v s = highPos O k v s := by
  by_cases h : small O k 0 v
  · rw [highPos_eq O h s,highPos_zero,rationalPoint,level,segment_at_zero hs.1 ⟨h,hfin⟩,zero_div,zero_smul]
  · have he := highPos_sub O hs h
    rw [highPos_zero,sub_zero] at he
    exact (congrArg (· • unitVector O 0 v s) (level_cutScale O hs (Or.inl ⟨hfin,h⟩))).trans he.symm

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
