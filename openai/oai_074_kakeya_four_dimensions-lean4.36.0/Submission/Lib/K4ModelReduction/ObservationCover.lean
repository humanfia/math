import Submission.Lib.K4QuadraticSublevel

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
The terminal observation-space measure bound in Theorem 2.17. A ball of
radius `2δ` occupies base volume `O(δ³)` and only ten hidden bins of width `δ`.
-/

namespace Submission.Lib.K4ModelReduction

open MeasureTheory Metric Set
open scoped ENNReal

def observedBase (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => x i.castSucc)

theorem observedBase_norm_le (x : EuclideanSpace ℝ (Fin 4)) : ‖observedBase x‖ ≤ ‖x‖ := by
  have h : ‖x‖ ^ 2 = ‖observedBase x‖ ^ 2 + (x 3) ^ 2 := by
    calc
      ‖x‖ ^ 2 = ∑ i : Fin 4, (x i) ^ 2 := EuclideanSpace.real_norm_sq_eq _
      _ = (∑ i : Fin 3, (x i.castSucc) ^ 2) + (x 3) ^ 2 := Fin.sum_univ_castSucc _
      _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  nlinarith [sq_nonneg (x 3), norm_nonneg x, norm_nonneg (observedBase x)]

theorem observedBase_dist_le (x y : EuclideanSpace ℝ (Fin 4)) :
    dist (observedBase x) (observedBase y) ≤ dist x y := by
  have heq : observedBase (x - y) = observedBase x - observedBase y := by ext i; rfl
  rw [dist_eq_norm, dist_eq_norm, ← heq]
  exact observedBase_norm_le _

/-- Hidden bins that can meet the enlarged ball at a given scalar center. -/
noncomputable def hiddenBins (w δ : ℝ) : Set ℤ := (fun x : ℝ => ⌊x / δ⌋) '' closedBall w (2 * δ)

theorem hiddenBins_finite_and_card (w : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (hiddenBins w δ).Finite ∧ ((hiddenBins w δ).ncard : ℝ) ≤ 10 := by
  have hdiam : ∀ x ∈ closedBall w (2 * δ), ∀ y ∈ closedBall w (2 * δ), dist x y ≤ 4 * δ := by
    intro x hx y hy
    have htri := dist_triangle x w y
    have hx' := mem_closedBall.mp hx
    have hy' := mem_closedBall.mp hy
    rw [dist_comm w y] at htri
    linarith
  have h := Submission.Lib.K4QuadraticSublevel.grid_bins_of_pairwise_dist_le
    (closedBall w (2 * δ)) (show 0 ≤ 4 * δ by positivity) hδ 0 hdiam
  have heq : 2 * (4 * δ) / δ + 2 = (10 : ℝ) := by field_simp; ring
  refine ⟨by simpa only [sub_zero, hiddenBins] using h.1, ?_⟩
  simpa only [sub_zero, hiddenBins, heq] using h.2

theorem hiddenBins_count_le (w : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Measure.count (hiddenBins w δ) ≤ (10 : ℝ≥0∞) := by
  obtain ⟨hfin, hcard⟩ := hiddenBins_finite_and_card w hδ
  rw [Measure.count_apply_finite _ hfin]
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  exact_mod_cast hcard

/-- A measurable cover for the time/base/hidden-bin observations of the
enlarged covering balls. -/
noncomputable def terminalObservationCover {m : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin 4)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × ℤ) :=
  ⋃ j, closedBall (observedBase (z j)) (2 * δ) ×ˢ hiddenBins (z j 3) δ

theorem terminalObservationCover_measurable {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 4)) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet (terminalObservationCover z δ) := by
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_closedBall.prod (hiddenBins_finite_and_card (z j 3) hδ).1.measurableSet

/-- The observation of every point of the enlarged cover is in the
preceding measurable observation cover. -/
theorem mem_terminalObservationCover {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 4)) (δ : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (hx : x ∈ ⋃ j, ball (z j) (2 * δ)) :
    (observedBase x, ⌊x 3 / δ⌋) ∈ terminalObservationCover z δ := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hdist : dist x (z j) < 2 * δ := mem_ball.mp hj
  have hcoord : dist (x 3) (z j 3) ≤ dist x (z j) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (x - z j) 3
  apply mem_iUnion.mpr
  refine ⟨j, ?_, ?_⟩
  · exact ((observedBase_dist_le x (z j)).trans hdist.le : dist _ _ ≤ _)
  · exact ⟨x 3, hcoord.trans hdist.le, rfl⟩

/-- Uniform terminal observation-space volume bound, independent of all
ball centers and of the witnessing trajectories. -/
theorem terminalObservationCover_volume {m : ℕ}
    (z : Fin m → EuclideanSpace ℝ (Fin 4)) {δ : ℝ} (hδ : 0 < δ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count)
      (terminalObservationCover z δ) ≤
        ENNReal.ofReal ((m : ℝ) * (320 * Real.pi / 3) * δ ^ 3) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (Measure.count : Measure ℤ)
  have hcell (j : Fin m) :
      μ (closedBall (observedBase (z j)) (2 * δ) ×ˢ hiddenBins (z j 3) δ) ≤
        ENNReal.ofReal ((320 * Real.pi / 3) * δ ^ 3) := by
    rw [show μ = (volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count from rfl,
      Measure.prod_prod]
    calc
      volume (closedBall (observedBase (z j)) (2 * δ)) * Measure.count (hiddenBins (z j 3) δ) ≤
          volume (closedBall (observedBase (z j)) (2 * δ)) * 10 :=
        mul_le_mul_right (hiddenBins_count_le (z j 3) hδ) _
      _ = _ := by
        have hten : (10 : ℝ≥0∞) = ENNReal.ofReal (10 : ℝ) := by norm_num
        rw [EuclideanSpace.volume_closedBall_fin_three, hten,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  calc
    μ (terminalObservationCover z δ) ≤
        ∑ j, μ (closedBall (observedBase (z j)) (2 * δ) ×ˢ hiddenBins (z j 3) δ) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin m, ENNReal.ofReal ((320 * Real.pi / 3) * δ ^ 3) :=
      Finset.sum_le_sum fun j _ => hcell j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1
      ring

end Submission.Lib.K4ModelReduction
