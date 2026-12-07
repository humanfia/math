module

public import Poincare.Geometrization.Chapter04.RoughCompactness

@[expose] public section

/-!
# GC blueprint, Chapter 4: the zero-dimensional branch

This file formalizes AC18.  A nonconstant path out of the center realizes a
nondegenerate interval under the distance-to-center map.  Since that map is
one-Lipschitz, the surrounding ball has Hausdorff dimension at least one.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- In a length space, a ball of Hausdorff dimension strictly below one
contains no evidence of a second point anywhere in the space. -/
theorem eq_center_of_dimH_ball_lt_one
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {L : ℝ} (hL : 0 < L)
    (hDim : dimH (Metric.ball p L) < 1) (q : X) : q = p := by
  by_contra hqp
  have hpq : p ≠ q := Ne.symm hqp
  have hdist : 0 < dist p q := dist_pos.mpr hpq
  let a : ℝ := min L (dist p q) / 2
  have hminpos : 0 < min L (dist p q) := lt_min hL hdist
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have haL : a < L := by
    have hmin : min L (dist p q) ≤ L := min_le_left _ _
    dsimp [a]
    linarith
  have hadist : a < dist p q := by
    have hmin : min L (dist p q) ≤ dist p q := min_le_right _ _
    dsimp [a]
    linarith
  obtain ⟨γ, hγc, hγpq, _⟩ := hX.exists_finite_curve p q
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ dist p (γ t)
  have hf : Continuous f := by
    exact continuous_const.dist hγc
  have hγt0 : γ t0 = p := hγpq.1
  have hγt1 : γ t1 = q := hγpq.2
  have hf0 : f t0 = 0 := by
    change dist p (γ t0) = 0
    rw [hγt0, dist_self]
  have hf1 : f t1 = dist p q := by
    change dist p (γ t1) = dist p q
    rw [hγt1]
  have hintervalImage : Set.Icc (0 : ℝ) a ⊆
      (fun x : X ↦ dist p x) '' Metric.closedBall p a := by
    intro y hy
    have hyrange : y ∈ Set.range f := by
      apply intermediate_value_univ t0 t1 hf
      rw [hf0, hf1]
      exact ⟨hy.1, hy.2.trans hadist.le⟩
    obtain ⟨t, ht⟩ := hyrange
    refine ⟨γ t, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_comm]
      change f t ≤ a
      rw [ht]
      exact hy.2
    · change f t = y
      exact ht
  have hintervalDim : dimH (Set.Icc (0 : ℝ) a) = 1 := by
    rw [← segment_eq_Icc ha.le]
    exact Real.dimH_segment (ne_of_lt ha)
  have hclosedSub : Metric.closedBall p a ⊆ Metric.ball p L := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    exact hx.trans_lt haL
  have hone : (1 : ℝ≥0∞) ≤ dimH (Metric.ball p L) := calc
    (1 : ℝ≥0∞) = dimH (Set.Icc (0 : ℝ) a) := hintervalDim.symm
    _ ≤ dimH ((fun x : X ↦ dist p x) '' Metric.closedBall p a) :=
      dimH_mono hintervalImage
    _ ≤ dimH (Metric.closedBall p a) :=
      (LipschitzWith.dist_right p).dimH_image_le _
    _ ≤ dimH (Metric.ball p L) := dimH_mono hclosedSub
  exact (not_lt_of_ge hone) hDim

/-- **AC18.**  Set-theoretic form of the source conclusion `X = {p}`. -/
theorem univ_eq_singleton_of_dimH_ball_lt_one
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {L : ℝ} (hL : 0 < L)
    (hDim : dimH (Metric.ball p L) < 1) :
    (Set.univ : Set X) = {p} := by
  ext q
  simp only [Set.mem_univ, Set.mem_singleton_iff, true_iff]
  exact eq_center_of_dimH_ball_lt_one hX p hL hDim q

/-- Typeclass-free reusable form of AC18's singleton conclusion. -/
theorem subsingleton_of_dimH_ball_lt_one
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) (p : X) {L : ℝ} (hL : 0 < L)
    (hDim : dimH (Metric.ball p L) < 1) : Subsingleton X :=
  ⟨fun x y ↦
    (eq_center_of_dimH_ball_lt_one hX p hL hDim x).trans
      (eq_center_of_dimH_ball_lt_one hX p hL hDim y).symm⟩

end

end Poincare.Geometrization.Chapter04
