module

public import Poincare.Geometrization.Chapter04.BalancedMidpoint

@[expose] public section

/-!
# GC blueprint, Chapter 4: the rank-one seed for the finite hierarchy

This file isolates the first step of AC28.  Every nonempty open subset of a
non-singleton metric length space contains two distinct anchors and a center
at which their hyperbolic comparison angle is arbitrarily close to `π`.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The rank-one seed used in AC28.  All three points lie in the prescribed
open set, so the result can be inserted into any comparison region containing
that set. -/
theorem exists_rankOne_almostOpposite_pair
    {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X)
    {O : Set X} (hOopen : IsOpen O) (hOnonempty : O.Nonempty)
    {tau : ℝ} (htau : 0 < tau) (htauOne : tau ≤ 1) :
    ∃ q a b : X,
      q ∈ O ∧ a ∈ O ∧ b ∈ O ∧ a ≠ b ∧
        Real.pi - tau < hyperbolicComparisonAngle q a b := by
  obtain ⟨p, hpO⟩ := hOnonempty
  obtain ⟨rho, hrho, hballO⟩ :=
    Metric.isOpen_iff.mp hOopen p hpO
  obtain ⟨w, hwp⟩ := exists_ne p
  have hpw : 0 < dist p w := dist_pos.mpr hwp.symm
  let t : ℝ := min (dist p w / 2) (min (1 / 2) (rho / 4))
  have ht : 0 < t := by
    dsimp only [t]
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have ht_le_dist : t ≤ dist p w := by
    calc
      t ≤ dist p w / 2 := min_le_left _ _
      _ ≤ dist p w := by linarith
  obtain ⟨y, hpy, _hyTail⟩ :=
    hX.exists_radial_predecessor p w (r := t) (ε := 1)
      ht.le ht_le_dist (by norm_num)
  have hpyPos : 0 < dist p y := by simpa only [hpy] using ht
  have hpyOne : dist p y ≤ 1 := by
    rw [hpy]
    have htHalf : t ≤ 1 / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have htRho : t ≤ rho / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hyO : y ∈ O := by
    apply hballO
    rw [Metric.mem_ball, dist_comm, hpy]
    linarith
  obtain ⟨z, s, hpz, _hyz, _hsLower, hsNu, hsThree, hangle⟩ :=
    exists_balancedAlmostMidpoint hX hpyPos hpyOne htau htauOne
  have hsThree' : s < 3 * dist p y / 4 := hsNu.trans_le hsThree
  have hzO : z ∈ O := by
    apply hballO
    rw [Metric.mem_ball, dist_comm, hpz]
    rw [hpy] at hsThree'
    linarith
  exact ⟨z, p, y, hzO, hpO, hyO, dist_pos.mp hpyPos, hangle⟩

end

end Poincare.Geometrization.Chapter04
