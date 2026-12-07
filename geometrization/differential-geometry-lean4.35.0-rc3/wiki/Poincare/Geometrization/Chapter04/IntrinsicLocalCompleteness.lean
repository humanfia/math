module

public import Poincare.Geometrization.Chapter04.ConditionalChart

@[expose] public section

/-!
# GC blueprint, Chapter 4: intrinsic local completeness

This file formalizes AC13.  Mathlib does not currently bundle the intrinsic
path metric of an open subset as a metric-space constructor.  The structure
`IntrinsicLengthMetricInput` therefore records the defining upper bound by
ambient curves, together with the elementary ambient lower bound and the
length-space property.  From that exact interface Lean proves the printed
four-radius argument, equality of the two closed balls, completeness, and
agreement with the ambient subspace topology.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- Source-qualified intrinsic path-metric interface.  The last field is the
defining upper bound: every ambient rectifiable curve that remains in the
region bounds the intrinsic distance of its endpoints. -/
structure IntrinsicLengthMetricInput
    {X : Type*} [MetricSpace X] (U : Set X)
    [MetricSpace (IntrinsicRegion U)] : Prop where
  intrinsic : IsIntrinsicMetricOn U
  lengthSpace : IsMetricLengthSpace (IntrinsicRegion U)
  dist_le_ambient_curveLength :
    ∀ (u v : IntrinsicRegion U) (γ : Curve 0 1 X),
      Continuous γ → γ.Joins (u : X) (v : X) →
      (∀ t, γ t ∈ U) →
      ENNReal.ofReal (dist u v) ≤ curveLength γ

/-- The intrinsic carrier and the ordinary region subtype have the same
topology. -/
def intrinsicRegionHomeomorphSubtype
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    (H : IsIntrinsicMetricOn U) : IntrinsicRegion U ≃ₜ U where
  toEquiv := IntrinsicRegion.equivSubtype U
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε, hε, fun v huv ↦ ?_⟩
    change dist (v : X) (u : X) < ε
    exact (H.ambient_le v u).trans_lt huv
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro u ε hε
    obtain ⟨ρ, hρ, hlocal⟩ := H.locally_eq
      ((IntrinsicRegion.equivSubtype U).symm u)
    change ∀ w : IntrinsicRegion U,
      dist (((IntrinsicRegion.equivSubtype U).invFun u) : X) (w : X) < ρ →
        dist ((IntrinsicRegion.equivSubtype U).invFun u) w =
          dist (((IntrinsicRegion.equivSubtype U).invFun u) : X) (w : X)
      at hlocal
    refine ⟨min ε ρ, lt_min hε hρ, fun v huv ↦ ?_⟩
    change dist (v : X) (u : X) < min ε ρ at huv
    have hamb : dist (((IntrinsicRegion.equivSubtype U).invFun u) : X)
        (((IntrinsicRegion.equivSubtype U).invFun v) : X) < ρ := by
      rw [dist_comm]
      exact huv.trans_le (min_le_right _ _)
    calc
      dist ((IntrinsicRegion.equivSubtype U).invFun v)
          ((IntrinsicRegion.equivSubtype U).invFun u) =
          dist ((IntrinsicRegion.equivSubtype U).invFun u)
            ((IntrinsicRegion.equivSubtype U).invFun v) := dist_comm _ _
      _ = dist (((IntrinsicRegion.equivSubtype U).invFun u) : X)
          (((IntrinsicRegion.equivSubtype U).invFun v) : X) := by
        exact hlocal ((IntrinsicRegion.equivSubtype U).invFun v) hamb
      _ = dist (u : X) (v : X) := rfl
      _ = dist (v : X) (u : X) := dist_comm _ _
      _ < ε := huv.trans_le (min_le_left _ _)

/-- AC13's four-radius argument: on an ambient closed `h`-ball with
`d(p,x)+4h<L`, the intrinsic and ambient distances agree. -/
theorem intrinsic_dist_eq_ambient_on_inner_closedBall
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ}
    {U : Set X} (hU : U = Metric.ball p L)
    [MetricSpace (IntrinsicRegion U)]
    (H : IntrinsicLengthMetricInput U)
    {x : X} (_hx : x ∈ U) {h : ℝ} (hh : 0 < h)
    (hbuffer : dist p x + 4 * h < L)
    (y z : IntrinsicRegion U)
    (hy : (y : X) ∈ Metric.closedBall x h)
    (hz : (z : X) ∈ Metric.closedBall x h) :
    dist y z = dist (y : X) (z : X) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro η hη
    let ε : ℝ := min η (h / 2)
    have hε : 0 < ε := by
      dsimp only [ε]
      exact lt_min hη (by linarith)
    obtain ⟨γ, hγc, hγyz, hγlen⟩ :=
      hX.exists_curve_length_lt (y : X) (z : X) hε
    have hγfinite : curveLength γ ≠ ∞ := ne_top_of_lt hγlen
    have hγlenReal : (curveLength γ).toReal <
        dist (y : X) (z : X) + ε := by
      have := (ENNReal.toReal_lt_toReal hγfinite
        (ENNReal.ofReal_ne_top)).2 hγlen
      have hnonneg : 0 ≤ dist (y : X) (z : X) + ε := by positivity
      rw [ENNReal.toReal_ofReal hnonneg] at this
      exact this
    have hyz : dist (y : X) (z : X) ≤ 2 * h := by
      have hy' := Metric.mem_closedBall.mp hy
      have hz' := Metric.mem_closedBall.mp hz
      calc
        dist (y : X) (z : X) ≤ dist (y : X) x + dist x (z : X) :=
          dist_triangle _ _ _
        _ ≤ h + h := add_le_add hy' (by simpa [dist_comm] using hz')
        _ = 2 * h := by ring
    have hγmem : ∀ t, γ t ∈ U := by
      intro t
      rw [hU, Metric.mem_ball]
      rw [dist_comm]
      have hsegmentENN : ENNReal.ofReal (dist (y : X) (γ t)) ≤
          curveLength γ := by
        rw [← hγyz.1]
        simpa only [edist_dist, curveLength] using
          (eVariationOn.edist_le γ (Set.mem_univ _) (Set.mem_univ _))
      have hsegment : dist (y : X) (γ t) ≤ (curveLength γ).toReal := by
        have := (ENNReal.toReal_le_toReal (ENNReal.ofReal_ne_top)
          hγfinite).2 hsegmentENN
        simpa [ENNReal.toReal_ofReal dist_nonneg] using this
      have htriangle : dist p (γ t) ≤
          dist p x + dist x (y : X) + dist (y : X) (γ t) := by
        calc
          dist p (γ t) ≤ dist p x + dist x (γ t) := dist_triangle _ _ _
          _ ≤ dist p x +
              (dist x (y : X) + dist (y : X) (γ t)) :=
            by linarith [dist_triangle x (y : X) (γ t)]
          _ = dist p x + dist x (y : X) + dist (y : X) (γ t) := by ring
      have hy' := Metric.mem_closedBall.mp hy
      have hxy : dist x (y : X) ≤ h := by simpa [dist_comm] using hy'
      have hεh : ε ≤ h / 2 := min_le_right _ _
      linarith
    have hintrinsic := H.dist_le_ambient_curveLength y z γ hγc hγyz hγmem
    have hstrict : ENNReal.ofReal (dist y z) <
        ENNReal.ofReal (dist (y : X) (z : X) + ε) :=
      hintrinsic.trans_lt hγlen
    have hreal : dist y z < dist (y : X) (z : X) + ε :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hstrict
    have hεη : ε ≤ η := min_le_left _ _
    linarith
  · exact H.intrinsic.ambient_le y z

/-- The intrinsic closed ball and ambient closed ball have the same points
under the canonical carrier equivalence. -/
theorem mem_intrinsic_closedBall_iff_mem_ambient_closedBall
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ}
    {U : Set X} (hU : U = Metric.ball p L)
    [MetricSpace (IntrinsicRegion U)]
    (H : IntrinsicLengthMetricInput U)
    {x : X} (hx : x ∈ U) {h : ℝ} (hh : 0 < h)
    (hbuffer : dist p x + 4 * h < L)
    (y : IntrinsicRegion U) :
    y ∈ Metric.closedBall (⟨x, hx⟩ : IntrinsicRegion U) h ↔
      (y : X) ∈ Metric.closedBall x h := by
  constructor
  · intro hy
    exact (H.intrinsic.ambient_le y ⟨x, hx⟩).trans
      (Metric.mem_closedBall.mp hy)
  · intro hy
    rw [Metric.mem_closedBall,
      intrinsic_dist_eq_ambient_on_inner_closedBall hX hU H hx hh hbuffer]
    · exact Metric.mem_closedBall.mp hy
    · exact hy
    · exact Metric.mem_closedBall_self (le_of_lt hh)

/-- **AC13, intrinsic local completeness without compactness.**

No local compactness or minimizing geodesic is used.  The common closed ball
is complete for the intrinsic metric, while its ambient realization is a
closed subset of the complete source. -/
theorem intrinsic_local_completeness_without_compactness
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p : X} {L : ℝ} (_hL : 0 < L)
    {U : Set X} (hU : U = Metric.ball p L)
    [MetricSpace (IntrinsicRegion U)]
    (H : IntrinsicLengthMetricInput U)
    {x : X} (hx : x ∈ U) {h : ℝ} (hh : 0 < h)
    (hbuffer : dist p x + 4 * h < L) :
    IsMetricLengthSpace (IntrinsicRegion U) ∧
      (∀ y z : IntrinsicRegion U,
        (y : X) ∈ Metric.closedBall x h →
        (z : X) ∈ Metric.closedBall x h →
        dist y z = dist (y : X) (z : X)) ∧
      (∀ y : IntrinsicRegion U,
        y ∈ Metric.closedBall (⟨x, hx⟩ : IntrinsicRegion U) h ↔
          (y : X) ∈ Metric.closedBall x h) ∧
      IsComplete (Metric.closedBall
        (⟨x, hx⟩ : IntrinsicRegion U) h) ∧
      IsComplete (Metric.closedBall x h) := by
  refine ⟨H.lengthSpace, ?_, ?_, ?_, Metric.isClosed_closedBall.isComplete⟩
  · intro y z hy hz
    exact intrinsic_dist_eq_ambient_on_inner_closedBall
      hX hU H hx hh hbuffer y z hy hz
  · intro y
    exact mem_intrinsic_closedBall_iff_mem_ambient_closedBall
      hX hU H hx hh hbuffer y
  · apply isComplete_intrinsic_closedBall_of_ambient_closedBall_subset
      H.intrinsic
    intro z hz
    rw [hU, Metric.mem_ball]
    have hzx : dist z x ≤ h := Metric.mem_closedBall.mp hz
    have hxp : dist x p = dist p x := dist_comm _ _
    calc
      dist z p ≤ dist z x + dist x p := dist_triangle _ _ _
      _ ≤ h + dist p x := by linarith
      _ < L := by linarith

end

end Poincare.Geometrization.Chapter04
