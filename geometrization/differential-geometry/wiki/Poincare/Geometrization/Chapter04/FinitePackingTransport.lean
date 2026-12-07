module

public import Poincare.Geometrization.Chapter04.UniformFiniteDistanceStability
public import Poincare.Geometrization.Chapter04.AlmostShortRadialPoint
public import Poincare.Geometrization.Chapter04.FinitePackingMap

@[expose] public section

/-!
# GC blueprint, Chapter 4: packing transport through almost-short paths

This file proves AC32.  On each finite separated subset of the annulus, a
near-minimizing path supplies an almost-radial image point.  AC31 gives one
defect tolerance for the whole finite set (indeed, uniformly for all such
sets and spaces), and the resulting expanding map transports the finite
packing into the prescribed comparison ball.
-/

open Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

universe u

/-- The finite-map part of AC32.  The map is constructed independently for
each finite separated set, as required by the source. -/
theorem exists_finite_packing_transport_map
    {Y : Type u} [MetricSpace Y] (hY : IsMetricLengthSpace Y)
    {Ω W : Set Y} {q : Y} {ρ a D t ε : ℝ}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    (hqΩ : q ∈ Ω) (hballΩ : Metric.ball q ρ ⊆ Ω)
    (hW : W ⊆ Ω ∩ {x | a ≤ dist q x ∧ dist q x ≤ D})
    (_hρ : 0 < ρ) (ha : 0 < a) (haD : a ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1) (htDρ : t * D < ρ)
    (hε : 0 < ε) (S : Finset Y) (hSW : (S : Set Y) ⊆ W)
    (hSsep : (S : Set Y).Pairwise (fun x y ↦ ε ≤ dist x y)) :
    ∃ f : (↥S) → Y,
      Function.Injective f ∧
      (∀ x, f x ∈ Metric.ball q ρ) ∧
      ∀ x y, ((t * D / Real.sinh D) / 2) * dist x y ≤ dist (f x) (f y) := by
  classical
  obtain ⟨η, hη, hstable⟩ :=
    uniform_finite_distance_stability_on.{u} ha haD ht0 ht1 hε
  have hxData (x : ↥S) :
      x.1 ∈ Ω ∧ a ≤ dist q x.1 ∧ dist q x.1 ≤ D := by
    exact hW (hSW x.2)
  let radial : ∀ x : ↥S, AlmostShortRadialPoint q x.1 t η := fun x ↦
    Classical.choice (exists_almostShortRadialPoint hY
      (ha.trans_le (hxData x).2.1) ht0 ht1 hη)
  let f : ↥S → Y := fun x ↦ (radial x).point
  have hfBall (x : ↥S) : f x ∈ Metric.ball q ρ := by
    rw [Metric.mem_ball]
    rw [dist_comm]
    change dist q (radial x).point < ρ
    rw [(radial x).radial_eq]
    exact (mul_le_mul_of_nonneg_left (hxData x).2.2 ht0.le).trans_lt htDρ
  have hfΩ (x : ↥S) : f x ∈ Ω := hballΩ (hfBall x)
  have hexpand (x y : ↥S) :
      ((t * D / Real.sinh D) / 2) * dist x y ≤ dist (f x) (f y) := by
    by_cases hxy : x = y
    · subst y
      simp only [dist_self, mul_zero, le_refl]
    · have hxyVal : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hsep : ε ≤ dist x.1 y.1 := hSsep x.2 y.2 hxyVal
      exact hstable hfour hqΩ (hxData x).1 (hxData y).1 (hfΩ x) (hfΩ y)
        ⟨(hxData x).2.1, (hxData x).2.2⟩
        ⟨(hxData y).2.1, (hxData y).2.2⟩ hsep
        (radial x).radial_eq
        ⟨(radial x).remaining_lower, (radial x).remaining_upper.le⟩
        (radial y).radial_eq
        ⟨(radial y).remaining_lower, (radial y).remaining_upper.le⟩
  have hfactor : 0 < (t * D / Real.sinh D) / 2 :=
    div_pos (finite_radial_factor_pos (ha.trans_le haD) ht0) (by norm_num)
  have hfinj : Function.Injective f := by
    intro x y hfxy
    by_contra hxy
    have hxyVal : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hsep : ε ≤ dist x.1 y.1 := hSsep x.2 y.2 hxyVal
    have hpos : 0 < ((t * D / Real.sinh D) / 2) * dist x y :=
      mul_pos hfactor (hε.trans_le hsep)
    have hbound := hexpand x y
    rw [hfxy, dist_self] at hbound
    linarith
  exact ⟨f, hfinj, hfBall, hexpand⟩

/-- **AC32, packing transport through almost-short paths.**

No completeness, compactness, or minimizing-geodesic hypothesis is used.
The finite map may depend on both the separated set and its scale. -/
theorem finite_packing_transport_through_almost_short_paths
    {Y : Type u} [MetricSpace Y] (hY : IsMetricLengthSpace Y)
    {Ω W : Set Y} {q : Y} {ρ a D t : ℝ}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    (hqΩ : q ∈ Ω) (hballΩ : Metric.ball q ρ ⊆ Ω)
    (hW : W ⊆ Ω ∩ {x | a ≤ dist q x ∧ dist q x ≤ D})
    (_hρ : 0 < ρ) (ha : 0 < a) (haD : a ≤ D)
    (ht0 : 0 < t) (ht1 : t < 1) (htDρ : t * D < ρ)
    {ε : ℝ} (hε : 0 < ε) :
    roughPackingNumber W ε ≤
      roughPackingNumber (Metric.ball q ρ)
        (((t * D / Real.sinh D) / 2) * ε) := by
  apply roughPackingNumber_le_of_finite_subtype_maps
  intro S hSW hSsep
  obtain ⟨f, hfinj, hfBall, hexpand⟩ :=
    exists_finite_packing_transport_map hY hfour hqΩ hballΩ hW
      _hρ ha haD ht0 ht1 htDρ hε S hSW hSsep
  refine ⟨f, hfinj, hfBall, ?_⟩
  intro x y hxy
  have hxyVal : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
  have hsep : ε ≤ dist x.1 y.1 := hSsep x.2 y.2 hxyVal
  calc
    ((t * D / Real.sinh D) / 2) * ε ≤
        ((t * D / Real.sinh D) / 2) * dist x y :=
      mul_le_mul_of_nonneg_left hsep
        (div_nonneg (finite_radial_factor_pos (ha.trans_le haD) ht0).le (by norm_num))
    _ ≤ dist (f x) (f y) := hexpand x y

end

end Poincare.Geometrization.Chapter04
