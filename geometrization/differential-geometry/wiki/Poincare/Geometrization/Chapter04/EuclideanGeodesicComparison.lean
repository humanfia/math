module

public import Poincare.Geometrization.Chapter04.LimitComparisonDomain
public import Poincare.Geometrization.Chapter04.FiniteRadialNumerics

@[expose] public section

/-!
# GC blueprint, Chapter 4: the geodesic consequence in AC37

This file proves the last, purely Euclidean, step of AC37.  A global
curvature-zero four-point inequality is applied at an interior point of a
constant-speed minimizing path.  The opposite path directions make angle
`π`; the other two angles therefore have nonnegative cosine sum.  Expanding
the two Euclidean cosine laws gives the squared-distance lower comparison.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The Euclidean comparison cosine is `-1` when the opposite side is the
sum of two positive radial sides. -/
theorem euclideanComparisonCosine_add
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    euclideanComparisonCosine a b (a + b) = -1 := by
  rw [euclideanComparisonCosine_of_ne_zero ha.ne' hb.ne']
  field_simp
  ring

/-- A positive exact metric split gives Euclidean comparison angle `π` at
the splitting point. -/
theorem euclideanComparisonAngle_eq_pi_of_dist_eq_add
    {X : Type*} [PseudoMetricSpace X] {q u x : X}
    (hqu : 0 < dist q u) (hux : 0 < dist u x)
    (hqx : dist q x = dist q u + dist u x) :
    euclideanComparisonAngle u q x = Real.pi := by
  rw [euclideanComparisonAngle, euclideanComparisonAngleOfSides,
    dist_comm u q, hqx,
    euclideanComparisonCosine_add hqu hux, Real.arccos_neg_one]

/-- On a genuine metric triangle, cosine recovers the Euclidean comparison
cosine whenever the two radial sides are positive. -/
theorem cos_euclideanComparisonAngle
    {X : Type*} [PseudoMetricSpace X] {q x y : X}
    (hqx : 0 < dist q x) (hqy : 0 < dist q y) :
    Real.cos (euclideanComparisonAngle q x y) =
      euclideanComparisonCosine (dist q x) (dist q y) (dist x y) := by
  have hdiff : |dist q x - dist q y| ≤ dist x y := by
    simpa only [dist_comm q x, dist_comm q y] using abs_dist_sub_le x y q
  have hsum : dist x y ≤ dist q x + dist q y := by
    simpa only [dist_comm x q] using dist_triangle x q y
  exact Real.cos_arccos
    (euclideanComparisonCosine_mem_Icc hqx hqy hdiff hsum).1
    (euclideanComparisonCosine_mem_Icc hqx hqy hdiff hsum).2

/-- **AC37, Euclidean lower triangle comparison.**

The four-point hypothesis alone gives the printed squared-distance inequality
along every proportionally parametrized minimizing geodesic.  Endpoint,
constant-path, and coincident-vertex cases are proved separately, so every
division in the nondegenerate cosine-law argument has a positive denominator.
-/
theorem squared_distance_geodesic_lower_of_fourPoint
    {Y : Type*} [MetricSpace Y]
    (hfour : HasFourPointLowerComparisonAtCurvatureOn 0 (Set.univ : Set Y))
    {a b : Y} (γ : Curve 0 1 Y)
    (hγ : IsConstantSpeedMinimizing γ a b)
    (v : Y) (t : Set.Icc (0 : ℝ) 1) :
    dist v (γ t) ^ 2 ≥
      (1 - (t : ℝ)) * dist v a ^ 2 +
        (t : ℝ) * dist v b ^ 2 -
          (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 := by
  let τ : ℝ := t
  let z : Y := γ t
  let L : ℝ := dist a b
  let zero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let one : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hzero : γ zero = a := hγ.2.1.1
  have hone : γ one = b := hγ.2.1.2
  have hza : dist z a = τ * L := by
    calc
      dist z a = dist (γ t) (γ zero) := by rw [hzero]
      _ = |(t : ℝ) - (zero : ℝ)| * dist a b := hγ.2.2 t zero
      _ = τ * L := by simp [τ, L, zero, abs_of_nonneg t.2.1]
  have hzb : dist z b = (1 - τ) * L := by
    calc
      dist z b = dist (γ t) (γ one) := by rw [hone]
      _ = |(t : ℝ) - (one : ℝ)| * dist a b := hγ.2.2 t one
      _ = (1 - τ) * L := by
        simp only [one]
        rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
        simp only [τ, L]
        ring
  by_cases htzero : τ = 0
  · have ht : t = zero := Subtype.ext htzero
    rw [ht, hzero]
    simp [zero]
  by_cases htone : τ = 1
  · have ht : t = one := Subtype.ext htone
    rw [ht, hone]
    simp [one]
  have hτpos : 0 < τ := lt_of_le_of_ne t.2.1 (Ne.symm htzero)
  have hτlt : τ < 1 := lt_of_le_of_ne t.2.2 htone
  by_cases hLzero : L = 0
  · have hab : a = b := dist_eq_zero.mp (by simpa only [L] using hLzero)
    have hzaZero : dist z a = 0 := by rw [hza, hLzero, mul_zero]
    have hz : z = a := dist_eq_zero.mp hzaZero
    change dist v z ^ 2 ≥
      (1 - τ) * dist v a ^ 2 + τ * dist v b ^ 2 -
        τ * (1 - τ) * L ^ 2
    rw [hz, ← hab, hLzero]
    ring_nf
    exact le_rfl
  have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hLzero)
  let α : ℝ := τ * L
  let β : ℝ := (1 - τ) * L
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  let h : ℝ := dist z v
  by_cases hhzero : h = 0
  · have hzv : z = v := dist_eq_zero.mp (by simpa only [h] using hhzero)
    subst v
    change dist z z ^ 2 ≥
      (1 - τ) * dist z a ^ 2 + τ * dist z b ^ 2 -
        τ * (1 - τ) * dist a b ^ 2
    rw [dist_self, hza, hzb]
    dsimp only [L]
    ring_nf
    positivity
  have hh : 0 < h := lt_of_le_of_ne dist_nonneg (Ne.symm hhzero)
  have hsplit : dist a b = dist a z + dist z b := by
    rw [dist_comm a z, hza, hzb]
    dsimp only [τ, L]
    ring
  have hopposite : euclideanComparisonAngle z b a = Real.pi := by
    apply euclideanComparisonAngle_eq_pi_of_dist_eq_add
        (q := b) (u := z) (x := a)
    · rw [dist_comm b z, hzb]
      exact hβ
    · rw [hza]
      exact hα
    · rw [dist_comm b a, dist_comm b z]
      simpa only [dist_comm a z, add_comm] using hsplit
  have hfourAtZ := hfour z (Set.mem_univ z) a (Set.mem_univ a)
    v (Set.mem_univ v) b (Set.mem_univ b)
  simp only [nonpositiveCurvatureComparisonAngle_zero] at hfourAtZ
  have hangleSum :
      euclideanComparisonAngle z a v +
          euclideanComparisonAngle z v b ≤ Real.pi := by
    rw [hopposite] at hfourAtZ
    linarith
  have hcosSum : 0 ≤
      Real.cos (euclideanComparisonAngle z a v) +
        Real.cos (euclideanComparisonAngle z v b) :=
    cos_add_nonneg_of_add_le_pi
      ⟨euclideanComparisonAngle_nonneg z a v,
        euclideanComparisonAngle_le_pi z a v⟩
      ⟨euclideanComparisonAngle_nonneg z v b,
        euclideanComparisonAngle_le_pi z v b⟩ hangleSum
  have hzaPos : 0 < dist z a := by rw [hza]; exact hα
  have hzbPos : 0 < dist z b := by rw [hzb]; exact hβ
  rw [cos_euclideanComparisonAngle hzaPos hh,
    cos_euclideanComparisonAngle hh hzbPos,
    euclideanComparisonCosine_of_ne_zero hzaPos.ne' hh.ne',
    euclideanComparisonCosine_of_ne_zero hh.ne' hzbPos.ne'] at hcosSum
  have hden : 0 < 2 * α * h * β := by positivity
  have hscaled : 0 ≤ (2 * α * h * β) *
      (((dist z a) ^ 2 + (dist z v) ^ 2 - (dist a v) ^ 2) /
          (2 * dist z a * dist z v) +
        ((dist z v) ^ 2 + (dist z b) ^ 2 - (dist v b) ^ 2) /
          (2 * dist z v * dist z b)) :=
    mul_nonneg hden.le hcosSum
  have hid : (2 * α * h * β) *
      (((dist z a) ^ 2 + (dist z v) ^ 2 - (dist a v) ^ 2) /
          (2 * dist z a * dist z v) +
        ((dist z v) ^ 2 + (dist z b) ^ 2 - (dist v b) ^ 2) /
          (2 * dist z v * dist z b)) =
      β * (α ^ 2 + h ^ 2 - dist a v ^ 2) +
        α * (h ^ 2 + β ^ 2 - dist v b ^ 2) := by
    rw [hza, hzb]
    change (2 * α * h * β) *
      ((α ^ 2 + h ^ 2 - dist a v ^ 2) / (2 * α * h) +
        (h ^ 2 + β ^ 2 - dist v b ^ 2) / (2 * h * β)) = _
    field_simp [hα.ne', hβ.ne', hh.ne']
  rw [hid] at hscaled
  change dist v z ^ 2 ≥
    (1 - τ) * dist v a ^ 2 + τ * dist v b ^ 2 -
      τ * (1 - τ) * L ^ 2
  rw [dist_comm v z]
  change h ^ 2 ≥
    (1 - τ) * dist v a ^ 2 + τ * dist v b ^ 2 -
      τ * (1 - τ) * L ^ 2
  rw [dist_comm v a, dist_comm v b]
  rw [dist_comm v b] at hscaled
  dsimp only [α, β] at hscaled
  have hfactor : 0 ≤ L *
      (h ^ 2 - ((1 - τ) * dist a v ^ 2 + τ * dist b v ^ 2 -
        τ * (1 - τ) * L ^ 2)) := by
    calc
      0 ≤ (1 - τ) * L * ((τ * L) ^ 2 + h ^ 2 - dist a v ^ 2) +
          τ * L * (h ^ 2 + ((1 - τ) * L) ^ 2 - dist b v ^ 2) := hscaled
      _ = L *
          (h ^ 2 - ((1 - τ) * dist a v ^ 2 + τ * dist b v ^ 2 -
            τ * (1 - τ) * L ^ 2)) := by ring
  have hrest : 0 ≤
      h ^ 2 - ((1 - τ) * dist a v ^ 2 + τ * dist b v ^ 2 -
        τ * (1 - τ) * L ^ 2) :=
    nonneg_of_mul_nonneg_right hfactor hLpos
  linarith

end

end Poincare.Geometrization.Chapter04
