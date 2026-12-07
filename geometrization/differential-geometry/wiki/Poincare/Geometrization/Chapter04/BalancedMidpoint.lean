module

public import Poincare.Geometrization.Chapter04.AngleReversal

@[expose] public section

/-!
# GC blueprint, Chapter 4: a balanced almost midpoint

This file proves AC25.  A near-minimizing curve in an arbitrary metric
length space contains a point equidistant from its endpoints.  The excess in
the curve length then forces the hyperbolic comparison angle there to be
almost straight.  Neither completeness nor a comparison hypothesis on the
ambient space is used.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The relative length excess used in AC25. -/
def balancedMidpointNu (τ : ℝ) : ℝ :=
  min (1 / 2) ((1 - Real.cos τ) / (8 * Real.cosh 2))

theorem balancedMidpointNu_pos {τ : ℝ} (hτ : 0 < τ) (hτone : τ ≤ 1) :
    0 < balancedMidpointNu τ := by
  have hτpi : τ ≤ Real.pi := hτone.trans (by linarith [Real.two_le_pi])
  have hcos : Real.cos τ < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi
      (x := 0) (y := τ) le_rfl hτpi hτ
  have hcosh : 0 < Real.cosh 2 := Real.cosh_pos 2
  rw [balancedMidpointNu, lt_min_iff]
  constructor
  · norm_num
  · positivity

theorem balancedMidpointNu_le_half (τ : ℝ) :
    balancedMidpointNu τ ≤ 1 / 2 := by
  exact min_le_left _ _

theorem eight_cosh_mul_balancedMidpointNu_le {τ : ℝ} :
    8 * Real.cosh 2 * balancedMidpointNu τ ≤ 1 - Real.cos τ := by
  have hcosh : 0 < 8 * Real.cosh 2 := mul_pos (by norm_num) (Real.cosh_pos 2)
  have h := min_le_right (1 / 2 : ℝ)
    ((1 - Real.cos τ) / (8 * Real.cosh 2))
  rw [← balancedMidpointNu] at h
  simpa [mul_comm] using (le_div_iff₀ hcosh).mp h

/-- The deliberately loose hyperbolic-sine bound used in the printed proof
of AC25. -/
theorem sinh_one_add_balancedMidpointNu_mul_le
    {L τ : ℝ} (hL : 0 < L) (hLone : L ≤ 1)
    (hτ : 0 < τ) (hτone : τ ≤ 1) :
    Real.sinh ((1 + balancedMidpointNu τ) * L) ≤
      2 * L * Real.cosh 2 := by
  let ν := balancedMidpointNu τ
  let u := (1 + ν) * L
  have hν0 : 0 ≤ ν := (balancedMidpointNu_pos hτ hτone).le
  have hνhalf : ν ≤ 1 / 2 := balancedMidpointNu_le_half τ
  have hu0 : 0 ≤ u := by
    dsimp only [u]
    positivity
  have huL : u ≤ (3 / 2) * L := by
    dsimp only [u]
    nlinarith [mul_le_mul_of_nonneg_right hνhalf hL.le]
  have hu2 : u ≤ 2 := by linarith
  have hsec := mul_sinh_le_mul_sinh hu0 hu2
  have hsinh2 : 0 ≤ Real.sinh 2 := Real.sinh_nonneg_iff.mpr (by norm_num)
  have hcoef : 0 ≤ (3 / 2 : ℝ) * L := by positivity
  have hsinhCosh : Real.sinh 2 ≤ Real.cosh 2 := (Real.sinh_lt_cosh 2).le
  have hprod : u * Real.sinh 2 ≤ (3 / 2) * L * Real.cosh 2 := by
    calc
      u * Real.sinh 2 ≤ (3 / 2) * L * Real.sinh 2 :=
        mul_le_mul_of_nonneg_right huL hsinh2
      _ ≤ (3 / 2) * L * Real.cosh 2 :=
        mul_le_mul_of_nonneg_left hsinhCosh hcoef
  dsimp only [u] at hsec ⊢
  nlinarith [mul_nonneg hL.le (Real.cosh_pos 2).le]

/-- Scalar angle estimate in AC25.  The hypotheses say that the equal
radial sides have length `s`, while the opposite side has length `L`, and
the total excess `2s-L` is controlled by `balancedMidpointNu`. -/
theorem hyperbolicComparisonAngle_gt_pi_sub_of_balanced
    {L s τ : ℝ} (hL : 0 < L) (hLone : L ≤ 1)
    (hτ : 0 < τ) (hτone : τ ≤ 1)
    (hsLower : L / 2 ≤ s)
    (hsUpper : s < (1 + balancedMidpointNu τ) * L / 2) :
    Real.pi - τ < Real.arccos (hyperbolicComparisonCosine s s L) := by
  let ν := balancedMidpointNu τ
  let B := (1 + ν) * L
  have hν : 0 < ν := balancedMidpointNu_pos hτ hτone
  have hs : 0 < s := lt_of_lt_of_le (half_pos hL) hsLower
  have hLtwoS : L ≤ s + s := by linarith
  have htwoSB : s + s ≤ B := by
    dsimp only [B, ν]
    linarith
  have hgap : s + s - L < ν * L := by
    change s < (1 + ν) * L / 2 at hsUpper
    nlinarith
  have hgap0 : 0 ≤ s + s - L := sub_nonneg.mpr hLtwoS
  have hνL0 : 0 ≤ ν * L := mul_nonneg hν.le hL.le
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  have hnum := cosh_sub_cosh_le_sinh_mul hL.le hLtwoS htwoSB
  have hsinhB : Real.sinh B ≤ 2 * L * Real.cosh 2 := by
    simpa only [B, ν] using
      sinh_one_add_balancedMidpointNu_mul_le hL hLone hτ hτone
  have hsinhB0 : 0 < Real.sinh B := Real.sinh_pos_iff.mpr hB
  have hprod :
      Real.sinh B * (s + s - L) <
        (2 * L * Real.cosh 2) * (ν * L) := by
    calc
      Real.sinh B * (s + s - L) < Real.sinh B * (ν * L) :=
        mul_lt_mul_of_pos_left hgap hsinhB0
      _ ≤ (2 * L * Real.cosh 2) * (ν * L) :=
        mul_le_mul_of_nonneg_right hsinhB hνL0
  have hnumUpper :
      Real.cosh (s + s) - Real.cosh L <
        2 * Real.cosh 2 * ν * L ^ 2 := by
    calc
      Real.cosh (s + s) - Real.cosh L ≤
          Real.sinh B * (s + s - L) := hnum
      _ < (2 * L * Real.cosh 2) * (ν * L) := hprod
      _ = 2 * Real.cosh 2 * ν * L ^ 2 := by ring
  have hsinhS0 : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
  have hden : 0 < Real.sinh s * Real.sinh s := mul_pos hsinhS0 hsinhS0
  have hsinhLower : L / 2 ≤ Real.sinh s :=
    hsLower.trans (Real.self_le_sinh_iff.mpr hs.le)
  have hdenLower : L ^ 2 / 4 ≤ Real.sinh s * Real.sinh s := by
    nlinarith [sq_nonneg (Real.sinh s - L / 2)]
  have hcoef0 : 0 ≤ 8 * Real.cosh 2 * ν := by positivity
  have hscaledDen :
      2 * Real.cosh 2 * ν * L ^ 2 ≤
        (8 * Real.cosh 2 * ν) * (Real.sinh s * Real.sinh s) := by
    have h := mul_le_mul_of_nonneg_left hdenLower hcoef0
    nlinarith
  have hOneAdd :
      1 + hyperbolicComparisonCosine s s L <
        8 * Real.cosh 2 * ν := by
    rw [one_add_hyperbolicComparisonCosine hs hs]
    apply (div_lt_iff₀ hden).2
    exact hnumUpper.trans_le hscaledDen
  have hnuGap : 8 * Real.cosh 2 * ν ≤ 1 - Real.cos τ := by
    simpa only [ν] using eight_cosh_mul_balancedMidpointNu_le (τ := τ)
  have hQlt : hyperbolicComparisonCosine s s L < -Real.cos τ := by
    linarith
  have hQlo : -1 ≤ hyperbolicComparisonCosine s s L :=
    neg_one_le_hyperbolicComparisonCosine hs hs hL.le hLtwoS
  have htargetHi : -Real.cos τ ≤ 1 := by
    linarith [Real.neg_one_le_cos τ]
  have hangle := Real.arccos_lt_arccos hQlo hQlt htargetHi
  have hτpi : τ ≤ Real.pi := hτone.trans (by linarith [Real.two_le_pi])
  rw [Real.arccos_neg, Real.arccos_cos hτ.le hτpi] at hangle
  exact hangle

/-- **AC25, balanced almost midpoint without a minimizer.**

The point is obtained from a zero of the difference of the two endpoint
distance functions along a reparameterized near-minimizing curve. -/
theorem exists_balancedAlmostMidpoint
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {x y : X} {τ : ℝ}
    (hxy : 0 < dist x y) (hxyOne : dist x y ≤ 1)
    (hτ : 0 < τ) (hτone : τ ≤ 1) :
    ∃ z : X, ∃ s : ℝ,
      dist x z = s ∧
      dist y z = s ∧
      dist x y / 2 ≤ s ∧
      s < (1 + balancedMidpointNu τ) * dist x y / 2 ∧
      (1 + balancedMidpointNu τ) * dist x y / 2 ≤
        3 * dist x y / 4 ∧
      Real.pi - τ < hyperbolicComparisonAngle z x y := by
  let L := dist x y
  let ν := balancedMidpointNu τ
  have hL : 0 < L := hxy
  have hLOne : L ≤ 1 := hxyOne
  have hν : 0 < ν := balancedMidpointNu_pos hτ hτone
  have herror : 0 < ν * L := mul_pos hν hL
  obtain ⟨γ, hγc, hγxy, hγlt⟩ :=
    hX.exists_curve_length_lt x y herror
  have hγfinite : curveLength γ ≠ ⊤ := ne_top_of_lt hγlt
  obtain ⟨η, hηjoins, hηlip⟩ :=
    γ.exists_lipschitz_reparameterization hγc hγfinite
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hη0 : η t0 = x := by
    calc
      η t0 = γ t0 := by simpa [t0] using hηjoins.1
      _ = x := by simpa [t0] using hγxy.1
  have hη1 : η t1 = y := by
    calc
      η t1 = γ t1 := by simpa [t1] using hηjoins.2
      _ = y := by simpa [t1] using hγxy.2
  have hηc : Continuous η := hηlip.continuous
  let f : Set.Icc (0 : ℝ) 1 → ℝ :=
    fun t ↦ dist x (η t) - dist y (η t)
  have hf : Continuous f :=
    (continuous_const.dist hηc).sub (continuous_const.dist hηc)
  have hzero : (0 : ℝ) ∈ Set.Icc (f t0) (f t1) := by
    dsimp only [f]
    rw [hη0, hη1]
    simp only [dist_self, zero_sub, sub_zero]
    rw [dist_comm y x]
    exact ⟨neg_nonpos.mpr hL.le, hL.le⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ t0 t1 hf hzero
  let z := η t
  let s := dist x z
  have heq : dist y z = s := by
    dsimp only [f, z, s] at ht ⊢
    linarith
  have hleft : dist x z ≤ (curveLength γ).toReal * (t : ℝ) := by
    have h := hηlip.dist_le_mul t0 t
    rw [hη0] at h
    have hdist : dist t0 t = (t : ℝ) := by
      change dist (0 : ℝ) (t : ℝ) = (t : ℝ)
      rw [Real.dist_eq, abs_sub_comm, sub_zero, abs_of_nonneg t.2.1]
    rw [hdist] at h
    simpa only [ENNReal.coe_toNNReal_eq_toReal, z] using h
  have hright : dist y z ≤ (curveLength γ).toReal * (1 - (t : ℝ)) := by
    have h := hηlip.dist_le_mul t1 t
    rw [hη1] at h
    have hdist : dist t1 t = 1 - (t : ℝ) := by
      change dist (1 : ℝ) (t : ℝ) = 1 - (t : ℝ)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    rw [hdist] at h
    simpa only [ENNReal.coe_toNNReal_eq_toReal, z] using h
  have htwoSLength : 2 * s ≤ (curveLength γ).toReal := by
    change s ≤ (curveLength γ).toReal * (t : ℝ) at hleft
    rw [heq] at hright
    linarith
  have hlength : (curveLength γ).toReal < (1 + ν) * L := by
    have hreal : (curveLength γ).toReal < dist x y + ν * L :=
      ENNReal.toReal_lt_of_lt_ofReal hγlt
    dsimp only [L] at hreal ⊢
    linarith
  have hsUpper : s < (1 + ν) * L / 2 := by
    linarith
  have htriangle : L ≤ 2 * s := by
    have h := dist_triangle x z y
    have hxz : dist x z = s := rfl
    have hzy : dist z y = s := (dist_comm z y).trans heq
    rw [hxz, hzy] at h
    change L ≤ 2 * s
    linarith
  have hsLower : L / 2 ≤ s := by linarith
  have hthreeQuarter : (1 + ν) * L / 2 ≤ 3 * L / 4 := by
    have hνhalf : ν ≤ 1 / 2 := by
      simpa only [ν] using balancedMidpointNu_le_half τ
    nlinarith [mul_le_mul_of_nonneg_right hνhalf hL.le]
  have hangleScalar := hyperbolicComparisonAngle_gt_pi_sub_of_balanced
    hL hLOne hτ hτone hsLower hsUpper
  have hangle : Real.pi - τ < hyperbolicComparisonAngle z x y := by
    rw [hyperbolicComparisonAngle]
    have hzx : dist z x = s := (dist_comm z x).trans rfl
    have hzy : dist z y = s := (dist_comm z y).trans heq
    rw [hzx, hzy]
    simpa only [L] using hangleScalar
  refine ⟨z, s, rfl, heq, ?_, ?_, ?_, hangle⟩
  · simpa only [L] using hsLower
  · simpa only [L, ν] using hsUpper
  · simpa only [L, ν] using hthreeQuarter

end

end Poincare.Geometrization.Chapter04
