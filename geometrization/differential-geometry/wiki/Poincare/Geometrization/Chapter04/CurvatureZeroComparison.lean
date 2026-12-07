module

public import Poincare.Geometrization.Chapter04.CurvatureZeroNumerics
public import Poincare.Geometrization.Chapter04.HyperbolicFiniteDifference
public import Poincare.Geometrization.Chapter04.StrutMargin

@[expose] public section

/-!
# GC blueprint, Chapter 4: comparison angles at curvature zero

This file proves AC35.  The curvature argument is signed: the model at
curvature `k ≤ 0` rescales lengths by `sqrt (-k)`, and its value at zero
is the Euclidean cosine law.  A normalized quotient removes the apparent
singularity at zero curvature.  Its denominator tends to the product of
the two positive radial sides.  Global continuity of arccos includes
degenerate limiting triangles and requires no angular margin.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- Comparison cosine at signed nonpositive curvature `k`.  For `k < 0`
the curvature `-1` model uses side lengths multiplied by `sqrt (-k)`.
Only the nonpositive-curvature part of this total function is intended. -/
def nonpositiveCurvatureComparisonCosine (k a b h : ℝ) : ℝ :=
  if k = 0 then euclideanComparisonCosine a b h
  else hyperbolicComparisonCosine
    (Real.sqrt (-k) * a) (Real.sqrt (-k) * b) (Real.sqrt (-k) * h)

/-- The source's scalar model angle `Θ_k(a,b,h)` for `k ≤ 0`. -/
def nonpositiveCurvatureComparisonAngleOfSides (k a b h : ℝ) : ℝ :=
  Real.arccos (nonpositiveCurvatureComparisonCosine k a b h)

/-- The signed-curvature comparison angle at the vertex `q`, computed
from ambient metric distances. -/
def nonpositiveCurvatureComparisonAngle
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (q x y : X) : ℝ :=
  nonpositiveCurvatureComparisonAngleOfSides k (dist q x) (dist q y) (dist x y)

@[simp] theorem nonpositiveCurvatureComparisonCosine_zero (a b h : ℝ) :
    nonpositiveCurvatureComparisonCosine 0 a b h = euclideanComparisonCosine a b h := by
  simp only [nonpositiveCurvatureComparisonCosine, ite_eq_left]

@[simp] theorem nonpositiveCurvatureComparisonAngleOfSides_zero (a b h : ℝ) :
    nonpositiveCurvatureComparisonAngleOfSides 0 a b h =
      euclideanComparisonAngleOfSides a b h := by
  simp only [nonpositiveCurvatureComparisonAngleOfSides,
    nonpositiveCurvatureComparisonCosine_zero, euclideanComparisonAngleOfSides]

@[simp] theorem nonpositiveCurvatureComparisonAngle_zero
    {X : Type*} [PseudoMetricSpace X] (q x y : X) :
    nonpositiveCurvatureComparisonAngle 0 q x y = euclideanComparisonAngle q x y := by
  exact nonpositiveCurvatureComparisonAngleOfSides_zero _ _ _

@[simp] theorem nonpositiveCurvatureComparisonAngle_neg_one
    {X : Type*} [PseudoMetricSpace X] (q x y : X) :
    nonpositiveCurvatureComparisonAngle (-1) q x y = hyperbolicComparisonAngle q x y := by
  simp [nonpositiveCurvatureComparisonAngle, nonpositiveCurvatureComparisonAngleOfSides,
    nonpositiveCurvatureComparisonCosine, hyperbolicComparisonAngle]

/-- The Euclidean cosine law has its actual model range on every triangle,
including both endpoint-degenerate triangles. -/
theorem euclideanComparisonCosine_mem_Icc
    {a b h : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiff : |a - b| ≤ h) (hsum : h ≤ a + b) :
    euclideanComparisonCosine a b h ∈ Set.Icc (-1) 1 := by
  have hh : 0 ≤ h := (abs_nonneg (a - b)).trans hdiff
  have hsumSq := pow_le_pow_left₀ hh hsum 2
  have hdiffSq := pow_le_pow_left₀ (abs_nonneg (a - b)) hdiff 2
  rw [sq_abs] at hdiffSq
  have hden : 0 < 2 * a * b := by positivity
  rw [euclideanComparisonCosine_of_ne_zero ha.ne' hb.ne']
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith
  · apply (div_le_iff₀ hden).mpr
    nlinarith

/-- The signed nonpositive-curvature model cosine lies in `[-1,1]` for
the full closed triangle domain. -/
theorem nonpositiveCurvatureComparisonCosine_mem_Icc
    {κ a b h : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hdiff : |a - b| ≤ h) (hsum : h ≤ a + b) :
    nonpositiveCurvatureComparisonCosine (-κ) a b h ∈ Set.Icc (-1) 1 := by
  by_cases hκzero : κ = 0
  · subst κ
    simpa only [neg_zero, nonpositiveCurvatureComparisonCosine_zero] using
      euclideanComparisonCosine_mem_Icc ha hb hdiff hsum
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκzero))
    have hh : 0 ≤ h := (abs_nonneg (a - b)).trans hdiff
    have hdiffScaled : |Real.sqrt κ * a - Real.sqrt κ * b| ≤ Real.sqrt κ * h := by
      rw [← mul_sub, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left hdiff hs.le
    have hsumScaled : Real.sqrt κ * h ≤ Real.sqrt κ * a + Real.sqrt κ * b := by
      simpa only [mul_add] using mul_le_mul_of_nonneg_left hsum hs.le
    rw [nonpositiveCurvatureComparisonCosine, ite_eq_right (neg_ne_zero.mpr hκzero), neg_neg]
    exact ⟨neg_one_le_hyperbolicComparisonCosine (mul_pos hs ha) (mul_pos hs hb)
        (mul_nonneg hs.le hh) hsumScaled,
      hyperbolicComparisonCosine_le_one (mul_pos hs ha) (mul_pos hs hb)
        (mul_nonneg hs.le hh) hdiffScaled⟩

theorem nonpositiveCurvatureComparisonAngleOfSides_mem_Icc (k a b h : ℝ) :
    nonpositiveCurvatureComparisonAngleOfSides k a b h ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The arccos definition recovers the model cosine throughout the closed
triangle domain, not just away from degenerate angles. -/
theorem cos_nonpositiveCurvatureComparisonAngleOfSides
    {κ a b h : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hdiff : |a - b| ≤ h) (hsum : h ≤ a + b) :
    Real.cos (nonpositiveCurvatureComparisonAngleOfSides (-κ) a b h) =
      nonpositiveCurvatureComparisonCosine (-κ) a b h := by
  have hrange := nonpositiveCurvatureComparisonCosine_mem_Icc hκ ha hb hdiff hsum
  exact Real.cos_arccos hrange.1 hrange.2

/-- The continuously normalized quotient in the proof of AC35.  Its
length-scale argument is `s = sqrt κ`, not `κ`. -/
def normalizedCurvatureComparisonCosine (s a b h : ℝ) : ℝ :=
  (a ^ 2 * normalizedCosh (s * a) + b ^ 2 * normalizedCosh (s * b) -
      h ^ 2 * normalizedCosh (s * h) +
      s ^ 2 * a ^ 2 * b ^ 2 * normalizedCosh (s * a) * normalizedCosh (s * b)) /
    (a * b * normalizedSinh (s * a) * normalizedSinh (s * b))

/-- At zero length scale the normalized quotient is exactly Euclidean. -/
theorem normalizedCurvatureComparisonCosine_zero
    {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    normalizedCurvatureComparisonCosine 0 a b h = euclideanComparisonCosine a b h := by
  rw [euclideanComparisonCosine_of_ne_zero ha.ne' hb.ne']
  simp only [normalizedCurvatureComparisonCosine, zero_mul, normalizedCosh_zero,
    normalizedSinh_zero, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one]
  field_simp

/-- Dividing the scaled hyperbolic cosine law by `s²` gives the printed
normalized formula.  The opposite side may be zero. -/
theorem hyperbolicComparisonCosine_scaled_eq_normalized
    {s a b h : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    hyperbolicComparisonCosine (s * a) (s * b) (s * h) =
      normalizedCurvatureComparisonCosine s a b h := by
  have hca : Real.cosh (s * a) = 1 + (s * a) ^ 2 * normalizedCosh (s * a) := by
    linarith [sq_mul_normalizedCosh (s * a)]
  have hcb : Real.cosh (s * b) = 1 + (s * b) ^ 2 * normalizedCosh (s * b) := by
    linarith [sq_mul_normalizedCosh (s * b)]
  have hch : Real.cosh (s * h) = 1 + (s * h) ^ 2 * normalizedCosh (s * h) := by
    linarith [sq_mul_normalizedCosh (s * h)]
  have hnum : Real.cosh (s * a) * Real.cosh (s * b) - Real.cosh (s * h) =
      s ^ 2 * (a ^ 2 * normalizedCosh (s * a) + b ^ 2 * normalizedCosh (s * b) -
        h ^ 2 * normalizedCosh (s * h) +
        s ^ 2 * a ^ 2 * b ^ 2 * normalizedCosh (s * a) * normalizedCosh (s * b)) := by
    rw [hca, hcb, hch]
    ring
  have hden : Real.sinh (s * a) * Real.sinh (s * b) =
      s ^ 2 * (a * b * normalizedSinh (s * a) * normalizedSinh (s * b)) := by
    rw [← mul_normalizedSinh (s * a), ← mul_normalizedSinh (s * b)]
    ring
  rw [hyperbolicComparisonCosine,
    ite_eq_right (not_or_intro (mul_ne_zero hs.ne' ha.ne') (mul_ne_zero hs.ne' hb.ne')),
    hnum, hden]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')

/-- The normalized formula holds also when the curvature parameter is
zero, so zero terms of a curvature sequence need not be discarded. -/
theorem nonpositiveCurvatureComparisonCosine_neg_eq_normalized
    {κ a b h : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b) :
    nonpositiveCurvatureComparisonCosine (-κ) a b h =
      normalizedCurvatureComparisonCosine (Real.sqrt κ) a b h := by
  by_cases hκzero : κ = 0
  · subst κ
    simpa only [neg_zero, Real.sqrt_zero, nonpositiveCurvatureComparisonCosine_zero] using
      (normalizedCurvatureComparisonCosine_zero ha hb).symm
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκzero)
    rw [nonpositiveCurvatureComparisonCosine, ite_eq_right (neg_ne_zero.mpr hκzero), neg_neg]
    exact hyperbolicComparisonCosine_scaled_eq_normalized (Real.sqrt_pos.mpr hκpos) ha hb

/-- The normalized quotient is continuous at zero scale while all three
side lengths vary, provided the two limiting radial sides are positive. -/
theorem tendsto_normalizedCurvatureComparisonCosine_zero
    {ι : Type*} {F : Filter ι} {s a b h : ι → ℝ} {a₀ b₀ h₀ : ℝ}
    (hs : Tendsto s F (𝓝 0)) (ha : Tendsto a F (𝓝 a₀))
    (hb : Tendsto b F (𝓝 b₀)) (hh : Tendsto h F (𝓝 h₀))
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun i ↦ normalizedCurvatureComparisonCosine (s i) (a i) (b i) (h i))
      F (𝓝 (euclideanComparisonCosine a₀ b₀ h₀)) := by
  have hQa := (continuous_normalizedCosh.tendsto (0 * a₀)).comp (hs.mul ha)
  have hQb := (continuous_normalizedCosh.tendsto (0 * b₀)).comp (hs.mul hb)
  have hQh := (continuous_normalizedCosh.tendsto (0 * h₀)).comp (hs.mul hh)
  have hSa := (continuous_normalizedSinh.tendsto (0 * a₀)).comp (hs.mul ha)
  have hSb := (continuous_normalizedSinh.tendsto (0 * b₀)).comp (hs.mul hb)
  have hnum := ((((ha.pow 2).mul hQa).add ((hb.pow 2).mul hQb)).sub
    ((hh.pow 2).mul hQh)).add
      (((((hs.pow 2).mul (ha.pow 2)).mul (hb.pow 2)).mul hQa).mul hQb)
  have hden := ((ha.mul hb).mul hSa).mul hSb
  have hdenzero : a₀ * b₀ * normalizedSinh (0 * a₀) * normalizedSinh (0 * b₀) ≠ 0 := by
    simpa only [zero_mul, normalizedSinh_zero, mul_one] using mul_ne_zero ha₀.ne' hb₀.ne'
  have hlimit :
      Tendsto (fun i ↦ normalizedCurvatureComparisonCosine (s i) (a i) (b i) (h i))
        F (𝓝 (normalizedCurvatureComparisonCosine 0 a₀ b₀ h₀)) :=
    hnum.div hden hdenzero
  simpa only [normalizedCurvatureComparisonCosine_zero ha₀ hb₀] using hlimit

/-- Generic-filter cosine limit underlying AC35.  Positivity of current
radial sides is automatic eventually from the positive limiting sides. -/
theorem tendsto_nonpositiveCurvatureComparisonCosine_zero
    {ι : Type*} {F : Filter ι} {κ a b h : ι → ℝ} {a₀ b₀ h₀ : ℝ}
    (hκnonneg : ∀ᶠ i in F, 0 ≤ κ i) (hκ : Tendsto κ F (𝓝 0))
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (hh : Tendsto h F (𝓝 h₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun i ↦ nonpositiveCurvatureComparisonCosine (-κ i) (a i) (b i) (h i))
      F (𝓝 (euclideanComparisonCosine a₀ b₀ h₀)) := by
  have hs : Tendsto (fun i ↦ Real.sqrt (κ i)) F (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hκ.sqrt
  apply (tendsto_normalizedCurvatureComparisonCosine_zero hs ha hb hh ha₀ hb₀).congr'
  filter_upwards [hκnonneg, ha.eventually (Ioi_mem_nhds ha₀),
    hb.eventually (Ioi_mem_nhds hb₀)] with i hκi hai hbi
  exact (nonpositiveCurvatureComparisonCosine_neg_eq_normalized hκi hai hbi).symm

/-- Generic-filter angle limit.  Arccos is used through continuity, not
through a derivative estimate away from its endpoints. -/
theorem tendsto_nonpositiveCurvatureComparisonAngle_zero
    {ι : Type*} {F : Filter ι} {κ a b h : ι → ℝ} {a₀ b₀ h₀ : ℝ}
    (hκnonneg : ∀ᶠ i in F, 0 ≤ κ i) (hκ : Tendsto κ F (𝓝 0))
    (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀))
    (hh : Tendsto h F (𝓝 h₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun i ↦ nonpositiveCurvatureComparisonAngleOfSides (-κ i) (a i) (b i) (h i))
      F (𝓝 (euclideanComparisonAngleOfSides a₀ b₀ h₀)) := by
  exact (Real.continuous_arccos.tendsto _).comp
    (tendsto_nonpositiveCurvatureComparisonCosine_zero hκnonneg hκ ha hb hh ha₀ hb₀)

/-- **AC35, comparison angles as negative curvature tends to zero.**

The sequence-level statement retains all the printed side-positivity and
triangle hypotheses.  Neither triangle inequality is required to be
strict, so the limiting opposite side may equal `|a₀-b₀|` or `a₀+b₀`.
The generic analytic core also works outside the triangle domain because
arccos is defined continuously on all real inputs. -/
theorem comparison_angles_tendsto_zero_curvature
    {κ a b h : ℕ → ℝ} {a₀ b₀ h₀ : ℝ}
    (hκnonneg : ∀ j, 0 ≤ κ j) (hκ : Tendsto κ atTop (𝓝 0))
    (_ha_pos : ∀ j, 0 < a j) (_hb_pos : ∀ j, 0 < b j)
    (_htriangle : ∀ j, |a j - b j| ≤ h j ∧ h j ≤ a j + b j)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hh : Tendsto h atTop (𝓝 h₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun j ↦ nonpositiveCurvatureComparisonAngleOfSides (-κ j) (a j) (b j) (h j))
      atTop (𝓝 (euclideanComparisonAngleOfSides a₀ b₀ h₀)) :=
  tendsto_nonpositiveCurvatureComparisonAngle_zero
    (Eventually.of_forall hκnonneg) hκ ha hb hh ha₀ hb₀

end

end Poincare.Geometrization.Chapter04
